/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Boundaries

/-! Lower literal iFM While to the comparison fragment without losing a step. -/
namespace Comparison.Lowering

open King1976 Papers.arxiv_2606_21698 While

def expr : While.Term → King1976.Expr
  | .var x => .var x
  | .app (.lit n) _ => .lit n
  | .app .add a => .add (expr (a (0 : Fin 2))) (expr (a (1 : Fin 2)))
  | .app .mul a => .mul (expr (a (0 : Fin 2))) (expr (a (1 : Fin 2)))
  | .app .sub a => .add (expr (a (0 : Fin 2))) (.mul (.lit (-1)) (expr (a (1 : Fin 2))))

theorem expr_ok (v : ConcreteStore) (e : While.Term) :
    (expr e).evalConcrete v = e.eval integers v := by
  induction e with
  | var => rfl
  | app o a ih =>
    cases o with
    | lit => rfl
    | add | mul | sub =>
      simp only [expr, King1976.Expr.evalConcrete, Expr.eval, integers]
      erw [ih (0 : Fin 2), ih (1 : Fin 2)]
      all_goals simp [Int.sub_eq_add_neg]

def test : While.Test → King1976.Cond
  | .atom .eq a => .eq (expr (a 0)) (expr (a 1))
  | .atom .lt a => .lt (expr (a 0)) (expr (a 1))
  | .op .top _ => .true
  | .op .bot _ => .not .true
  | .op .neg a => .not (test (a (0 : Fin 1)))
  | .op .conj a => .and (test (a (0 : Fin 2))) (test (a (1 : Fin 2)))
  | .op .disj a => .not (.and (.not (test (a (0 : Fin 2)))) (.not (test (a (1 : Fin 2)))))
  | .op (.extra k) _ => nomatch k

theorem test_ok (v : ConcreteStore) (b : While.Test) :
    (test b).evalConcrete v = truth (L := lang) v b := by
  unfold truth
  induction b with
  | atom p a =>
    cases p <;> simp only [test, Cond.evalConcrete, expr_ok, Formula.eval] <;> rfl
  | op o a ih =>
    cases o with
    | extra k => exact nomatch k
    | top | bot => rfl
    | neg =>
      simp only [test, Cond.evalConcrete]
      erw [ih (0 : Fin 1)]
      rfl
    | conj | disj =>
      simp only [test, Cond.evalConcrete]
      erw [ih (0 : Fin 2), ih (1 : Fin 2)]
      all_goals first | rfl | simp only [Bool.not_and, Bool.not_not]; rfl

/-- Compile every enabled source. Stop, including a nested stop, is outside
the domain by the port's own premise requirement. -/
def lower (p : While.Stmt) (h : Enabled p) : Code :=
  match p with
  | .stop => False.elim h
  | .node .skip _ => .assign 0 (.var 0)
  | .node (.assign x e) _ => .assign x (expr e)
  | .node .seq a => .seq (lower (a (0 : Fin 2)) (h _)) (lower (a (1 : Fin 2)) (h _))
  | .node (.ite b) a =>
    .branch (test b) (lower (a (0 : Fin 2)) (h _)) (lower (a (1 : Fin 2)) (h _))
  | .node (.loop b) a => .loop (test b) (lower (a (0 : Fin 1)) (h _))

inductive Sync : IC → IC → Prop where
  | done (v : ConcreteStore) : Sync ⟨.stop, v⟩ ⟨.stop, v⟩
  | active (p : While.Stmt) (h : Enabled p) (v : ConcreteStore) :
      Sync ⟨p, v⟩ ⟨iCode (lower p h), v⟩

theorem advance (p : While.Stmt) (h : Enabled p) (v : ConcreteStore) :
    ∃ i j, CStep spec ⟨p, v⟩ i ∧ CStep spec ⟨iCode (lower p h), v⟩ j ∧ Sync i j := by
  induction p with
  | stop => exact False.elim h
  | node f a ih =>
    change Cmd at f
    cases f with
    | skip =>
      have e := writeI v 0 (.var 0)
      have idw : write v 0 (v 0) = v := by
        funext x
        by_cases eq : x = 0 <;> simp [write, eq]
      change CStep spec _ ⟨.stop, write v 0 (v 0)⟩ at e
      rw [idw] at e
      exact ⟨_, _, ⟨h, rfl⟩, e, .done v⟩
    | assign x t =>
      have e := writeI v x (expr t)
      rw [expr_ok] at e
      refine ⟨_, _, ⟨h, ?_⟩, e, .done _⟩
      apply congrArg (Concrete.mk .stop)
      funext y
      let s : Option (Fin 0) × Nat → Int := fun z =>
        inputs (n := 0) v (fun i => (concrete spec (a i) v (h i)).store) z.1 z.2
      change Expr.eval integers s
        (if y = x then t.subst (fun z => .var (none, z)) else .var (none, y)) = _
      unfold write
      by_cases hy : y = x
      · rw [ite_eq_left hy, ← eval_after, ite_eq_left hy]
        rfl
      · rw [ite_eq_right hy, ite_eq_right hy]
        rfl
    | ite b =>
      have e := branchI v (test b) (lower (a (0 : Fin 2)) (h _)) (lower (a (1 : Fin 2)) (h _))
      rw [test_ok] at e
      let j : Fin 2 := if truth (L := lang) v b then 0 else 1
      refine ⟨_, _, ⟨h, rfl⟩, ?_, .active (a j) (h j) v⟩
      unfold j
      cases hg : truth (L := lang) v b <;> rw [hg] at e <;> exact e
    | seq =>
      obtain ⟨i, j, si, sj, rel⟩ := ih (0 : Fin 2) (h _)
      have eta : a = pair (a (0 : Fin 2)) (a (1 : Fin 2)) := by
        funext i
        exact Fin.cases (by rfl) (fun j => Fin.cases (by rfl) (fun k => k.elim0) j) (i : Fin 2)
      have eq := congrArg (Papers.arxiv_2606_21698.Program.node (L := lang) .seq) eta
      cases rel with
      | done w =>
        refine ⟨_, _, ?_, seqI (b := lower (a (1 : Fin 2)) (h _)) sj, .active _ (h (1 : Fin 2)) w⟩
        rw [eq]
        exact seq_native si (h (1 : Fin 2))
      | active r hr w =>
        have f := seqI (b := lower (a (1 : Fin 2)) (h _)) sj
        rw [progressive] at f
        have g := seq_native si (h (1 : Fin 2))
        have pr : r.progressive = true := by cases r with
          | stop => exact False.elim hr
          | node => rfl
        rw [pr] at g
        refine ⟨_, _, ?_, f, .active (seq r (a (1 : Fin 2))) (pair_enabled hr (h _)) w⟩
        rw [eq]
        exact g
    | loop b =>
      let body := a (0 : Fin 1)
      let src := Papers.arxiv_2606_21698.Program.node (L := lang) (.loop b) a
      have e := loopI v (test b) (lower body (h _))
      rw [test_ok] at e
      have f : CStep spec ⟨src, v⟩
          ⟨if truth (L := lang) v b then seq body src else .stop, v⟩ := by
        refine ⟨h, ?_⟩
        let out := fun j : Fin 1 => concrete spec (a j) v (h j)
        change applyConcrete spec (.loop b) a v out = _
        unfold applyConcrete
        change Concrete.mk (targetOf a (fun i => (out i).prog)
          (rule (.loop b) _ (truth (L := lang) v b))) v = _
        cases truth (L := lang) v b
        · rfl
        · apply congrArg (fun z => Concrete.mk (L := lang) z v)
          refine seq_eq rfl ?_
          apply congrArg (Papers.arxiv_2606_21698.Program.node (L := lang) (.loop b))
          funext i
          exact Fin.cases (by rfl) (fun k => k.elim0) (i : Fin 1)
      cases hg : truth (L := lang) v b <;> rw [hg] at f e
      · exact ⟨_, _, f, e, .done _⟩
      · exact ⟨_, _, f, e, .active (seq body src) (pair_enabled (h (0 : Fin 1)) h) v⟩

/-- Every post-store and the final control status agree in both directions. -/
theorem observed {i j : IC} (h : Sync i j) (xs : List ConcreteStore) (b : Status) :
    Observed ifm i xs b ↔ Observed ifm j xs b := by
  induction xs generalizing i j with
  | nil =>
    cases h with
    | done => rfl
    | active p hp v =>
      rw [observed_nil, observed_nil]
      obtain ⟨_, _, si, sj, _⟩ := advance p hp v
      cases b with
      | running => exact iff_of_true ⟨_, si⟩ ⟨_, sj⟩
      | halted =>
        exact iff_of_false (fun t => endI t ⟨_, si⟩) (fun t => endI t ⟨_, sj⟩)
  | cons w xs ih =>
    cases h with
    | done => rfl
    | active p hp v =>
      obtain ⟨_, _, si, sj, rel⟩ := advance p hp v
      rw [fixed (V := ifm) si (deterministic si), fixed (V := ifm) sj (deterministic sj)]
      have tail := ih rel
      cases rel <;> exact and_congr_right' tail

/-- From an arbitrary enabled iFM program to actual King and FAC executions. -/
theorem agreement (p : While.Stmt) (hp : Enabled p) (v : ConcreteStore)
    (xs : List ConcreteStore) (b : Status) :
    let a := lower p hp
    (SymbolicPath (ifmSym v) (initial p) xs b ↔
      SymbolicPath (kingSym (compile a) v) (.init 1) xs b) ∧
    (SymbolicPath (ifmSym v) (initial p) xs b ↔
      SymbolicPath (facSym v) (Papers.symbolic_execution_formally_explained.Basic.initial (fCode a)) xs b) := by
  intro a
  obtain ⟨layout, halt⟩ := compiled a
  obtain ⟨ki, kf⟩ := symbolic_agreement layout halt v xs b
  have bridge := (realize_path (ifmSym v) (s := initial p) rfl xs b).trans
    ((observed (.active p hp v) xs b).trans
      (realize_path (ifmSym v) (s := initial (iCode a)) rfl xs b).symm)
  exact ⟨bridge.trans ki.symm, bridge.trans (ki.symm.trans kf)⟩

/-- The literal Example 4, including the Skip branch, now has a translation. -/
theorem abs_enabled : Enabled absProgram :=
  pair_enabled (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem abs_lower : lower absProgram abs_enabled =
    .branch (.lt (.var 0) (.lit 0))
      (.assign 0 (.add (.lit 0) (.mul (.lit (-1)) (.var 0)))) (.assign 0 (.var 0)) := rfl

end Comparison.Lowering
