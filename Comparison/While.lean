/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Syntax

/-! Derive the structured steps from iFM's rule interpreter, including the full tuple
of premises. The unused child of a sequence has to be enabled too. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after
open While

theorem pair_enabled {a b : While.Stmt} (ha : Enabled a) (hb : Enabled b) :
    ∀ i, Enabled (pair a b i) := by
  intro i
  refine Fin.cases ha (fun j => ?_) i
  exact Fin.cases hb (fun j => Fin.elim0 j) j

theorem enabled (a : Code) : Enabled (iCode a) := by
  induction a with
  | assign => exact fun i => Fin.elim0 i
  | seq _ _ ha hb | branch _ _ _ ha hb => exact pair_enabled ha hb
  | loop _ _ ha => exact fun _ => ha

theorem progressive (a : Code) : (iCode a).progressive = true := by cases a <;> rfl

theorem writeI (v : ConcreteStore) (x : Nat) (e : King1976.Expr) :
    CStep spec ⟨assign x (iExpr e), v⟩ ⟨.stop, write v x (e.evalConcrete v)⟩ := by
  refine ⟨enabled (.assign x e), ?_⟩
  apply congrArg (Concrete.mk .stop)
  funext y
  let s : Option (Fin 0) × Nat → Int := fun z =>
    inputs (n := 0) v (fun i => (concrete spec (Fin.elim0 i) v (Fin.elim0 i)).store) z.1 z.2
  change Papers.arxiv_2606_21698.Expr.eval integers s
    (if y = x then (iExpr e).subst (fun z => .var (none, z)) else .var (none, y)) = _
  unfold write
  by_cases h : y = x
  · rw [ite_eq_left h, ← eval_after, ite_eq_left h]
    exact evalI v e
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem branchI (v : ConcreteStore) (g : King1976.Cond) (a b : Code) :
    CStep spec ⟨While.ite (iCond g) (iCode a) (iCode b), v⟩
      ⟨if g.evalConcrete v then iCode a else iCode b, v⟩ := by
  refine ⟨enabled (.branch g a b), ?_⟩
  change Concrete.mk (pair (iCode a) (iCode b)
    (if truth (L := lang) v (iCond g) then 0 else 1)) v = _
  rw [guardI]
  cases g.evalConcrete v <;> rfl

theorem seq_eq {f : Fin 2 → While.Stmt} {a b : While.Stmt} (ha : f 0 = a)
    (hb : f 1 = b) : Papers.arxiv_2606_21698.Program.node (L := lang) Cmd.seq f = seq a b := by
  apply congrArg (Papers.arxiv_2606_21698.Program.node (L := lang) Cmd.seq)
  funext i
  change Fin 2 at i
  refine Fin.cases ha (fun j => ?_) i
  exact Fin.cases hb (fun j => Fin.elim0 j) j

theorem loopI (v : ConcreteStore) (g : King1976.Cond) (a : Code) :
    CStep spec ⟨loop (iCond g) (iCode a), v⟩
      ⟨if g.evalConcrete v then seq (iCode a) (loop (iCond g) (iCode a)) else .stop, v⟩ := by
  refine ⟨enabled (.loop g a), ?_⟩
  let args : Fin 1 → While.Stmt := fun _ => iCode a
  let out := fun j : Fin 1 => concrete spec (args j) v (enabled a)
  change applyConcrete spec (.loop (iCond g)) args v out = _
  unfold applyConcrete
  change Concrete.mk (targetOf args (fun i => (out i).prog)
    (rule (.loop (iCond g)) _ (truth (L := lang) v (iCond g)))) v = _
  rw [guardI]
  cases g.evalConcrete v
  · rfl
  · exact congrArg (fun z => Concrete.mk (L := lang) z v) (seq_eq rfl rfl)

theorem seq_native {a b : While.Stmt} {v w : ConcreteStore} {r : While.Stmt}
    (step : CStep spec ⟨a, v⟩ ⟨r, w⟩) (hb : Enabled b) :
    CStep spec ⟨seq a b, v⟩ ⟨if r.progressive then seq r b else b, w⟩ := by
  let h : Enabled (seq a b) := pair_enabled (Exists.elim step fun h _ => h) hb
  let args := pair a b
  let out := fun i : Fin 2 => concrete spec (args i) v (h i)
  have first : out 0 = ⟨r, w⟩ := by
    obtain ⟨_, eq⟩ := step
    exact eq
  refine ⟨h, ?_⟩
  change applyConcrete spec .seq args v out = _
  have eq : out = pair (Concrete.mk r w) (out 1) := by
    funext i
    refine Fin.cases first (fun j => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [eq]
  cases r
  · rfl
  · exact congrArg (fun z => Concrete.mk (L := lang) z w) (seq_eq rfl rfl)

theorem seqI {a b : Code} {v w : ConcreteStore} {r : While.Stmt}
    (step : CStep spec ⟨iCode a, v⟩ ⟨r, w⟩) :
    CStep spec ⟨seq (iCode a) (iCode b), v⟩
      ⟨if r.progressive then seq r (iCode b) else iCode b, w⟩ :=
  seq_native step (enabled b)

end Comparison
