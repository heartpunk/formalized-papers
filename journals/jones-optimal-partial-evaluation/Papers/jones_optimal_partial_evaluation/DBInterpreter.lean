module

public import Papers.jones_optimal_partial_evaluation.DBLookup
public import Papers.jones_optimal_partial_evaluation.Scott

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Affine.DB
open A Mode

/-- The variable handler. -/
@[expose] def dbVar := lam many (lam one (app (var many 1) (var one 0)))
/-- The abstraction handler. -/
@[expose] def dbAbs := lam many (lam many (lam many (app (var many 2)
  (lam one (app (app (var one 0) (var many 1)) (var many 2))))))
/-- The application handler. -/
@[expose] def dbApp := lam many (lam many (lam many
  (app (app (var many 2) (var many 0)) (app (var many 1) (var many 0)))))
/-- Figure 13 self-interpreter. -/
@[expose] def dbint := lam one (app (app (app (app (var one 0) dbVar) dbAbs) dbApp) ident)

/-- Figure 13 pre-representation. -/
@[expose] def pre : Term → Term
  | .var i => .app (.var 2) (erase (lookup i))
  | .lam b => .app (.var 1) (pre b)
  | .app f x => .app (.app (.var 0) (pre f)) (pre x)

/-- Bind the three handlers. -/
@[expose] def rep (e : Term) := Term.lam (.lam (.lam (pre e)))

/-- Intermediate value of C.3 Lemma C.2, constructed recursively. -/
@[expose] def emit : Term → A
  | .var i => lam one (app (lift 0 (lookup i)) (var one 0))
  | .lam b => lam many (lam many (app (lift 1 (lift 0 (emit b)))
      (lam one (app (app (var one 0) (var many 1)) (var many 2)))))
  | .app f x => lam many (app (app (lift 0 (emit f)) (var many 0))
      (app (lift 0 (emit x)) (var many 0)))

theorem emit_value (e : Term) : ∃ m b, emit e = lam m b := by
  cases e <;> exact ⟨_, _, rfl⟩

/-- Supply the three interpreter handlers. -/
@[expose] def inst (a : A) := plug 0 dbApp (plug 1 dbAbs (plug 2 dbVar a))

theorem compile_pre (e : Term) (env : List Mode) :
    Red (inst (mark env (pre e))) (emit e) := by
  induction e with
  | var i =>
    rw [pre, mark, lookup_mark]
    change Red (app dbVar (inst (lookup i))) _
    have l : inst (lookup i) = lookup i := by simp [inst, lookup_plug]
    rw [l, emit]
    obtain ⟨_, h⟩ := lookup_value i
    rw [h]
    exact .oneStep (.value _ _ _)
  | lam b ih =>
    change Red (app dbAbs (inst (mark env (pre b)))) _
    apply (ih.map (app dbAbs) SSR.right).trans
    rw [emit, lift_lift (emit b) (Nat.le_refl 0)]
    obtain ⟨_, _, h⟩ := emit_value b
    rw [h]
    exact .oneStep (.value _ _ _)
  | app f x ih jh =>
    change Red (app (app dbApp (inst (mark env (pre f)))) (inst (mark env (pre x)))) _
    apply ((ih.map (app dbApp) SSR.right).both jh).trans
    rw [emit]
    obtain ⟨m, a, h⟩ := emit_value f
    obtain ⟨n, b, k⟩ := emit_value x
    rw [h, k]
    refine .cons (.left (.value _ _ _)) ?_
    refine .cons (.value _ _ _) ?_
    change Red (lam many (app (app
      (plug 1 (lift 0 (lam n b)) (lift 0 (lift 0 (lam m a)))) (var many 0))
      (app (lift 0 (lam n b)) (var many 0)))) _
    rw [← lift_lift (lam m a) (Nat.le_refl 0), cancel]
    exact .refl _

/-- Variables in scope at depth n. -/
@[expose] def Scoped (n : Nat) : Term → Prop
  | .var i => i < n
  | .lam b => Scoped (n+1) b
  | .app f x => Scoped n f ∧ Scoped n x

private theorem fixed (e : Term) (k : Nat) : lift k (emit e) = emit e := by
  induction e generalizing k with
  | var => simp [emit, lift, lookup_lift]
  | lam b ih => simp [emit, lift, ih]
  | app f x ih jh => simp [emit, lift, ih, jh]

/-- C.3 Lemma C.2, second reduction. -/
theorem execute (e : Term) (n : Nat) (h : Scoped n e) :
    Red (app (emit e) (stack n)) (Scott.plain e) := by
  induction e generalizing n with
  | var i =>
    refine .cons (.affine _ _) ?_
    change Red (app (plug 0 (stack n) (lift 0 (lookup i))) (stack n)) _
    rw [cancel]
    exact lookup_correct h
  | lam b ih =>
    have r := ih (n+1) h
    obtain ⟨s, hs⟩ := stack_value n
    have step : SSR (app (emit (.lam b)) (stack n))
        (lam many (app (lift 0 (emit b)) (stack (n+1)))) := by
      rw [stack, hs, emit]
      have z := SSR.value
        (lam many (app (lift 1 (lift 0 (emit b)))
          (lam one (app (app (var one 0) (var many 1)) (var many 2))))) one s
      change SSR _ (lam many (app
        (plug 1 (lift 0 (lam one s)) (lift 1 (lift 0 (emit b))))
        (lam one (app (app (var one 0) (var many 1)) (lift 0 (lift 0 (lam one s))))))) at z
      rw [cancel] at z
      exact z
    rw [fixed] at step
    exact .cons step (r.map (lam many) SSR.under)
  | app f x ih jh =>
    have r := ih n h.1
    have s := jh n h.2
    obtain ⟨u, hu⟩ := stack_value n
    rw [hu] at r s ⊢
    refine .cons (.value _ _ _) ?_
    change Red (app (app (plug 0 (lam one u) (lift 0 (emit f))) (lam one u))
      (app (plug 0 (lam one u) (lift 0 (emit x))) (lam one u))) _
    rw [cancel, cancel]
    exact r.both s

private theorem redVal (m : Mode) (b : A) (l : Mode) (a : A) :
    SSR (app (lam m b) (lam l a)) (plug 0 (lam l a) b) := by
  cases m with
  | many => exact .value _ _ _
  | one => exact .affine _ _

private theorem dispatch (l m n : Mode) (b : A) :
    Red (app dbint (lam l (lam m (lam n b)))) (app (inst b) ident) := by
  refine .cons (.affine _ _) ?_
  refine .cons (.left (.left (.left (redVal _ _ _ _)))) ?_
  refine .cons (.left (.left (redVal _ _ _ _))) ?_
  exact .oneStep (.left (redVal _ _ _ _))

/-- Lemma 5.7 using maximal annotations for all three handler binders. -/
theorem strong (e : Term) (h : Scoped 0 e) :
    Specializes (.app (erase dbint) (rep e)) e := by
  let l := if uses 0 (.lam (.lam (pre e))) ≤ 1 then one else many
  let m := if uses 0 (.lam (pre e)) ≤ 1 then one else many
  let n := if uses 0 (pre e) ≤ 1 then one else many
  have r := execute e 0 h
  exact ⟨Scott.plain e, (dispatch l m n (mark [n,m,l] (pre e))).trans
    (((compile_pre e [n,m,l]).map (fun f => app f ident) SSR.left).trans r), Scott.erase_plain e⟩

end Affine.DB

end Papers.jones_optimal_partial_evaluation
