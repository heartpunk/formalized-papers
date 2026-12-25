module

public import Papers.jones_optimal_partial_evaluation.Syntax
public import Papers.jones_optimal_partial_evaluation.Weak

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

namespace Affine
open A Mode

/-- Corollary 4.6 as printed, including its unrelated p. -/
def Printed46 : Prop :=
  ∀ p e e', WF [] none p → Red e e' → ∀ x i, Cost (app e x) i →
    ∃ j, j ≤ i ∧ Cost (app e' x) j

/-- Unlimited identity used as the well-formed witness and dynamic input. -/
@[expose] def idA := lam many (var many 0)
/-- A closed computation of cost two returning the identity. -/
@[expose] def work := app idA (app idA idA)
/-- Body using its affine binder twice, forbidden by Figure 8. -/
@[expose] def twice := app (var one 0) (var one 0)
/-- Application sharing the evaluated argument under call by value. -/
@[expose] def before := app (lam one twice) work
/-- SSR-4 reduct that evaluates both copies of the argument. -/
@[expose] def after := app work work

theorem speed_loss : SSR before after ∧ Cost (app before idA) 5 ∧ Cost (app after idA) 6 := by
  have h : Eval (app idA idA) idA := .contract _ _ _ _
  have w : Eval work (app idA idA) := .right h
  have d : Eval (app (lam one twice) idA) (app idA idA) := .contract _ _ _ _
  exact ⟨.affine twice work,
    .step (.left (.right w)) (.step (.left (.right h)) (.step (.left d)
      (.step (.left h) (.step h (.done _ _))))),
    .step (.left (.left w)) (.step (.left (.left h)) (.step (.left (.right w))
      (.step (.left (.right h)) (.step (.left h) (.step h (.done _ _))))))⟩

theorem refute46 : ¬ Printed46 := by
  intro claim
  obtain ⟨s, b, a⟩ := speed_loss
  obtain ⟨j, hj, cj⟩ := claim idA before after (.unlimited (.ordinary (by simp)))
    (.cons s (.refl _)) idA 5 b
  obtain ⟨_, r⟩ := (cost_iff _ _).mp cj
  obtain ⟨_, t⟩ := (cost_iff _ _).mp a
  have eq := (run_unique r t).1
  omega

/-- The counterexample is a mode-correct expression even with both uses of index 0. -/
theorem scoped_loss (g : Env) :
    ∃ e f : Expr g, SSR e.raw f.raw ∧ Cost (app e.raw idA) 5 ∧ Cost (app f.raw idA) 6 := by
  have i : Agrees g idA := .lam (.var rfl)
  have w : Agrees g work := .app i (.app i i)
  have h : Agrees g before := .app (.lam (.app (.var rfl) (.var rfl))) w
  exact ⟨⟨_, h⟩, ⟨_, speed_loss.1.agrees h⟩, speed_loss⟩

/-- Corollary B.1 as printed omits the B.16 well-formedness premise. -/
def PrintedB1 : Prop :=
  ∀ e i j m n a b p, Prefix p e i (lam m a) → Trace e j (lam n b) →
    i ≤ j ∧ lam m a = lam n b

theorem refuteB1 : ¬ PrintedB1 := by
  intro universal
  have h : Eval (app idA idA) idA := .contract _ _ _ _
  have w : Eval work (app idA idA) := .right h
  have d : Eval (app (lam one twice) idA) (app idA idA) := .contract _ _ _ _
  have t : Trace before 4 idA :=
    .step (.right w) (.step (.right h) (.step d (.step h (.done _))))
  have u : Weak false (app idA idA) idA := .value _ _ _
  have z : Weak false work (app idA idA) := .right u
  have p : Prefix true before 6 idA :=
    .step (.affine twice work) (.step (.left z) (.step (.left u) (.step (.right z)
      (.step (.right u) (.step u (.done _))))))
  have bad := (universal _ _ _ _ _ _ _ _ p t).1
  omega

/- Adapted from the checks in PR #16, issuecomment-7823832648 (@jtheory). -/
/-- The term being reduced in `refute46` violates Figure 8 in every context. -/
theorem counterexample_not_wf (g : List Nat) (s : Option Nat) : ¬ WF g s before := by
  intro h
  cases h with
  | apply _ l _ => cases l with
    | linear b => cases b with
      | apply p u v => cases u; cases v; cases p

end Affine

open Term

/-- Page 8. Contextual eta contraction of a non-value can increase finite CBV cost. -/
theorem eta_cost :
    let i := lam (var 0)
    let a := app i i
    TimeCBV (app (lam (lam (app a (var 0)))) i) 1 ∧
    TimeCBV (app (lam a) i) 2 := by
  exact ⟨⟨_, .step (.contract _ _) (.done _)⟩,
    ⟨_, .step (.contract _ _) (.step (.contract _ _) (.done _))⟩⟩

end Papers.jones_optimal_partial_evaluation
