module

public import Papers.jones_optimal_partial_evaluation.Delay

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

/-- Figure 22. The boolean records whether WOPT-4 occurs in the derivation. -/
inductive Weak : Bool → A → A → Prop where
  | value (b m a) : Weak false (app (lam many b) (lam m a)) (plug 0 (lam m a) b)
  | left {q f g x} : Weak q f g → Weak q (app f x) (app g x)
  | right {q x y m b} : Weak q x y → Weak q (app (lam m b) x) (app (lam m b) y)
  | affine (b a) : Weak true (app (lam one b) a) (plug 0 a b)

/-- A weak prefix with length and disjunction of the step flags. -/
inductive Prefix : Bool → A → Nat → A → Prop where
  | done (a) : Prefix false a 0 a
  | step {p q a b c n} : Weak p a b → Prefix q b n c → Prefix (p || q) a (n+1) c

variable {a b c x v : A} {m : Mode} {i j : Nat} {p q : Bool}
variable {g : List Nat} {s : Option Nat}

theorem Weak.ssr (h : Weak p a b) : SSR a b := by
  induction h with
  | value => exact .value _ _ _
  | affine => exact .affine _ _
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Eval.weak (h : Eval a b) : ∃ p, Weak p a b := by
  induction h with
  | contract m =>
    cases m with
    | many => exact ⟨_, .value _ _ _⟩
    | one => exact ⟨_, .affine _ _⟩
  | left _ ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .left r⟩
  | right _ ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .right r⟩

/-- B.14. -/
theorem Weak.cbv (h : Weak false a b) : Eval a b := by
  generalize he : false = p at h
  induction h with
  | value => exact .contract _ _ _ _
  | affine => contradiction
  | left _ ih => exact .left (ih he)
  | right _ ih => exact .right (ih he)

/-- B.15. -/
theorem Prefix.cbv (h : Prefix false a i b) : Trace a i b := by
  generalize he : false = p at h
  induction h with
  | done => exact .done _
  | step u _ ih =>
    have e := (Bool.or_eq_false_iff.mp he.symm)
    exact .step (Weak.cbv (e.1 ▸ u)) (ih e.2.symm)

private theorem parts (h : WF g s (app a b)) :
    ∃ l r, WF g l a ∧ WF g r b := by
  cases h with
  | apply _ u v => exact ⟨_, _, u, v⟩

/-- One weak step consumes at least one unit of the original finite budget. -/
theorem Weak.bound (h : Weak p a b) (w : WF g s a) (t : Trace a j (lam m v)) :
    ∃ k, k+1 ≤ j ∧ Trace b k (lam m v) := by
  induction h generalizing g s j m v with
  | value =>
    cases t with
    | step e r =>
      cases e with
      | contract => exact ⟨_, Nat.le_refl _, r⟩
      | left h | right h => cases h
  | affine =>
    obtain ⟨_, _, _, _, _, _, _, f, x, z, eq⟩ := decompose.mp t
    obtain ⟨_, e⟩ := f.value
    cases e
    obtain ⟨_, _, u, _⟩ := parts w
    cases u with
    | linear b =>
      obtain ⟨k, hk, r⟩ := delay b (by simp) x z
      exact ⟨k, by omega, r⟩
  | left _ ih =>
    obtain ⟨_, _, _, _, _, _, _, f, x, z, eq⟩ := decompose.mp t
    obtain ⟨_, _, u, _⟩ := parts w
    obtain ⟨k, hk, r⟩ := ih u f
    exact ⟨_, by omega, combine r x z⟩
  | right _ ih =>
    obtain ⟨_, _, _, _, _, _, _, f, x, z, eq⟩ := decompose.mp t
    obtain ⟨_, _, _, u⟩ := parts w
    obtain ⟨k, hk, r⟩ := ih u x
    exact ⟨_, by omega, combine f r z⟩

/-- B.16. -/
theorem Prefix.bound (h : Prefix p a i b) (w : WF g s a) (t : Trace a j (lam m v)) :
    ∃ k, i+k ≤ j ∧ Trace b k (lam m v) := by
  induction h generalizing j with
  | done => exact ⟨j, by omega, t⟩
  | step u _ ih =>
    obtain ⟨_, hu, r⟩ := u.bound w t
    obtain ⟨k, hk, z⟩ := ih (preservation w u.ssr) r
    exact ⟨k, by omega, z⟩

/-- Corollary B.1 with the well-formedness premise used by B.16. -/
theorem Prefix.result {l} (h : Prefix p a i (lam l b)) (w : WF g s a)
    (t : Trace a j (lam m v)) : i ≤ j ∧ lam l b = lam m v := by
  obtain ⟨_, hk, r⟩ := h.bound w t
  exact ⟨by omega, r.value.2⟩

end Affine

end Papers.jones_optimal_partial_evaluation
