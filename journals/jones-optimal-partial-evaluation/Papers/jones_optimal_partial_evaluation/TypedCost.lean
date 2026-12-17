module

public import Papers.jones_optimal_partial_evaluation.Bounds
public import Papers.jones_optimal_partial_evaluation.Interpretation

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

namespace Typed
open Affine Affine.DB

theorem erased_scope {g d e t} (p : Der .repaired g d e t) : Scoped d.length (te e) := by
  induction p with
  | var h => obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h; exact hi
  | lam _ _ ih => exact ih
  | app _ _ ih jh => exact ⟨ih, jh⟩
  | tabs _ ih => simpa only [List.length_map, te] using ih
  | tapp _ _ ih | fold _ _ _ ih | unfold _ _ _ ih | conv _ _ _ ih => exact ih

theorem quote_scope (s : Version) {g d e t} (p : Der .repaired g d e t) (m : Nat) :
    Scoped (d.length+6) (te (preQuote s p d.length m)) := by
  induction p generalizing m with
  | var h =>
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
    simp only [preQuote, te, Scoped]
    omega
  | lam _ _ ih => exact ⟨by simp only [te, atTypes, Scoped]; omega, ih _⟩
  | app _ _ ih jh => exact ⟨⟨by simp only [te, atTypes, Scoped]; omega, ih m⟩, jh m⟩
  | tabs _ ih =>
    have z := ih (m+1)
    simp only [List.length_map] at z
    simp only [preQuote, te, erase_isAll, erase_strip, erase_under, Church.ident, Scoped]
    exact ⟨by repeat' first | apply And.intro | omega, z⟩
  | tapp _ _ ih =>
    simp only [preQuote, atTypes, te, erase_isAll, erase_inst, Church.ident, Scoped]
    exact ⟨by repeat' first | apply And.intro | omega, ih m⟩
  | fold _ _ _ ih | unfold _ _ _ ih =>
    exact ⟨by simp only [atTypes, te, Scoped]; omega, ih m⟩
  | conv _ _ _ ih => exact ih m

theorem interpreter_scope : Scoped 0 (te interpreter) := by
  simp only [interpreter, unArrow, unTabs, unTapp, unFold, unUnfold, unAll, symmetry,
    reflTerm, te, Scoped]
  decide

/-- The cost conclusion of 6.4 on the graph of finite erased specialization.
Closedness is derived from the two typing derivations. -/
theorem typed_cost (s : Version) {a b e x r}
    (p : Der .repaired [] [] e (.arrow a b)) (d : Der .repaired [] [] x a)
    (h : Residual (te interpreter) (te (represent s p)) r) :
    NoSlowerCBV (.app r (te x)) (te (.app e x)) := by
  have u : Scoped 0 (.app (te interpreter) (te (represent s p))) :=
    ⟨interpreter_scope, quote_scope s p 0⟩
  exact bridge (fun i => scoped_ground u i (Nat.zero_le _))
    (fun i => scoped_ground (erased_scope d) i (Nat.zero_le _)) (interpret s p) h

end Typed

end Papers.jones_optimal_partial_evaluation
