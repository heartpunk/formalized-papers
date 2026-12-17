module

public import Papers.jones_optimal_partial_evaluation.Literal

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

/-- Figure 14's literal typing rules cannot introduce a term-level type application. -/
@[expose] def noTypeApp : Tm → Bool
  | .var _ => true
  | .lam _ e | .tabs _ e | .fold _ _ e | .unfold _ _ e => noTypeApp e
  | .app f x => noTypeApp f && noTypeApp x
  | .tapp _ _ => false

theorem printed_fragment {g d e t} (p : Der .printed g d e t) : noTypeApp e = true := by
  induction p <;> simp_all only [elimTerm, noTypeApp, Bool.and_self]

/-- The literal Figure 16 output for a closed, printed input cannot have any
printed type, regardless of how the free variable in UnderAll is resolved. -/
theorem printed_quotation_failure (third : Ty) :
    ∃ e t q, Nonempty (Der .printed [] [] e t) ∧ Literal [] [] 0 0 e t q ∧
      ∀ u, ¬ Nonempty (Der .printed [] [] (literalWrap third q) u) := by
  refine ⟨_, _, _, ⟨polyId .printed⟩, literal_identity, ?_⟩
  rintro u ⟨p⟩
  have bad : false = true := printed_fragment p
  contradiction

end Typed

end Papers.jones_optimal_partial_evaluation
