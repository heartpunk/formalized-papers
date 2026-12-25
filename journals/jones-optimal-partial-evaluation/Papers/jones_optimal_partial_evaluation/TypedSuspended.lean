module

public import Papers.jones_optimal_partial_evaluation.Suspended
public import Papers.jones_optimal_partial_evaluation.TypedCost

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
open K Affine Affine.DB

/-- Negative recursive type operator R ↦ λA. R A → A. -/
@[expose] def loopF :=
  Ty.lam unary (.lam star (.arrow (.app (.var 1) (.var 0)) (.var 0)))

/-- Fixed point at the polymorphic identity type. -/
@[expose] def loopTy := recTy loopF identityTy

theorem loop_kind : Kinded .repaired [] loopF functorK :=
  .lam (.lam (.arrow (.app (.var rfl) (.var rfl)) (.var rfl)))

theorem loop_index : Kinded .repaired [] loopTy star :=
  .app (.app .mu loop_kind) (identity_kind _)

theorem loop_layer : Equal (layer loopF identityTy) (.arrow loopTy identityTy) :=
  .trans (.app (.beta unary (.lam star (.arrow (.app (.var 1) (.var 0)) (.var 0)))
    (.app .mu loopF)) (.refl _))
    (.beta star (.arrow (.app (.app .mu loopF) (.var 0)) (.var 0)) identityTy)

/-- A typed version of self-application. -/
@[expose] def self := Tm.lam loopTy
  (.app (.unfold loopF identityTy (.var 0)) (.var 0))

/-- Derivation in any enclosing term context. -/
def selfDer (d : List Ty) : Der .repaired [] d self (.arrow loopTy identityTy) :=
  .lam loop_index (.app (.conv (.unfold loop_kind (identity_kind _) (.var rfl))
    loop_layer (.arrow loop_index (identity_kind _))) (.var rfl))

/-- Closed typed function whose erasure is the suspended loop. -/
@[expose] def delayed :=
  Tm.lam identityTy (.lam identityTy (.app self (.fold loopF identityTy self)))

/-- An explicit input derivation for the quoter. -/
@[expose] def delayedDer :
    Der .repaired [] [] delayed (.arrow identityTy (.arrow identityTy identityTy)) :=
  .lam (identity_kind _) (.lam (identity_kind _) (.app (selfDer _)
    (.fold loop_kind (identity_kind _) (.conv (selfDer _) loop_layer.symm
      (.app (.app loop_kind (.app .mu loop_kind)) (identity_kind _))))))

theorem delayed_cost : Time (.app delayed (.tabs star (.lam (.var 0) (.var 0)))) 1 :=
  suspended_cost

/-- No specialization-safe normal form of the erased interpretation.
This concerns the erased graph, independent of the strategy implemented by mix. -/
theorem no_erased_result (s : Version) :
    ¬ ∃ t, Residual (te interpreter) (te (represent s delayedDer)) t := by
  have u : Scoped 0 (.app (te interpreter) (te (represent s delayedDer))) :=
    ⟨interpreter_scope, quote_scope s delayedDer 0⟩
  exact suspended_no_result (fun i => scoped_ground u i (Nat.zero_le _))
    (interpret s delayedDer)

end Typed

end Papers.jones_optimal_partial_evaluation
