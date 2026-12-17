module

public import Papers.jones_optimal_partial_evaluation.Quotation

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
open K

/-- Put the six handlers and representation family outside the source context. -/
@[expose] def openQuote (s : Version) {g d e t} (p : Der .repaired g d e t) :=
  preQuote s p d.length g.length

/-- A type equal, but not syntactically identical, to the identity type. -/
@[expose] def alternate := Ty.app idTy identityTy

theorem alternate_equal : Equal alternate identityTy := .beta star (.var 0) identityTy

theorem alternate_kind : Kinded .repaired [] alternate star :=
  .app (.lam (.var rfl)) (identity_kind _)

/-- A closed identity at a fixed monomorphic domain. -/
@[expose] def fixedId := Tm.lam identityTy (.var 0)

/-- Direct and conversion-mediated derivations for the same judgment. -/
@[expose] def fixedDer (convert : Bool) :
    Der .repaired [] [] fixedId (.arrow identityTy identityTy) :=
  if convert then
    .conv (.lam (identity_kind _) (.conv (.var rfl) alternate_equal.symm alternate_kind))
      (.arrow (.refl _) alternate_equal) (.arrow (identity_kind _) (identity_kind _))
  else .lam (identity_kind _) (.var rfl)

/-- The generated pre-representations depend on the derivation, not only its conclusion. -/
theorem distinct_outputs :
    openQuote .repaired (fixedDer false) ≠ openQuote .repaired (fixedDer true) := by
  let test : Tm → Bool
    | .app (.tapp _ (.all _ _)) _ => true
    | _ => false
  intro h
  have bad : true = false := congrArg test h
  contradiction

/-- Environment of the six handlers immediately below the wrapper. -/
@[expose] def handlers (v : Ty) :=
  [recursiveType false v, recursiveType true v, tappType .repaired v,
   tabsType .repaired v, appType v, absType v]

/-- Both different outputs have the same target type in the handler context. -/
theorem both_typed (b : Bool) :
    Nonempty (Der .repaired [unary] (handlers (.var 0)) (openQuote .repaired (fixedDer b))
      (.app (.var 0) (.arrow identityTy identityTy))) := by
  have a : Kinded .repaired [unary] identityTy star :=
    .all (.arrow (.var rfl) (.var rfl))
  have v : Kinded .repaired [unary] (.var 0) unary := .var rfl
  have z : Kinded .repaired [unary] alternate star := .app (.lam (.var rfl)) a
  let f : Der .repaired [unary] (handlers (.var 0)) (.var 5) (absType (.var 0)) :=
    .var rfl
  cases b with
  | false => exact ⟨.app (.tapp (.tapp f a) a) (.lam (.app v a) (.var rfl))⟩
  | true =>
    have eq := Equal.app (.refl (.var 0)) alternate_equal
    exact ⟨.conv (.app (.tapp (.tapp f a) z)
      (.lam (.app v a) (.conv (.var rfl) eq.symm (.app v z))))
      (.app (.refl _) (.arrow (.refl _) alternate_equal)) (.app v (.arrow a a))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
