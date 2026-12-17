module

public import Papers.jones_optimal_partial_evaluation.Representation
public import Papers.jones_optimal_partial_evaluation.Interpreter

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

/-- The reflexivity, symmetry and second projection types used by Figure 17. -/
@[expose] def reflType := Ty.all star (eqTy (.var 0) (.var 0))

/-- Transport equality in the reverse direction. -/
@[expose] def symmetryType :=
  Ty.all star (.all star (.arrow (eqTy (.var 1) (.var 0)) (eqTy (.var 0) (.var 1))))

/-- Specialize the second projection at the quantified type. -/
@[expose] def unAllType :=
  Ty.all star (.arrow (isAllType .repaired (.var 0)) (unType (.var 0)))

theorem refl_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d reflTerm reflType) :=
  ⟨.tabs (.tabs (.lam (.app (.var rfl) (.var rfl)) (.var rfl)))⟩

theorem sym_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d symmetry symmetryType) := by
  let ctx := star :: star :: g
  let a := Ty.var 1
  let b := Ty.var 0
  let ds := eqTy a b :: (d.map Ty.weaken).map Ty.weaken
  let f := Ty.lam star (eqTy (.var 0) (.var 2))
  have ha : Kinded .repaired ctx a star := .var rfl
  have hb : Kinded .repaired ctx b star := .var rfl
  have hf : Kinded .repaired ctx f unary :=
    .lam (kind_eq (.var rfl) (.var rfl))
  let p : Der .repaired ctx ds (.var 0) (eqTy a b) := .var rfl
  obtain ⟨r⟩ := refl_typed ctx ds
  have cv : Equal (.app f a) (eqTy a a) := .beta _ _ _
  have cw : Equal (.app f b) (eqTy b a) := .beta _ _ _
  exact ⟨.tabs (.tabs (.lam (kind_eq ha hb)
    (.app (.conv (.tapp p hf) (.arrow cv cw) (.arrow (kind_eq ha ha) (kind_eq hb ha)))
      (.tapp r ha))))⟩

theorem unAll_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unAll unAllType) := by
  let ds := isAllType .repaired (.var 0) :: d.map Ty.weaken
  have h : Kinded .repaired (star :: g) (.var 0) star := .var rfl
  let p : Der .repaired (star :: g) ds (.var 0) (isAllType .repaired (.var 0)) := .var rfl
  exact ⟨.tabs (.lam (pair_kind h) (.app (.tapp p (kind_un h))
    (.lam (kind_tc h) (.lam (kind_un h) (.var rfl)))))⟩

theorem id_eq (t : Ty) : Equal (.app idTy t) t := .beta star (.var 0) t

theorem unAbs_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unArrow (absType idTy)) := by
  have a : Kinded .repaired (star :: star :: g) (.var 1) star := .var rfl
  have b : Kinded .repaired (star :: star :: g) (.var 0) star := .var rfl
  have i := id_kind (star :: star :: g)
  exact ⟨.tabs (.tabs (.conv (.lam (.arrow a b) (.var rfl))
    (.arrow (.arrow (id_eq _).symm (id_eq _).symm) (id_eq _).symm)
    (.arrow (.arrow (.app i a) (.app i b)) (.app i (.arrow a b)))))⟩

theorem unApp_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unArrow (appType idTy)) := by
  have a : Kinded .repaired (star :: star :: g) (.var 1) star := .var rfl
  have b : Kinded .repaired (star :: star :: g) (.var 0) star := .var rfl
  have i := id_kind (star :: star :: g)
  exact ⟨.tabs (.tabs (.conv (.lam (.arrow a b) (.var rfl))
    (.arrow (id_eq _).symm (.arrow (id_eq _).symm (id_eq _).symm))
    (.arrow (.app i (.arrow a b)) (.arrow (.app i a) (.app i b)))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
