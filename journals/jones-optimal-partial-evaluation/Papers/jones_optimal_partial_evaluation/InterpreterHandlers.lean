module

public import Papers.jones_optimal_partial_evaluation.InterpreterEvidence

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

theorem unTabs_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unTabs (tabsType .repaired idTy)) := by
  let a := Ty.var 0
  let z := allTy idTy idTy a
  let ds := z :: underTypeAt a :: stripType a :: isAllType .repaired a :: d.map Ty.weaken
  have h : Kinded .repaired (star :: g) a star := .var rfl
  have i := id_kind (star :: g)
  have hz := kind_allTy i i h
  obtain ⟨u⟩ := unAll_typed (star :: g) ds
  let p : Der .repaired (star :: g) ds (.var 3) (isAllType .repaired a) := .var rfl
  let r := Der.tapp (Der.app (Der.tapp u h) p) i
  have fn := Der.tapp r i
  let x : Der .repaired (star :: g) ds (.var 0) z := .var rfl
  exact ⟨.tabs (.lam (pair_kind h) (.lam (strip_kind h) (.lam (under_kind h)
    (.lam hz (.conv (.app fn (.conv x (id_eq z).symm (.app i hz)))
      (id_eq (.app idTy a)) (.app i h))))))⟩

theorem unTapp_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unTapp (tappType .repaired idTy)) := by
  let a := Ty.var 1
  let b := Ty.var 0
  let z := allTy idTy idTy a
  let ctx := star :: star :: g
  let ds := a :: instType a b :: isAllType .repaired a :: (d.map Ty.weaken).map Ty.weaken
  have ha : Kinded .repaired ctx a star := .var rfl
  have hb : Kinded .repaired ctx b star := .var rfl
  have i := id_kind ctx
  have hz := kind_allTy i i ha
  obtain ⟨u⟩ := unAll_typed ctx ds
  obtain ⟨s⟩ := sym_typed ctx ds
  let p : Der .repaired ctx ds (.var 2) (isAllType .repaired a) := .var rfl
  let instP : Der .repaired ctx ds (.var 1) (instType a b) := .var rfl
  let x : Der .repaired ctx ds (.var 0) a := .var rfl
  let proof := Der.tapp (Der.app (Der.tapp u ha) p) i
  let eq := Der.conv proof (eq_congr (.refl z) (id_eq a)) (kind_eq hz ha)
  let rev := Der.app (Der.tapp (Der.tapp s hz) ha) eq
  let body := Der.app (Der.tapp rev i) (.conv x (id_eq a).symm (.app i ha))
  let result := Der.app (Der.tapp instP i) (.conv body (id_eq z) hz)
  exact ⟨.tabs (.tabs (.lam (pair_kind ha) (.lam (inst_kind ha hb)
    (.conv (.lam ha result) (.arrow (id_eq a).symm (.refl _))
      (.arrow (.app i ha) (.app i hb))))))⟩

theorem unFold_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unFold (recursiveType true idTy)) := by
  let ctx := star :: functorK :: g
  have f : Kinded .repaired ctx (.var 1) functorK := .var rfl
  have a : Kinded .repaired ctx (.var 0) star := .var rfl
  have l := Kinded.app (Kinded.app f (Kinded.app .mu f)) a
  have r := Kinded.app (Kinded.app .mu f) a
  exact ⟨.tabs (.tabs (.conv (.lam l (.fold f a (.var rfl)))
    (.arrow (id_eq _).symm (id_eq _).symm)
    (.arrow (.app (id_kind _) l) (.app (id_kind _) r))))⟩

theorem unUnfold_typed (g : List K) (d : List Ty) :
    Nonempty (Der .repaired g d unUnfold (recursiveType false idTy)) := by
  let ctx := star :: functorK :: g
  have f : Kinded .repaired ctx (.var 1) functorK := .var rfl
  have a : Kinded .repaired ctx (.var 0) star := .var rfl
  have l := Kinded.app (Kinded.app f (Kinded.app .mu f)) a
  have r := Kinded.app (Kinded.app .mu f) a
  exact ⟨.tabs (.tabs (.conv (.lam r (.unfold f a (.var rfl)))
    (.arrow (id_eq _).symm (id_eq _).symm)
    (.arrow (.app (id_kind _) r) (.app (id_kind _) l))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
