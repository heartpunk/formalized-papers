module

public import Papers.jones_optimal_partial_evaluation.KindSubstitution
public import Papers.jones_optimal_partial_evaluation.Handlers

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

variable {g : List K} {k : K} {t a : Ty}

theorem all_body (h : Kinded .repaired g (.all k t) star) :
    Kinded .repaired (k :: g) t star := by cases h; assumption

theorem id_kind (g : List K) : Kinded .repaired g idTy unary := .lam (.var rfl)

/-- D.4(2), eliminating a vacuous universal. -/
theorem strip_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star) :
    Nonempty (Der .repaired g d (stripAll k) (stripType (.all k t))) := by
  let f := Ty.lam star (.var 1)
  have z := h.weaken star
  have eq : Equal (allTy idTy f (Ty.all k t).weaken) (.all k (.var 1)) :=
    .trans (all_id k f (beneath 1 t)) (.all (.beta star (.var 2) _))
  have hf : Kinded .repaired (star :: g) f unary := .lam (.var rfl)
  refine ⟨.tabs (.conv (.lam (.all (.var rfl)) (.tapp (.var rfl) (inhabit_kind k _)))
    (.arrow eq.symm (.refl _)) (.arrow (kind_allTy (id_kind _) hf z) (.var rfl)))⟩

/-- D.4(3), instantiating at the supplied argument. -/
theorem inst_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star)
    (ha : Kinded .repaired g a k) :
    Nonempty (Der .repaired g d (inst k t a) (instType (.all k t) (Ty.sub 0 a t))) := by
  have z := h.weaken unary
  have v : Kinded .repaired (unary :: g) (.var 0) unary := .var rfl
  have b : Kinded .repaired (k :: unary :: g) (beneath 1 t) star := all_body z
  have u := Kinded.all (Kinded.app (v.weaken k) b)
  have eq := all_id k (.var 0) (beneath 1 t)
  have same : Ty.sub 0 a.weaken (beneath 1 t) = (Ty.sub 0 a t).weaken :=
    (rename_beta t a Nat.succ).symm
  refine ⟨.tabs (.conv (.lam u (.tapp (.var rfl) (ha.weaken unary)))
    (.arrow eq.symm ?_) (.arrow (kind_allTy (id_kind _) v z)
      (.app v (((all_body h).beta ha).weaken unary))))⟩
  change Equal (.app (.var 0) (Ty.sub 0 a.weaken (beneath 1 t))) _
  rw [same]
  exact .refl _

/-- D.4(1), with the bound argument substituted for the printed free A. -/
theorem under_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star) :
    Nonempty (Der .repaired g d (underAll k t) (underTypeAt (.all k t))) := by
  have z := (h.weaken unary).weaken unary
  change Kinded _ _ (liftMany (.all k t) 2) _ at z
  rw [lift_rename, Ty.rename] at z
  let b := beneath 2 t
  let ctx := unary :: unary :: g
  have hb : Kinded .repaired (k :: ctx) b star := all_body z
  have v : Kinded .repaired ctx (.var 1) unary := .var rfl
  have w : Kinded .repaired ctx (.var 0) unary := .var rfl
  let f := Ty.all star (.arrow (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))
  have hf : Kinded .repaired ctx f star :=
    .all (.arrow (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))
  let x := Ty.all k (.app (.var 2) b)
  let ds := x :: f :: (d.map Ty.weaken).map Ty.weaken
  have arg : Nonempty (Der .repaired (k :: ctx) (ds.map Ty.weaken)
      (.tapp (.var 0) (.var 0)) (.app (.var 2) b)) := by
    have r : Der .repaired (k :: ctx) (ds.map Ty.weaken) (.var 0) x.weaken := .var rfl
    have u : Kinded .repaired (k :: ctx) (.var 0) k := .var rfl
    have p := Der.tapp r u
    change Der _ _ _ _ (.app (.var 2) (Ty.sub 0 (.var 0) (b.rename (up Nat.succ)))) at p
    rw [cancel_beneath] at p
    exact ⟨p⟩
  obtain ⟨arg⟩ := arg
  let fn : Der .repaired (k :: ctx) (ds.map Ty.weaken) (.var 1) f.weaken := .var rfl
  let useFn : Der .repaired (k :: ctx) (ds.map Ty.weaken) (.tapp (.var 1) b)
      (.arrow (.app (.var 2) b) (.app (.var 1) b)) := .tapp fn hb
  unfold underTypeAt
  simp only [lift_rename, Ty.rename]
  refine ⟨.tabs (.tabs (.lam hf (.conv (.lam (.all (.app (v.weaken k) hb))
    (.tabs (.app useFn arg)))
    (.arrow (all_id k (.var 1) b).symm (all_id k (.var 0) b).symm)
    (.arrow (kind_allTy (id_kind _) v z) (kind_allTy (id_kind _) w z)))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
