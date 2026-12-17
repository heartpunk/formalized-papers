module

public import Papers.jones_optimal_partial_evaluation.Renaming
public import Papers.jones_optimal_partial_evaluation.Evidence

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

variable {g : List K} {k : K} {a b t : Ty}

theorem kind_branch {f out inp u} (hf : Kinded .repaired g f binary)
    (ho : Kinded .repaired g out unary) (hi : Kinded .repaired g inp unary)
    (hu : Kinded .repaired g u muK) (ht : Kinded .repaired g t star) :
    Kinded .repaired g (branch f out inp u t) star :=
  .app (.app (.app (.app (.app .typecase hf) ho) hi) hu) ht

theorem kind_allTy {out inp} (ho : Kinded .repaired g out unary)
    (hi : Kinded .repaired g inp unary) (ht : Kinded .repaired g t star) :
    Kinded .repaired g (allTy out inp t) star :=
  kind_branch (.lam (.lam (inhabit_kind star _))) ho hi
    (.lam (.lam (inhabit_kind star _))) ht

theorem kind_eq (ha : Kinded .repaired g a star) (hb : Kinded .repaired g b star) :
    Kinded .repaired g (eqTy a b) star :=
  .all (.arrow (.app (.var rfl) (ha.weaken _)) (.app (.var rfl) (hb.weaken _)))

theorem eq_congr {x y} (hx : Equal a x) (hy : Equal b y) : Equal (eqTy a b) (eqTy x y) :=
  .all (.arrow (.app (.refl _) (hx.rename Nat.succ)) (.app (.refl _) (hy.rename Nat.succ)))

/-- Construct the equality witness using two conversions to the same type. -/
def evidence {g : List K} {a b t : Ty} (d : List Ty) (ht : Kinded .repaired g t star)
    (ha : Kinded .repaired g a star) (hb : Kinded .repaired g b star)
    (l : Equal a t) (r : Equal b t) : Der .repaired g d (reflAt t) (eqTy a b) :=
  .conv (.tabs (.lam (.app (.var rfl) (ht.weaken _)) (.var rfl)))
    (eq_congr l.symm r.symm) (kind_eq ha hb)

theorem kind_tc (h : Kinded .repaired g t star) : Kinded .repaired g (tcType t) star := by
  have w := (((h.weaken binary).weaken unary).weaken unary).weaken muK
  exact .all (.all (.all (.all (kind_eq
    (kind_branch (.var rfl) (.var rfl) (.var rfl) (.var rfl) w)
    (kind_allTy (.var rfl) (.var rfl) w)))))

theorem kind_un (h : Kinded .repaired g t star) : Kinded .repaired g (unType t) star :=
  .all (kind_eq (kind_allTy (.var rfl) (.lam (.var rfl)) (h.weaken unary))
    (.app (.var rfl) (h.weaken unary)))

/-- D.3(1). -/
theorem tc_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star) :
    Nonempty (Der .repaired g d (tcProof .repaired k t) (tcType (.all k t))) := by
  have w := (((h.weaken binary).weaken unary).weaken unary).weaken muK
  change Kinded _ _ (liftMany (.all k t) 4) _ at w
  rw [lift_rename, Ty.rename] at w
  unfold tcType
  rw [lift_rename, Ty.rename]
  have body : Kinded .repaired (k :: muK :: unary :: unary :: binary :: g)
      (beneath 4 t) star := by cases w; assumption
  refine ⟨.tabs (.tabs (.tabs (.tabs (evidence _ ?_ ?_ ?_ ?_ ?_))))⟩
  · exact .app (.var rfl) (.all (.app (.var rfl) body))
  · exact kind_branch (.var rfl) (.var rfl) (.var rfl) (.var rfl) w
  · exact kind_allTy (.var rfl) (.var rfl) w
  · exact .allCase _ _ _ _ _ _
  · exact .allCase _ _ _ _ _ _

/-- D.3(2). -/
theorem un_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star) :
    Nonempty (Der .repaired g d (unProof .repaired k t) (unType (.all k t))) := by
  have w := h.weaken unary
  refine ⟨.tabs (evidence _ ?_ ?_ ?_ ?_ (.refl _))⟩
  · exact .app (.var rfl) w
  · exact kind_allTy (.var rfl) (.lam (.var rfl)) w
  · exact .app (.var rfl) w
  · exact .trans (.allCase _ _ _ _ _ _)
      (.app (.refl _) (.all (.beta star (.var 0) _)))

/-- D.3(3), using the encoded pair rather than the truncated printed type. -/
theorem isAll_typed (d : List Ty) (h : Kinded .repaired g (.all k t) star) :
    Nonempty (Der .repaired g d (isAll .repaired k t) (isAllType .repaired (.all k t))) := by
  have w : Kinded .repaired (star :: g) (.all k (beneath 1 t)) star := h.weaken star
  let u := Ty.all k (beneath 1 t)
  let f := Ty.arrow (tcType u) (.arrow (unType u) (.var 0))
  let z := f :: d.map Ty.weaken
  obtain ⟨p⟩ := tc_typed z w
  obtain ⟨q⟩ := un_typed z w
  exact ⟨.tabs (.lam (.arrow (kind_tc w) (.arrow (kind_un w) (.var rfl)))
    (.app (.app (.var rfl) p) q))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
