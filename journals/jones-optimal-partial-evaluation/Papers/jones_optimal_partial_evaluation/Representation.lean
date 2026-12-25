module

public import Papers.jones_optimal_partial_evaluation.PreTyping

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

theorem pair_kind {g t} (h : Kinded .repaired g t star) :
    Kinded .repaired g (isAllType .repaired t) star :=
  .all (.arrow (.arrow (kind_tc (h.weaken star))
    (.arrow (kind_un (h.weaken star)) (.var rfl))) (.var rfl))

theorem strip_kind {g t} (h : Kinded .repaired g t star) :
    Kinded .repaired g (stripType t) star :=
  .all (.arrow (kind_allTy (id_kind _) (.lam (.var rfl)) (h.weaken star)) (.var rfl))

theorem under_kind {g t} (h : Kinded .repaired g t star) :
    Kinded .repaired g (underTypeAt t) star := by
  have b := (h.weaken unary).weaken unary
  exact .all (.all (.arrow
    (.all (.arrow (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
    (.arrow (kind_allTy (id_kind _) (.var rfl) b) (kind_allTy (id_kind _) (.var rfl) b))))

theorem inst_kind {g a b} (h : Kinded .repaired g a star) (w : Kinded .repaired g b star) :
    Kinded .repaired g (instType a b) star :=
  .all (.arrow (kind_allTy (id_kind _) (.var rfl) (h.weaken unary))
    (.app (.var rfl) (w.weaken unary)))

theorem abs_kind : Kinded .repaired [unary] (absType (.var 0)) star :=
  .all (.all (.arrow
    (.arrow (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))
    (.app (.var rfl) (.arrow (.var rfl) (.var rfl)))))

theorem app_kind : Kinded .repaired [unary] (appType (.var 0)) star :=
  .all (.all (.arrow (.app (.var rfl) (.arrow (.var rfl) (.var rfl)))
    (.arrow (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))))

theorem tabs_kind : Kinded .repaired [unary] (tabsType .repaired (.var 0)) star := by
  have h : Kinded .repaired [star, unary] (.var 0) star := .var rfl
  exact .all (.arrow (pair_kind h) (.arrow (strip_kind h) (.arrow (under_kind h)
    (.arrow (kind_allTy (id_kind _) (.var rfl) h) (.app (.var rfl) h)))))

theorem tapp_kind : Kinded .repaired [unary] (tappType .repaired (.var 0)) star := by
  have h : Kinded .repaired [star, star, unary] (.var 1) star := .var rfl
  have w : Kinded .repaired [star, star, unary] (.var 0) star := .var rfl
  exact .all (.all (.arrow (pair_kind h) (.arrow (inst_kind h w)
    (.arrow (.app (.var rfl) h) (.app (.var rfl) w)))))

theorem rec_kind (b : Bool) :
    Kinded .repaired [unary] (recursiveType b (.var 0)) star := by
  have f : Kinded .repaired [star, functorK, unary] (.var 1) functorK := .var rfl
  have a : Kinded .repaired [star, functorK, unary] (.var 0) star := .var rfl
  have v : Kinded .repaired [star, functorK, unary] (.var 2) unary := .var rfl
  have l := Kinded.app v (.app (.app f (.app .mu f)) a)
  have r := Kinded.app v (.app (.app .mu f) a)
  cases b with
  | true => exact .all (.all (.arrow l r))
  | false => exact .all (.all (.arrow r l))

/-- Theorem 6.1 for the repaired typing rules and evidence generator. -/
theorem represent_typed {e t} (p : Der .repaired [] [] e t) :
    Nonempty (Der .repaired [] [] (represent .repaired p) (expType .repaired t)) := by
  obtain ⟨q⟩ := pre_typed p (by intro i a; simp)
  have h : insertV 0 t = t.weaken := by
    unfold insertV Ty.weaken
    congr 1
  change Der _ [unary] (handlers (.var 0)) _ (.app (.var 0) (insertV 0 t)) at q
  rw [h] at q
  exact ⟨.tabs (.lam abs_kind (.lam app_kind (.lam tabs_kind
    (.lam tapp_kind (.lam (rec_kind true) (.lam (rec_kind false) q))))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
