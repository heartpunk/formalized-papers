module

public import Papers.jones_optimal_partial_evaluation.SpecializeHandlers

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

theorem v_kind (g : List K) :
    Kinded .repaired (g ++ [unary]) (.var g.length) unary := by
  apply Kinded.var
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- D.5 existence on an explicit derivation in a well-formed environment.
The pre-representation is computed by openQuote, including the conversion clause. -/
theorem pre_typed {g d e t} (p : Der .repaired g d e t) (f : Formed g d) :
    Nonempty (Der .repaired (g ++ [unary]) (target g.length d) (openQuote .repaired p)
      (.app (.var g.length) (insertV g.length t))) := by
  unfold openQuote
  induction p with
  | var h => exact ⟨.var (target_var _ h)⟩
  | @lam g d a e b ha q ih =>
    obtain ⟨z⟩ := ih (f.cons ha)
    have h := insert_kind ha
    obtain ⟨op⟩ := abs_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+5]? = some (absType (.var g.length)))
      h (insert_kind (q.kind (f.cons ha)))
    exact ⟨.app op (.lam (.app (v_kind g) h) z)⟩
  | @app g d u x a b p q ih jh =>
    obtain ⟨z⟩ := ih f
    obtain ⟨w⟩ := jh f
    obtain ⟨op⟩ := app_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+4]? = some (appType (.var g.length)))
      (insert_kind (q.kind f)) (insert_kind ((p.app q).kind f))
    exact ⟨.app (.app op z) w⟩
  | @tabs g d k e b p ih =>
    obtain ⟨z⟩ := ih (f.raise k)
    simp only [List.length_cons, List.length_map, List.cons_append, ← target_raise] at z
    have h := insert_kind ((Der.tabs p).kind f)
    rw [insert_all] at h
    obtain ⟨op⟩ := tabs_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+3]? = some (tabsType .repaired (.var g.length))) h
    obtain ⟨u⟩ := isAll_typed (target g.length d) h
    obtain ⟨s⟩ := strip_typed (target g.length d) h
    obtain ⟨w⟩ := under_typed (target g.length d) h
    rw [insert_all]
    exact ⟨.app (.app (.app (.app op u) s) w)
      (.conv (.tabs z) (all_id k (.var g.length) _).symm
        (kind_allTy (id_kind _) (v_kind g) h))⟩
  | @tapp g d e k b a p ha ih =>
    obtain ⟨z⟩ := ih f
    have h := insert_kind (p.kind f)
    rw [insert_all] at h z
    have y := insert_kind ((Der.tapp p ha).kind f)
    obtain ⟨op⟩ := tapp_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+2]? = some (tappType .repaired (.var g.length))) h y
    obtain ⟨u⟩ := isAll_typed (target g.length d) h
    obtain ⟨i⟩ := inst_typed (target g.length d) h (insert_kind ha)
    rw [← insert_beta] at i
    exact ⟨.app (.app (.app op u) i) z⟩
  | @fold g d u a e hu ha _ ih =>
    obtain ⟨z⟩ := ih f
    obtain ⟨op⟩ := fold_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+1]? = some (recursiveType true (.var g.length)))
      (insert_kind hu) (insert_kind ha)
    exact ⟨.app op z⟩
  | @unfold g d u a e hu ha _ ih =>
    obtain ⟨z⟩ := ih f
    obtain ⟨op⟩ := unfold_at g.length
      (by rw [target_handler]; rfl :
        (target g.length d)[d.length+0]? = some (recursiveType false (.var g.length)))
      (insert_kind hu) (insert_kind ha)
    exact ⟨.app op z⟩
  | @conv g d e a b _ eq hb ih =>
    obtain ⟨z⟩ := ih f
    exact ⟨.conv z (.app (.refl _) (eq.rename (fun i => if i < g.length then i else i+1)))
      (.app (v_kind g) (insert_kind hb))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
