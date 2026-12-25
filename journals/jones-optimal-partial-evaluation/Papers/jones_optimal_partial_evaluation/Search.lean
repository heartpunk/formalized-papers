module

public import Papers.jones_optimal_partial_evaluation.Bridge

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

namespace Affine
open Mode A

/-- Root contractions from Figure 9. -/
@[expose] def contracts : A → A → List A
  | lam one b, x => [plug 0 x b]
  | lam many b, x@(lam _ _) => [plug 0 x b]
  | lam many b, x@(var many _) => [plug 0 x b]
  | _, _ => []

/-- Untyped counterpart of Figure 20 on annotated argument syntax. -/
@[expose] def valueOrUnlimited : A → Bool
  | lam _ _ | var many _ => true
  | _ => false

/-- The application branch of Figure 20 on exposed syntax. None means residualize. -/
@[expose] def semAppRoot (f x : A) : Option A :=
  match f with
  | lam m b => if m == one || valueOrUnlimited x then some (plug 0 x b) else none
  | _ => none

theorem semAppRoot_contracts (f x : A) : (semAppRoot f x).toList = contracts f x := by
  cases f with
  | lam m b =>
    cases m <;> cases x with
    | var n _ => cases n <;> rfl
    | _ => rfl
  | _ => rfl

/-- All strong successors, including both application positions and abstraction bodies. -/
@[expose] def next : A → List A
  | var _ _ => []
  | lam m b => (next b).map (lam m)
  | app f x => contracts f x ++ (next f).map (fun g => app g x) ++ (next x).map (app f)

theorem SSR.mem_next {a b} (h : SSR a b) : b ∈ next a := by
  induction h with
  | value | affine | variableArg => simp [next, contracts]
  | left _ ih =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | right _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
  | under _ ih => exact List.mem_map.mpr ⟨_, ih, rfl⟩

theorem of_contract {f x y} (h : y ∈ contracts f x) : SSR (app f x) y := by
  unfold contracts at h
  split at h
  · simp only [List.mem_singleton] at h
    subst y
    exact .affine _ _
  · simp only [List.mem_singleton] at h
    subst y
    exact .value _ _ _
  · simp only [List.mem_singleton] at h
    subst y
    exact .variableArg _ _
  · contradiction

theorem of_next {a b} (h : b ∈ next a) : SSR a b := by
  induction a generalizing b with
  | var => simp [next] at h
  | lam _ _ ih =>
    obtain ⟨_, hx, rfl⟩ := List.mem_map.mp h
    exact .under (ih hx)
  | app _ _ ih jh =>
    simp only [next, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨_, h, rfl⟩) | ⟨_, h, rfl⟩
    · exact of_contract h
    · exact .left (ih h)
    · exact .right (jh h)

/-- Exact-depth search. The depth ranges over all naturals in the graph theorem. -/
@[expose] def results : Nat → A → List A
  | 0, a => if (next a).isEmpty then [a] else []
  | k+1, a => (next a).flatMap (results k)

theorem results_sound {a b k} (h : b ∈ results k a) : Red a b ∧ ∀ t, ¬ SSR b t := by
  induction k generalizing a with
  | zero =>
    simp only [results] at h
    split at h
    · rename_i empty
      obtain rfl := List.mem_singleton.mp h
      refine ⟨.refl _, fun _ step => ?_⟩
      have mem := step.mem_next
      rw [List.isEmpty_iff.mp empty] at mem
      contradiction
    · contradiction
  | succ _ ih =>
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨r, nf⟩ := ih hb
    exact ⟨.cons (of_next hx) r, nf⟩

theorem results_complete {a b} (r : Red a b) (nf : ∀ t, ¬ SSR b t) :
    ∃ k, b ∈ results k a := by
  induction r with
  | refl a =>
    have h : next a = [] := by
      cases e : next a with
      | nil => rfl
      | cons x xs => exact (nf x (of_next (by rw [e]; exact .head _))).elim
    exact ⟨0, by simp [results, h]⟩
  | cons step _ ih =>
    obtain ⟨k, hk⟩ := ih nf
    exact ⟨k+1, List.mem_flatMap.mpr ⟨_, step.mem_next, hk⟩⟩

/-- Section 5 annotate, normalize and erase, as an enumeration of the partial function. -/
@[expose] def specializeAt (k : Nat) (f x : Term) :=
  (results k (annotate (.app f x))).map erase

theorem search_exact (f x t : Term) : (∃ k, t ∈ specializeAt k f x) ↔ Residual f x t := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact ⟨a, results_sound ha, rfl⟩
  · rintro ⟨a, ⟨r, nf⟩, rfl⟩
    obtain ⟨k, hk⟩ := results_complete r nf
    exact ⟨k, List.mem_map.mpr ⟨a, hk, rfl⟩⟩

end Affine

end Papers.jones_optimal_partial_evaluation
