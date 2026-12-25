module

public import Papers.jones_optimal_partial_evaluation.Preservation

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

/-- Insert an index at k. This reindexes the remaining variables across substitution. -/
@[expose] def bump (k i : Nat) := if i < k then i else i+1

private theorem remove_bump (k i : Nat) (m : Mode) (x : A) :
    plug k x (var m (bump k i)) = var m i := by
  unfold bump
  simp only [plug]
  repeat' first | rfl | omega | split | (congr 1 <;> omega)

variable {k : Nat} {a x : A} {s : Option Nat} {g d : List Nat}

/-- B.4 with arbitrary context split. Insertion lifts both remaining contexts. -/
theorem unlimited_subst
    (h : WF (g.map (bump k) ++ k :: d.map (bump k)) (s.map (bump k)) a)
    (r : WF (g ++ d) none x) : WF (g ++ d) s (plug k x a) := by
  apply h.sub k x
  · intro i hi
    rcases List.mem_append.mp hi with l | z
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp l
      rw [remove_bump]
      exact .ordinary (List.mem_append.mpr (.inl hj))
    rcases List.mem_cons.mp z with eq | e
    · subst i; simpa [plug] using r
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp e
    rw [remove_bump]
    exact .ordinary (List.mem_append.mpr (.inr hj))
  · intro i hi
    cases s with
    | none => contradiction
    | some j => cases hi; rw [remove_bump]; exact .affine

/-- B.5 for any affine index. -/
theorem affine_subst (h : WF (g.map (bump k)) (some k) a)
    (r : WF g s x) : WF g s (plug k x a) := by
  apply h.sub k x
  · intro i hi
    obtain ⟨_, hj, rfl⟩ := List.mem_map.mp hi
    rw [remove_bump]
    exact .ordinary hj
  · intro i hi
    cases hi
    simpa [plug] using r

end Affine

end Papers.jones_optimal_partial_evaluation
