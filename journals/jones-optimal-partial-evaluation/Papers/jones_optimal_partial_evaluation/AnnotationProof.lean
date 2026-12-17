module

public import Papers.jones_optimal_partial_evaluation.Annotation
public import Papers.jones_optimal_partial_evaluation.Safety
public import Papers.jones_optimal_partial_evaluation.Confluence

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
open Mode

/-- A term is closed when every de Bruijn occurrence is bound. -/
@[expose] def Ground (e : Term) := ∀ i, uses i e = 0

private def Fits (env : List Mode) (g : List Nat) (s : Option Nat) (a : Term) :=
  ∀ i, 0 < uses i a →
    (env[i]?.getD many = many ∧ i ∈ g) ∨
    (env[i]?.getD many = one ∧ s = some i ∧ uses i a ≤ 1)

private theorem part {env g s a b} (h : Fits env g s a) (t : Option Nat)
    (le : ∀ i, uses i b ≤ uses i a)
    (slot : ∀ i, s = some i → 0 < uses i b → t = some i) : Fits env g t b := by
  intro i hi
  rcases h i (Nat.lt_of_lt_of_le hi (le i)) with u | ⟨m, e, n⟩
  · exact .inl u
  · exact .inr ⟨m, slot i e hi, Nat.le_trans (le i) n⟩

private theorem under {env g s a} (h : Fits env g s (.lam a)) (i : Nat)
    (hi : 0 < uses (i+1) a) : env[i]?.getD many = many ∧ i ∈ g := by
  rcases h i (by simp [uses]; omega) with u | ⟨_, _, n⟩
  · exact u
  · simp only [uses] at n; omega

private theorem mark_wf (a : Term) {env g s} (h : Fits env g s a) :
    WF g s (mark env a) := by
  induction a generalizing env g s with
  | var i =>
    rcases h i (by simp [uses]) with ⟨m, e⟩ | ⟨m, rfl, _⟩
    · rw [mark, m]; exact .ordinary e
    · rw [mark, m]; exact .affine
  | app f x ih jh =>
    have u : ∀ i, uses i f ≤ uses i (.app f x) := fun _ => Nat.le_add_right _ _
    have v : ∀ i, uses i x ≤ uses i (.app f x) := fun _ => Nat.le_add_left _ _
    cases s with
    | none => exact .apply (.left none) (ih (part h _ u (by simp))) (jh (part h _ v (by simp)))
    | some k =>
      by_cases oneF : env[k]?.getD many = one ∧ 0 < uses k f
      · have noX : uses k x = 0 := by
          rcases h k (Nat.lt_of_lt_of_le oneF.2 (u k)) with e | e
          · rw [oneF.1] at e; cases e.1
          · have l := e.2.2
            simp only [uses] at l
            have := oneF.2
            omega
        apply WF.apply (.left _)
        · exact ih (part h _ u (fun _ e _ => e))
        · apply jh
          apply part h _ v
          intro i e pos
          cases e; omega
      · apply WF.apply (.right _)
        · apply ih
          intro i pos
          rcases h i (Nat.lt_of_lt_of_le pos (u i)) with e | ⟨m, eq, _⟩
          · exact .inl e
          · cases eq; exact (oneF ⟨m, pos⟩).elim
        · exact jh (part h _ v (fun _ e _ => e))
  | lam b ih =>
    simp only [mark]
    split
    · rename_i le
      apply WF.linear
      apply ih
      intro i pos
      cases i with
      | zero => exact .inr ⟨rfl, rfl, le⟩
      | succ i =>
        have t := under h i pos
        exact .inl ⟨t.1, List.mem_map.mpr ⟨_, t.2, rfl⟩⟩
    · apply WF.unlimited
      apply ih
      intro i pos
      cases i with
      | zero => exact .inl ⟨rfl, by simp⟩
      | succ i =>
        have t := under h i pos
        exact .inl ⟨t.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, t.2, rfl⟩)⟩

/-- Free variables are permitted in the unlimited context. -/
theorem annotate_open {e} {g : List Nat} (scope : ∀ i, 0 < uses i e → i ∈ g) :
    WF g none (annotate e) := by
  apply mark_wf
  intro i hi
  exact .inl ⟨by simp, scope i hi⟩

theorem annotate_wf {e} (h : Ground e) : WF [] none (annotate e) := by
  apply mark_wf
  intro i hi
  rw [h i] at hi
  contradiction

end Affine

end Papers.jones_optimal_partial_evaluation
