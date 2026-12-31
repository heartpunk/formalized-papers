module

/- Source: Joxan Jaffar, Rasool Maghareh, Sangharatna Godboley and Xuan-Linh Ha,
"TracerX: Dynamic Symbolic Execution with Interpolation (Competition Contribution)",
FASE 2020, §1 Example 1, Figs. 2–3. https://doi.org/10.1007/978-3-030-45234-6_28
Paper © 2020 The Authors, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Independent Lean definitions and derived proofs; not a port of numbered theorems.
Original Lean code: MIT OR Apache-2.0. No author endorsement is implied.
-/

public import Std

@[expose] public section

namespace Papers.tracerx_fase_2020

/-- Local safety subsumption at a fixed continuation. -/
theorem subsumed_safe {S : Type} {context interpolant safe : S → Prop}
    (entails : ∀ s, context s → interpolant s)
    (sound : ∀ s, interpolant s → safe s) :
    ∀ s, context s → safe s := fun s h => sound s (entails s h)

/-- The two conditionals of Fig. 2. -/
def first (x : Int) (b₁ : Bool) : Int := if b₁ then x + 12 else x
/-- The second conditional in Fig. 2: add 15 when the second Boolean is true, otherwise leave
the store value unchanged. -/
def second (x : Int) (b₂ : Bool) : Int := if b₂ then x + 15 else x
/-- Evaluate the two conditionals of Fig. 2 from its initialized value zero, returning the
final integer. -/
def run (b₁ b₂ : Bool) : Int := second (first 0 b₁) b₂
/-- The assertion of Fig. 2 succeeds precisely when the final value is not 28. -/
def safe (x : Int) : Prop := x ≠ 28

/-- Guarded weakest precondition at nodes 4a and 4b, for fixed b₂. -/
def suffixWP (x : Int) (b₂ : Bool) : Prop :=
  (b₂ = true → x ≠ 13) ∧ (b₂ = false → x ≠ 28)

theorem suffix_wp_exact (x : Int) (b₂ : Bool) :
    suffixWP x b₂ ↔ safe (second x b₂) := by
  cases b₂ <;> simp [suffixWP, safe, second] <;> omega

/-- Paper's conjunctive approximation, forgetting b₂. -/
def interpolant (x : Int) : Prop := x ≠ 13 ∧ x ≠ 28

theorem interpolant_exact_for_all_choices (x : Int) :
    interpolant x ↔ ∀ b₂, safe (second x b₂) := by
  constructor
  · intro h b₂
    apply (suffix_wp_exact x b₂).mp
    exact ⟨fun _ => h.1, fun _ => h.2⟩
  · intro h
    exact ⟨((suffix_wp_exact x true).mpr (h true)).1 rfl,
      ((suffix_wp_exact x false).mpr (h false)).2 rfl⟩

theorem first_update_wp (x : Int) :
    interpolant (x + 12) ↔ x ≠ 1 ∧ x ≠ 16 := by
  simp [interpolant]
  omega

/-- Initial-node condition in Fig. 3, before substituting x = 0. -/
def rootInterpolant (x : Int) : Prop :=
  x ≠ 1 ∧ x ≠ 16 ∧ x ≠ 13 ∧ x ≠ 28

theorem root_interpolant_exact (x : Int) :
    rootInterpolant x ↔ ∀ b₁ b₂, safe (second (first x b₁) b₂) := by
  constructor
  · intro h b₁ b₂
    have hi : interpolant (first x b₁) := by
      cases b₁
      · exact ⟨h.2.2.1, h.2.2.2⟩
      · exact (first_update_wp x).mpr ⟨h.1, h.2.1⟩
    exact (interpolant_exact_for_all_choices _).mp hi b₂
  · intro h
    have h₁ := (first_update_wp x).mp
      ((interpolant_exact_for_all_choices (x + 12)).mpr (h true))
    have h₂ := (interpolant_exact_for_all_choices x).mpr (h false)
    exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

/-! The left subtree is explored first. Its sibling reaches the same
continuation at x = 0 and is pruned using the conjunctive interpolant. -/

/-- All four Boolean branch-choice pairs, enumerated in the left-first traversal order of Fig. 3. -/
def allPaths : List (Bool × Bool) :=
  [(true, true), (true, false), (false, true), (false, false)]

/-- Executable test that the concrete incoming store satisfies the interpolant. -/
def interpolantCheck (x : Int) : Bool :=
  decide (x ≠ 13 ∧ x ≠ 28)

theorem interpolant_check_iff (x : Int) :
    interpolantCheck x = true ↔ interpolant x := by
  simp [interpolantCheck, interpolant]

/-- The branch-choice pairs explored in the worked example: retain only the first subtree if
the sibling incoming store satisfies the interpolant, otherwise retain all four. -/
def exploredPaths : List (Bool × Bool) :=
  if interpolantCheck (first 0 false) then
    [(true, true), (true, false)]
  else allPaths

theorem all_paths_complete (b₁ b₂ : Bool) : (b₁, b₂) ∈ allPaths := by
  cases b₁ <;> cases b₂ <;> decide

theorem explored_paths_exact :
    exploredPaths = [(true, true), (true, false)] := by decide

theorem path_counts : allPaths.length = 4 ∧ exploredPaths.length = 2 := by
  decide

theorem explored_outcomes : exploredPaths.map (fun b => run b.1 b.2) = [27, 12] := by
  decide

theorem checked_prune_safe (x : Int) (b₂ : Bool)
    (h : interpolantCheck x = true) : safe (second x b₂) :=
  (interpolant_exact_for_all_choices x).mp ((interpolant_check_iff x).mp h) b₂

theorem right_subtree_safe (b₂ : Bool) : safe (run false b₂) := by
  exact subsumed_safe (context := fun x : Int => x = 0)
    (interpolant := interpolant) (safe := fun x => safe (second x b₂))
    (by intro x h; subst x; simp [interpolant])
    (fun x h => checked_prune_safe x b₂ ((interpolant_check_iff x).mpr h))
    0 rfl

theorem pruning_preserves_failure :
    (∃ b ∈ allPaths, ¬ safe (run b.1 b.2)) ↔
    (∃ b ∈ exploredPaths, ¬ safe (run b.1 b.2)) := by
  constructor
  · rintro ⟨⟨b₁, b₂⟩, _, h⟩
    cases b₁
    · exact False.elim (h (right_subtree_safe b₂))
    · refine ⟨(true, b₂), ?_, h⟩
      rw [explored_paths_exact]
      cases b₂ <;> decide
  · rintro ⟨⟨b₁, b₂⟩, _, h⟩
    exact ⟨(b₁, b₂), all_paths_complete b₁ b₂, h⟩

theorem example_safe (b₁ b₂ : Bool) : safe (run b₁ b₂) :=
  (root_interpolant_exact 0).mp (by simp [rootInterpolant]) b₁ b₂


/-! Example 1, pp. 531–532. Represent a conjunction by the values it
excludes. Pull it back through an addition, then forget the branch guard
by requiring both children. The parameters expose the construction. -/

/-- Conjunctive backward transfer for a conditional addition with a skip sibling. -/
def learn (delta : Int) (bad : List Int) : List Int :=
  bad.map (fun y => y - delta) ++ bad

theorem learn_exact (delta x : Int) (bad : List Int) :
    x ∉ learn delta bad ↔ x + delta ∉ bad ∧ x ∉ bad := by
  have h : x ∈ bad.map (fun y => y - delta) ↔ x + delta ∈ bad := by
    constructor
    · intro e
      obtain ⟨y, hy, he⟩ := List.mem_map.mp e
      rwa [show x + delta = y by omega]
    · intro e
      exact List.mem_map.mpr ⟨_, e, by omega⟩
  simp only [learn, List.mem_append, h, not_or]

/-- Node 4a is learned from the assertion at the two leaves. -/
def learnedSuffix : List Int := learn 15 [28]

theorem learned_suffix_exact (x : Int) : x ∉ learnedSuffix ↔ interpolant x := by
  rw [learnedSuffix, learn_exact]
  simp [interpolant]
  omega

/-- The left branch pulls the summary across +12. The right uses it unchanged. -/
theorem learned_root_exact (x : Int) :
    x ∉ learn 12 learnedSuffix ↔ rootInterpolant x := by
  rw [learn_exact, learned_suffix_exact, learned_suffix_exact, first_update_wp]
  simp only [interpolant, rootInterpolant, and_assoc]

/-- The approximation loses information if the second choice is already fixed. -/
theorem fixed_choice_gap : suffixWP 13 false ∧ ¬ interpolant 13 := by
  simp [suffixWP, interpolant]

/-- Explore the left subtree, then use its generated summary at the skip sibling.
Varying the incoming store exercises both outcomes of this test. -/
def traverse (x : Int) : List (Bool × Bool) :=
  if first x false ∈ learnedSuffix then allPaths else [(true, true), (true, false)]

theorem traversal_example :
    traverse 0 = exploredPaths ∧ traverse 13 = allPaths ∧ traverse 28 = allPaths := by
  decide

/-- Returning to all four paths exactly detects an unsafe right subtree. -/
theorem fallback_exact (x : Int) :
    traverse x = allPaths ↔ ¬ (∀ b, safe (second (first x false) b)) := by
  rw [← interpolant_exact_for_all_choices, ← learned_suffix_exact]
  unfold traverse
  split
  · rename_i h
    exact ⟨fun _ hn => hn h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun e => (by cases e), fun hn => (hn h).elim⟩

/-- Failure reachability for every incoming integer, including failing examples. -/
theorem traverse_preserves_failure (x : Int) :
    (∃ b ∈ allPaths, ¬ safe (second (first x b.1) b.2)) ↔
    (∃ b ∈ traverse x, ¬ safe (second (first x b.1) b.2)) := by
  unfold traverse
  split
  · exact Iff.rfl
  · rename_i h
    constructor
    · rintro ⟨⟨a, b⟩, _, fail⟩
      cases a
      · exact (fail ((interpolant_exact_for_all_choices _).mp
          ((learned_suffix_exact _).mp h) b)).elim
      · exact ⟨(true, b), by cases b <;> decide, fail⟩
    · rintro ⟨⟨a, b⟩, _, fail⟩
      exact ⟨(a, b), all_paths_complete a b, fail⟩

end Papers.tracerx_fase_2020
