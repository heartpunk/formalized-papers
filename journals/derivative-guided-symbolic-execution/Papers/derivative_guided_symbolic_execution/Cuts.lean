module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Witness
import Papers.derivative_guided_symbolic_execution.Next

public section

namespace Papers.derivative_guided_symbolic_execution

namespace Linked

/-- An unlink at the current position, with an arbitrary suffix. -/
@[expose] def now : R := (RE.lit unlink).cat RE.anyEvent.star

/-- The second disjunct in Example 4.3 follows from the printed §3 W translation.
Here the right operand is a current-position test, not a singleton word. -/
theorem printed_W :
    effect.Equiv (RE.translate (.weakUntil (fun σ e => ¬ bad σ e) now)) := by
  intro σ w
  have no : (RE.lit fun σ e => ¬ unlink σ e).star.lang σ w ↔
      ¬ (RE.anyEvent.star.cat now).lang σ w := by
    rw [all_events]
    constructor
    · rintro never ⟨a, _, rfl, _, _, b, rfl, ⟨x, rfl, hx⟩, _⟩
      exact never x (by simp) hx
    · intro never x mem hx
      obtain ⟨a, b, rfl⟩ := List.append_of_mem mem
      have any (u : List Call) : RE.anyEvent.star.lang σ u :=
        (all_events _).mpr (fun _ _ => trivial)
      exact never ⟨a, _, rfl, any _, [x], b, rfl, ⟨x, rfl, hx⟩, any _⟩
  change first.lang σ w ∨ _ ↔ _ ∨ _
  rw [no, or_comm]
  apply or_congr_right
  constructor
  · rintro ⟨_, c, rfl, ⟨a, b, rfl, ha, hb⟩, hc⟩
    exact ⟨a, b ++ c, List.append_assoc .., ha, b, c, rfl, hb, hc⟩
  · rintro ⟨a, _, rfl, ha, b, c, rfl, hb, hc⟩
    exact ⟨a ++ b, c, (List.append_assoc ..).symm, ⟨a, b, rfl, ha, hb⟩, hc⟩

/-- Figure 2b. Remain safe until unlink, or remain safe for the whole trace. -/
@[expose] def diagram : R := first.alt (RE.lit fun σ e => ¬ bad σ e).star

/-- Reading one event in Figure 2b gives either the accepting sink or a safe loop. -/
theorem diagram_cons (σ : Inputs) (e : Call) (w : List Call) :
    diagram.lang σ (e :: w) ↔ unlink σ e ∨ (¬ bad σ e ∧ diagram.lang σ w) := by
  have safe (u : List Call) :
      (RE.lit fun σ e => ¬ bad σ e).star.lang σ (e :: u) ↔
      ¬ bad σ e ∧ (RE.lit fun σ e => ¬ bad σ e).star.lang σ u := by
    rw [all_events, all_events, List.forall_mem_cons]
  constructor
  · rintro (⟨_, c, eq, ⟨a, _, rfl, ha, x, rfl, hx⟩, hc⟩ | h)
    · cases a with
      | nil => cases eq; exact .inl hx
      | cons y a =>
        cases eq
        exact .inr ⟨((safe _).mp ha).1,
          .inl ⟨_, c, rfl, ⟨a, [x], rfl, ((safe _).mp ha).2, x, rfl, hx⟩, hc⟩⟩
    · exact .inr ⟨((safe _).mp h).1, .inr ((safe _).mp h).2⟩
  · rintro (hu | ⟨hb, h⟩)
    · exact .inl ⟨[e], w, rfl, ⟨[], [e], rfl, Many.nil, e, rfl, hu⟩,
        (all_events _).mpr (fun _ _ => trivial)⟩
    rcases h with ⟨_, c, rfl, ⟨a, b, rfl, ha, hf⟩, hc⟩ | h
    · exact .inl ⟨_, c, rfl, ⟨e :: a, b, rfl, (safe _).mpr ⟨hb, ha⟩, hf⟩, hc⟩
    · exact .inr ((safe _).mpr ⟨hb, h⟩)

/-- All three derivatives of Example 5.7 for Figure 2b, in order. -/
theorem diagram_derivatives :
    Derivative [unlink] diagram RE.anyEvent.star ∧ Derivative [bad] diagram .zero ∧
    Derivative [fun σ e => ¬ bad σ e ∧ ¬ unlink σ e] diagram diagram := by
  refine ⟨On.singleton ?_, On.singleton ?_, On.singleton ?_⟩
  · intro σ e h w
    exact iff_of_true ((all_events _).mpr (fun _ _ => trivial)) ((diagram_cons ..).mpr (.inl h))
  · intro σ e h w
    have disjoint : ¬ unlink σ e := by
      obtain ⟨k, hk, rfl⟩ := h
      rintro ⟨v, _, eq⟩
      exact hk (Call.put.inj eq).1
    exact iff_of_false id (by rw [diagram_cons]; simp [disjoint, h])
  · rintro σ e ⟨hb, hu⟩ w
    rw [diagram_cons]
    simp [hb, hu]

/-- The calls made after entering remove on the Example 4.6 branch. -/
@[expose] def calls (σ : Inputs) : List Call :=
  [.read σ.n₀ σ.u₀, .next σ.n₀ σ.n₁, .read σ.n₁ σ.u₁, .next σ.n₁ σ.n₂,
    .put σ.n₀ σ.n₂]

/-- At a fixed cut only the last event can violate the diagram. -/
theorem at_call (σ : Inputs) :
    diagram.lang σ (calls σ) ↔ ¬ bad σ (.put σ.n₀ σ.n₂) := by
  have done : diagram.lang σ [] := .inr Many.nil
  simp [calls, diagram_cons, bad, unlink, done]
  grind

/-- Under an existential cut even the diagram accepts this entire branch.
A conflicting write to a different key can be absorbed into the prehistory. -/
theorem movable : history.Incl (pre.cat diagram) := by
  intro σ w h
  obtain ⟨_, rfl, h4⟩ := last_event h
  obtain ⟨_, rfl, h3⟩ := before_get h4
  obtain ⟨_, rfl, h2⟩ := before_get h3
  obtain ⟨_, rfl, h1⟩ := before_get h2
  obtain ⟨p, rfl, hp⟩ := before_get h1
  by_cases live : diagram.lang σ (calls σ)
  · exact ⟨p, calls σ, by simp [calls], hp, live⟩
  have other : σ.n₀ ≠ σ.a := by
    intro eq
    apply live
    apply (at_call σ).mpr
    rintro ⟨k, ne, he⟩
    exact ne ((Call.put.inj he).1.symm.trans eq)
  obtain ⟨a, b, rfl, ha, hb⟩ := hp
  refine ⟨a ++ (b ++ calls σ), [], by simp [calls],
    ⟨a, _, rfl, ha, (all_events _).mpr ?_⟩, .inr Many.nil⟩
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact (all_events _).mp hb e old
  simp [calls] at new
  rcases new with rfl | rfl | rfl | rfl | rfl <;> simp [other]

/-- The four outcomes on one reachable trace. The call boundary is after four writes. -/
theorem cuts :
    path = path.take 4 ++ calls witness ∧ pre.lang witness (path.take 4) ∧
    post.lang witness path ∧ (pre.cat diagram).lang witness path ∧
    effect.lang witness (calls witness) ∧ ¬ diagram.lang witness (calls witness) := by
  have h := reachable_history.2.1
  refine ⟨rfl, ?_, history_in_post _ _ h, movable _ _ h, ?_, ?_⟩
  · exact visible [] [.store 3 5, .put 3 1, .store 1 4] _ _ (by simp [witness])
  · exact one_put (w := [.read 3 5, .next 3 1, .read 1 4, .next 1 2])
      3 2 (by simp [bad, unlink])
  · exact fun ok => (at_call _).mp ok ⟨3, by decide, rfl⟩

/-- The last read as typeset in Example 5.17, keeping the unbound u₂
arbitrary. The event reads n₂ rather than n₁. -/
@[expose] def display (s : Inputs) (u₂ : Nat) : List Call :=
  [.read s.n₀ s.u₀, .next s.n₀ s.n₁, .read s.n₁ s.u₁, .next s.n₂ u₂, .put s.n₀ s.n₂]

/-- No choice for u₂ makes the displayed word an Example 4.6 execution
at the witness. The penultimate argument already differs. -/
theorem display_mismatch (u₂ : Nat) :
    ¬ history.lang witness (path.take 4 ++ display witness u₂) := by
  intro h
  obtain ⟨a, ha, h₄⟩ := last_event h
  obtain ⟨b, hb, _⟩ := before_get h₄
  rw [hb] at ha
  have eq := congrArg List.reverse ha
  simp [display, path, witness] at eq

end Linked

end Papers.derivative_guided_symbolic_execution
