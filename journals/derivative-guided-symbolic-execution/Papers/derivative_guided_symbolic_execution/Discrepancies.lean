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

public import Papers.derivative_guided_symbolic_execution.Program

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Literal readings of the printed statements

The witnesses in this file use the same transitions as the positive theorems.
-/

namespace Program

/-- Lemma 5.18, universally quantified over successor approximations and
postcondition prefixes. Derivative values are made explicit. -/
@[expose] def UniformLift (a : Action World Event) (r post : RE World Event) : Prop :=
  ∀ p q v s, Sub p (a.update r) → Derivative q post s → Conj p q v →
    ∃ p' q' v' s', Sub p' r ∧ Derivative q' post s' ∧ Conj p' q' v' ∧
      Guided .free a (v', s') (v, s)

/-- One arbitrary event, with both event classes inhabited. -/
@[expose] def one : Path World Event := [fun _ _ => True]

/-- A concrete valuation witnessing a satisfiable symbolic trace. -/
@[expose] def σ₀ : World := fun _ => .unit

/-- Canonical event for an API number. -/
@[expose] def call (n : Nat) : Event := ⟨n, .unit, .unit⟩

/-- Trace conjunction is idempotent. -/
theorem self_conj (p : Path World Event) : Conj p p p :=
  fun _ _ => ⟨fun h => ⟨h, h⟩, And.left⟩

/-- ε is rejected after any event. -/
theorem one_eps : Derivative one .eps .zero :=
  On.singleton (fun _ _ _ _ => iff_of_false id (by simp [RE.lang]))

/-- Lemma 5.18 fails already on one Append. The predecessor allows ε or
a call to function 0. The effect allows ε or a call to any other function.
Each one-letter word has a cut, but neither single cut covers them all. -/
theorem no_uniform_lift :
    ∃ x y a r post, Step x a y ∧ ¬ UniformLift a r post := by
  let r : RE World Event := RE.eps.alt (.lit fun _ e => e.fn = 0)
  let s : RE Env Event := RE.eps.alt (.lit fun _ e => e.fn ≠ 0)
  let t := s.reindex Env.closed
  refine ⟨start (.append s), start .unit, .append t, r, .eps, .append, ?_⟩
  intro lift
  have accepted : Sub one (r.cat t) := by
    intro σ w h
    cases w with
    | nil => cases h
    | cons e w =>
      have eq : w = [] := h.2
      subst w
      by_cases z : e.fn = 0
      · exact ⟨[e], [], rfl, .inr ⟨e, rfl, z⟩, .inl rfl⟩
      · exact ⟨[], [e], rfl, .inl rfl, .inr ⟨e, rfl, z⟩⟩
  obtain ⟨p, q, v, d, hp, _, hv, k⟩ :=
    lift one one one .zero accepted one_eps (self_conj one)
  have left : Sub v r := fun σ w h => hp _ _ ((hv σ w).mp h).1
  have split : ∃ u, one = v ++ u ∧ Sub u t := by
    generalize eq : (one, (RE.zero : RE World Event)) = out at k
    cases k with
    | append a _ j =>
      exact ⟨_, congrArg Prod.fst eq, fun σ w h => a.sub _ _ ((j σ w).mp h).1⟩
  obtain ⟨u, eq, right⟩ := split
  cases v with
  | nil =>
    have h : Accept u σ₀ [call 0] := by rw [← List.nil_append u, ← eq]; exact ⟨trivial, rfl⟩
    have bad := right _ _ h
    simp [t, s, RE.reindex, RE.lang, call] at bad
  | cons l v =>
    simp only [one, List.cons_append, List.cons.injEq, eq_comm (a := ([] : Path World Event)),
      List.append_eq_nil_iff] at eq
    rw [← eq.1, eq.2.1] at left
    have bad := left σ₀ [call 1] ⟨trivial, rfl⟩
    simp [r, RE.lang, call] at bad

/-- Starting at a value admits no nontrivial naïve reduction. -/
theorem from_terminal {x y : Program} {φ ψ : World → Prop} {r t : RE World Event}
    (run : Naive Step x φ r y ψ t) (v : terminal x) : y = x ∧ t = r := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | snoc _ a _ ih =>
    rw [ih.1] at a
    obtain ⟨_, eq⟩ := v
    cases a <;> cases eq

/-- Theorem 5.20 says e, while the proof concatenates runs from e₀.
Appending one event violates ε. The residual unit expression alone satisfies ε.
The completion is a genuine reachable terminal state, via zero more steps. -/
theorem residual_program :
    ∃ e₀ e v φ ψ c d post,
      Search Step .free (start e₀) topPC ([], post) (start e) φ c ∧
      Search Step .free (start e) φ c v ψ d ∧ terminal v ∧ Reachable ψ d.1 ∧
      (¬ ∃ σ w, φ σ ∧ SeqLang (Accept c.1 σ) (c.2.lang σ) w) ∧
      ¬ Falsified Step terminal (start e) post := by
  let c : Context World Event := (one, .zero)
  have run : Search Step .free (start (.append .anyEvent)) topPC ([], .eps)
      (start .unit) topPC c := by
    have h : Sub one (RE.anyEvent.reindex Env.closed) := by
      intro σ w k
      cases w with
      | nil => cases k
      | cons e w => exact ⟨e, congrArg (List.cons e) k.2, trivial⟩
    exact Run.snoc .refl (Step.append (r := .anyEvent))
      (Guided.append (p := []) h one_eps (self_conj one))
  have term : terminal (start .unit) := ⟨_, rfl⟩
  refine ⟨_, _, _, _, _, _, _, _, run, .refl, term,
    ⟨σ₀, [call 0], trivial, trivial, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, h⟩
    exact h
  · rintro ⟨y, φ, t, _, h, σ, w, _, a, b⟩
    rw [(from_terminal h term).2] at a
    exact b a

end Program

/-- Page 22, the displayed simplification for union with ∅ does not preserve ε. -/
theorem empty_union :
    ¬ (RE.alt .zero (.eps : RE Unit Unit)).Equiv .zero :=
  fun h => (h () []).mp (.inr rfl)

/-- A terminal value can violate a nonnullable, live postcondition before
the shortest distance to a dead state has been traversed. -/
theorem distance_is_not_a_falsification_bound :
    ∃ r : RE World Event, DistToDead r 1 ∧
      Falsified Program.Step Program.terminal (Program.start .unit) r := by
  let r : RE World Event := .lit fun _ e => e.fn = 0
  have d : On (fun _ e => e.fn ≠ 0) r .zero := by
    intro σ e h u
    simp [r, RE.lang, and_assoc, h]
  refine ⟨r, ⟨⟨_, d.singleton, rfl⟩, ?_⟩, _, _, _, ⟨_, rfl⟩, .refl,
    Program.σ₀, [], trivial, rfl, ?_⟩
  · intro q h
    cases q with
    | nil =>
      exact False.elim ((h Program.σ₀ [] rfl [Program.call 0]).mpr ⟨_, rfl, rfl⟩)
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  · simp [r, RE.lang]

end Papers.derivative_guided_symbolic_execution
