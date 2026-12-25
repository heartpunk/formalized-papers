module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic SOS
and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Bisimulation

public section

namespace Papers.arxiv_2606_21698

variable {L : Language}

/-- Enumerate all outcomes, including those with unsatisfiable path conditions.
The list represents a set by membership, so repetition has no semantic effect. -/
theorem finite_successors (D : Specification L) (p : Program L) (σ : Store L)
    (φ : Condition L) :
    ∃ ys : List (Symbolic L), ∀ y, y ∈ ys ↔ symbolic D p σ φ y := by
  induction p with
  | stop => exact ⟨[], fun y => by simp [symbolic]⟩
  | node f args ih =>
    obtain ⟨ts, ht⟩ := finite_product (fun i y => symbolic D (args i) σ φ y) ih
    let fire := applySymbolic D f args σ φ
    refine ⟨ts.flatMap (fun t => [fire t true, fire t false]), fun y => ?_⟩
    rw [List.mem_flatMap, symbolic]
    constructor
    · rintro ⟨t, h, hy⟩
      rcases List.mem_cons.mp hy with h' | h'
      · exact ⟨t, true, (ht t).mp h, h'⟩
      · exact ⟨t, false, (ht t).mp h, List.mem_singleton.mp h'⟩
    · rintro ⟨t, b, h, rfl⟩
      refine ⟨t, (ht t).mpr h, ?_⟩
      cases b <;> simp [fire]

/-- A state satisfying two successor conditions determines the same trigger and, by
induction, the same tuple of premise outcomes. Hence the entire results coincide. -/
theorem feasible_unique (D : Specification L) (p : Program L) (σ : Store L)
    (φ : Condition L) (v : State L) (y z : Symbolic L)
    (hy : symbolic D p σ φ y) (hz : symbolic D p σ φ z)
    (vy : Feasible v y) (vz : Feasible v z) : y = z := by
  induction p generalizing y z with
  | stop => exact False.elim hy
  | node f args ih =>
    rw [symbolic] at hy hz
    obtain ⟨u, a, hu, rfl⟩ := hy
    obtain ⟨w, b, hw, rfl⟩ := hz
    obtain ⟨_, ha, validU⟩ := (feasible_rule D f args σ φ u a v).mp vy
    obtain ⟨_, hb, validW⟩ := (feasible_rule D f args σ φ w b v).mp vz
    have same := funext fun i => ih i _ _ (hu i) (hw i) (validU i) (validW i)
    rw [same, ha.symm.trans hb]

/-- The set A in Proposition 1, represented by its membership predicate. -/
@[expose] def Outgoing (D : Specification L) (x : Symbolic L) (φ : Condition L) : Prop :=
  ∃ y, SStep D x y ∧ y.pc = φ

/-- Proposition 1 with the exact domain of coverage. Finiteness and pairwise disjointness
are unconditional. The disjunction holds iff the input is feasible and the source is enabled. -/
theorem coverage (D : Specification L) (p : Program L) (σ : Store L) (φ : Condition L) :
    let A := Outgoing D ⟨p, σ, φ⟩
    (∃ ps : List (Condition L), ∀ b, b ∈ ps ↔ A b) ∧
    (∀ a b, A a → A b → a ≠ b → ∀ v, truth v (conj a b) = false) ∧
    (∀ v, (∃ b, A b ∧ truth v b = true) ↔ Enabled p ∧ truth v φ = true) := by
  intro A
  have mem (b : Condition L) : A b ↔ ∃ y, symbolic D p σ φ y ∧ y.pc = b := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ys, h⟩ := finite_successors D p σ φ
    exact ⟨ys.map Symbolic.pc, fun b => by simp only [List.mem_map, h, mem]⟩
  · intro a b ha hb ne v
    obtain ⟨y, hy, rfl⟩ := (mem a).mp ha
    obtain ⟨z, hz, rfl⟩ := (mem b).mp hb
    change (truth v y.pc && truth v z.pc) = false
    cases h : truth v y.pc with
    | false => rfl
    | true =>
      cases k : truth v z.pc with
      | false => rfl
      | true => exact (ne (congrArg Symbolic.pc (feasible_unique D p σ φ v y z hy hz h k))).elim
  · intro v
    constructor
    · rintro ⟨b, hb, valid⟩
      obtain ⟨y, hy, rfl⟩ := (mem b).mp hb
      exact ⟨symbolic_enabled hy, (symbolic_correct D p σ φ v y hy valid).1⟩
    · rintro ⟨hp, h⟩
      obtain ⟨y, step, valid, _⟩ := symbolic_complete D p σ φ v hp h
      exact ⟨y.pc, (mem y.pc).mpr ⟨y, step, rfl⟩, valid⟩

/-- The disjunction in Proposition 1 for a source free of termination symbols. -/
theorem coverage_enabled (D : Specification L) (p : Program L) (σ : Store L)
    (φ : Condition L) (hp : Enabled p) (v : State L) :
    (∃ b, Outgoing D ⟨p, σ, φ⟩ b ∧ truth v b = true) ↔ truth v φ = true :=
  ((coverage D p σ φ).2.2 v).trans (and_iff_right hp)

/-- A terminal marker has no transition. Its empty successor set cannot cover truth. -/
theorem terminal_boundary (D : Specification L) (v : State L) :
    let x := initial (.stop : Program L)
    Feasible v x ∧ ¬ ∃ b, Outgoing D x b ∧ truth v b = true := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, ⟨_, h, _⟩, _⟩
  exact symbolic_enabled h

/-- Even a nonterminal constructor with a ✓ child has an empty premise product.
Neither relation can take a step, despite the true initial condition. -/
theorem nested_boundary (D : Specification L) (v : State L) (f : L.F)
    (args : Fin (L.arity f) → Program L) (i : Fin (L.arity f)) (hi : args i = .stop) :
    let p := Program.node f args
    Feasible v (initial p) ∧ (∀ y, ¬ SStep D (initial p) y) ∧
      ∀ c, ¬ CStep D (start p v) c := by
  have blocked : ¬ Enabled (.node f args) := by
    intro h
    have bad := h i
    rw [hi] at bad
    exact bad
  exact ⟨rfl, fun _ h => blocked (symbolic_enabled h), fun _ h => h.elim fun hp _ => blocked hp⟩

end Papers.arxiv_2606_21698
