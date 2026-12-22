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

public import Papers.derivative_guided_symbolic_execution.Trace

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Examples 4.3–4.6 and 5.7–5.17

The event constructors distinguish the two maps, including the argument
and result of a get. Nodes and payloads use natural numbers. A valuation
assigns the ghost variables and the particular symbolic values of Example 4.6.
-/

namespace Linked

/-- The alphabet of the linked-list example. -/
inductive Call where
  | put (key val : Nat)
  | store (key val : Nat)
  | next (arg ret : Nat)
  | read (arg ret : Nat)

/-- Symbols occurring on the path of Example 4.6. -/
structure Inputs where
  /-- Ghost predecessor. -/
  a : Nat
  /-- Ghost successor. -/
  b : Nat
  /-- Current node at the first iteration. -/
  n₀ : Nat
  /-- Node removed by the second iteration. -/
  n₁ : Nat
  /-- Successor of the node being removed. -/
  n₂ : Nat
  /-- Target element. -/
  u : Nat
  /-- First observed element. -/
  u₀ : Nat
  /-- Second observed element. -/
  u₁ : Nat

/-- SREs with the same symbolic valuation throughout the linked-list execution. -/
abbrev R := RE Inputs Call

/-- A single event whose arguments depend on symbols. -/
@[expose] def event (f : Inputs → Call) : R := .lit fun σ e => e = f σ

/-- Last-write specification for Nxt.get, also used as the required context. -/
@[expose] def linked (a b : Inputs → Nat) : R :=
  (RE.anyEvent.star.cat (event fun σ => .put (a σ) (b σ))).cat
    (RE.lit fun σ e => ∀ v, e ≠ .put (a σ) v).star

/-- Last-write specification for Val.get. -/
@[expose] def stored (a b : Inputs → Nat) : R :=
  (RE.anyEvent.star.cat (event fun σ => .store (a σ) (b σ))).cat
    (RE.lit fun σ e => ∀ v, e ≠ .store (a σ) v).star

/-- An additional predecessor of b. -/
@[expose] def bad : Lit Inputs Call := fun σ e => ∃ x, x ≠ σ.a ∧ e = .put x σ.b

/-- Replacing a's outgoing edge to b. -/
@[expose] def unlink : Lit Inputs Call := fun σ e => ∃ y, y ≠ σ.b ∧ e = .put σ.a y

/-- The first disjunct in the displayed effect on page 15. -/
@[expose] def first : R :=
  ((RE.lit fun σ e => ¬bad σ e).star.cat (.lit unlink)).cat RE.anyEvent.star

/-- Example 4.3 as displayed, including the negation of unlink in the second disjunct. -/
@[expose] def effect : R := first.alt (RE.lit fun σ e => ¬unlink σ e).star

/-- Required context of remove. -/
@[expose] def pre : R := linked Inputs.a Inputs.b

/-- Example 4.4, property checked by the harness. -/
@[expose] def post : R := pre.cat effect

/-- Model a call to a get method by admission followed by appending its event. -/
@[expose] def after (r required : R) (f : Inputs → Call) : R :=
  (r.meet required).cat (event f)

/-- Path condition Φ_bad. Node zero represents null. -/
@[expose] def condition (σ : Inputs) : Prop :=
  σ.n₀ ≠ 0 ∧ σ.u₀ ≠ σ.u ∧ σ.n₁ ≠ 0 ∧ σ.u₁ = σ.u

/-- R_bad as displayed in Example 4.6. Parentheses follow the indicated precedence. -/
@[expose] def history : R :=
  let r₁ := after pre (stored Inputs.n₀ Inputs.u₀) (fun σ => .read σ.n₀ σ.u₀)
  let r₂ := after r₁ (linked Inputs.n₀ Inputs.n₁) (fun σ => .next σ.n₀ σ.n₁)
  let r₃ := after r₂ (stored Inputs.n₁ Inputs.u₁) (fun σ => .read σ.n₁ σ.u₁)
  let r₄ := after r₃ (linked Inputs.n₁ Inputs.n₂) (fun σ => .next σ.n₁ σ.n₂)
  r₄.cat (event fun σ => .put σ.n₀ σ.n₂)

variable {σ : Inputs} {w : List Call} {r t : R} {f : Inputs → Call}

/-- Eliminate the singleton effect of a method call. -/
theorem last_event (h : (r.cat (event f)).lang σ w) :
    ∃ x, w = x ++ [f σ] ∧ r.lang σ x := by
  obtain ⟨x, b, rfl, a, e, rfl, rfl⟩ := h
  exact ⟨x, rfl, a⟩

/-- A method modeled by `after` produced exactly one event. -/
theorem before_get (h : (after r t f).lang σ w) :
    ∃ x, w = x ++ [f σ] ∧ r.lang σ x := by
  obtain ⟨x, eq, a, _⟩ := last_event h
  exact ⟨x, eq, a⟩

/-- Star of a literal accepts a list exactly when each event matches. -/
theorem all_events {A B : Type} {σ : A} {w : List B} (p : Lit A B) :
    (RE.lit p).star.lang σ w ↔ ∀ e ∈ w, p σ e := by
  induction w with
  | nil => exact iff_of_true Many.nil (by simp)
  | cons e w ih =>
    rw [RE.lang, Many.uncons]
    change SeqLang _ ((RE.lit p).star.lang σ) w ↔ _
    constructor
    · rintro ⟨x, y, eq, ⟨z, h, k⟩, b⟩
      cases h
      cases eq
      exact List.forall_mem_cons.mpr ⟨k, ih.mp b⟩
    · intro h
      obtain ⟨k, b⟩ := List.forall_mem_cons.mp h
      exact ⟨[], w, rfl, ⟨e, rfl, k⟩, ih.mpr b⟩

/-- The printed effect admits any sequence of gets followed by one put.
If the put unlinks, the first disjunct holds. Otherwise the second does. -/
theorem one_put (x y : Nat) (gets : ∀ e ∈ w, (¬ bad σ e) ∧ ¬ unlink σ e) :
    effect.lang σ (w ++ [.put x y]) := by
  by_cases h : unlink σ (.put x y)
  · have b : (RE.lit fun σ e => ¬ bad σ e).star.lang σ w :=
      (all_events _).mpr fun e m => (gets e m).1
    exact .inl ⟨_, [], (List.append_nil _).symm,
      ⟨_, _, rfl, b, .put x y, rfl, h⟩, Many.nil⟩
  · apply Or.inr
    apply (all_events _).mpr
    intro e m
    rcases List.mem_append.mp m with k | k
    · exact (gets _ k).2
    · rw [List.mem_singleton.mp k]
      exact h

/-- The entire naïve history of Example 4.6 is included in the printed
postcondition independently of the path condition. -/
theorem history_in_post : history.Incl post := by
  intro σ w h
  obtain ⟨x₄, rfl, h₄⟩ := last_event h
  obtain ⟨x₃, rfl, h₃⟩ := before_get h₄
  obtain ⟨x₂, rfl, h₂⟩ := before_get h₃
  obtain ⟨x₁, rfl, h₁⟩ := before_get h₂
  obtain ⟨x₀, rfl, h₀⟩ := before_get h₁
  let w := [Call.read σ.n₀ σ.u₀, .next σ.n₀ σ.n₁, .read σ.n₁ σ.u₁, .next σ.n₁ σ.n₂]
  refine ⟨x₀, w ++ [.put σ.n₀ σ.n₂], by simp [w], h₀, one_put _ _ ?_⟩
  simp [w, bad, unlink]

/-- Consequently Example 5.17 cannot witness falsification through the
claimed inclusion in Example 4.6 with precisely those displayed formulas. -/
theorem history_not_falsifying : ¬ RE.Sat condition (history.meet post.neg) := by
  rintro ⟨σ, w, _, h, k⟩
  exact k (history_in_post σ w h)

/-- A concrete assignment with distinct predecessor nodes. -/
@[expose] def witness : Inputs := ⟨1, 2, 3, 1, 2, 4, 5, 4⟩

/-- Example 5.7(2) would have an empty residual after the bad put. -/
theorem bad_not_dead : ¬ Derivative [bad] effect .zero := by
  intro d
  have k : Accept [bad] witness [.put 3 2] :=
    ⟨⟨3, by decide, rfl⟩, rfl⟩
  exact (d witness _ k []).mpr (one_put (w := []) _ _ (by simp))

/-- A trace ending in a link always establishes the required context. -/
theorem last_link (u : List Call) : pre.lang σ (u ++ [.put σ.a σ.b]) := by
  refine ⟨_, [], (List.append_nil _).symm, ⟨u, _, rfl, ?_, _, rfl, rfl⟩, Many.nil⟩
  exact (all_events _).mpr (fun _ _ => trivial)

/-- The continuation displayed in Example 5.9. -/
@[expose] def continuation : R :=
  (RE.lit fun σ e => ¬unlink σ e).star.alt ((RE.lit unlink).cat pre)

/-- The claimed continuation in Example 5.9 misses a get followed by an
unlink and a relink. The initial one-letter prefix uses n = 0. -/
theorem relink :
    ¬ Derivative [fun σ e => e = .put σ.a σ.b] pre continuation := by
  intro d
  have k := d witness [.put 1 2] ⟨rfl, rfl⟩ [.read 3 5, .put 1 0, .put 1 2]
  have h := k.mpr (last_link [.put 1 2, .read 3 5, .put 1 0])
  rcases h with a | ⟨x, y, eq, ⟨e, rfl, h⟩, _⟩
  · exact (all_events _).mp a (.put 1 0) (by simp) ⟨0, by decide, rfl⟩
  · cases eq
    simp [unlink] at h

/-- The displayed postcondition can defer its context/effect boundary
to a later relink. The suffix by itself then violates the displayed effect. -/
theorem split_later :
    ∃ p, Sub p pre ∧ ¬ Derivative p post effect := by
  let p : Path Inputs Call := [fun σ e => e = .put σ.a σ.b]
  refine ⟨p, ?_, ?_⟩
  · intro σ w h
    cases w with
    | nil => cases h
    | cons e w =>
      have h₁ : e = .put σ.a σ.b := h.1
      have h₂ : w = [] := h.2
      rw [h₁, h₂]
      exact last_link []
  · intro d
    have k := d witness [.put 1 2] ⟨rfl, rfl⟩ [.put 3 2, .put 1 0, .put 1 2]
    have u := last_link (σ := witness) [.put 1 2, .put 3 2, .put 1 0]
    have h := k.mpr ⟨_, [], rfl, u, .inr Many.nil⟩
    rcases h with a | b
    · obtain ⟨x, y, eq, ⟨v, z, rfl, hv, ⟨e, rfl, he⟩⟩, _⟩ := a
      cases v with
      | nil =>
        cases eq
        simp [unlink, witness] at he
      | cons f v =>
        have hf : Call.put 3 2 = f := (List.cons.inj eq).1
        subst f
        exact (all_events _).mp hv _ List.mem_cons_self ⟨3, by decide, rfl⟩
    · exact (all_events _).mp b (.put 1 0) (by simp) ⟨0, by decide, rfl⟩

end Linked

end Papers.derivative_guided_symbolic_execution
