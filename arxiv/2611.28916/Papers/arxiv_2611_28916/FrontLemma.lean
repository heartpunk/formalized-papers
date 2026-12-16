module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontBase

public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Measured lemma application (§4.3 and Appendix B.2) -/

/-- Logical implication in the indicated direction. -/
inductive Direction where
  | forward | backward | both
  deriving DecidableEq

/-- A predicate on logical environments. -/
@[expose] def Domain (W : Type) := W → Prop

/-- The variable list is interpreted by the domain condition, the two assertions by paths. -/
structure Statement (W S : Type) where
  /-- The quantified logical parameters have values. -/
  bound : Domain W
  /-- Left side. -/
  lhs : Path W S
  /-- Right side. -/
  rhs : Path W S
  /-- Which implication is asserted. -/
  dir : Direction

/-- During verification a forward lemma may temporarily carry the common measure. -/
structure Entry (W S : Type) where
  /-- The statement looked up by the name of a lemma. -/
  claim : Statement W S
  /-- Only the entry under induction is marked. -/
  measured : Bool

/-- Set of available context entries. An application records the selected entry. -/
@[expose] def Lemmas (W S : Type) := Entry W S → Prop

variable {W S : Type}

/-- Usual validity of an individual statement at a given interpretation. -/
@[expose] def Statement.atEnv (l : Statement W S) (θ : W) : Prop :=
  l.bound θ →
    (l.dir ≠ .backward → ∀ s, l.lhs θ s → l.rhs θ s) ∧
    (l.dir ≠ .forward → ∀ s, l.rhs θ s → l.lhs θ s)

/-- Unindexed lemma validity. -/
@[expose] def Statement.valid (l : Statement W S) : Prop := ∀ θ, l.atEnv θ

/-- Unmeasured valid context. -/
@[expose] def ValidLemmas (Λ : Lemmas W S) : Prop :=
  ∀ e, Λ e → e.measured = false ∧ e.claim.valid

/-- §4.3. All marked forward lemmas use the same measure expression. -/
@[expose] def Below (Λ : Lemmas W S) (M : Measure W) (n : Nat) : Prop :=
  ∀ e, Λ e → ∀ θ, (e.measured = true → numify (M θ) < n) → e.claim.atEnv θ

/-- All indices together recover unindexed validity. -/
theorem below_iff (Λ : Lemmas W S) (M : Measure W) :
    (∀ n, Below Λ M n) ↔ ∀ e, Λ e → e.claim.valid := by
  constructor
  · intro h e he θ
    exact h (numify (M θ) + 1) e he θ (fun _ => Nat.lt_succ_self _)
  · exact fun h _ e he θ _ => h e he θ

/-- Apply a logical substitution, with the supplied arguments already evaluated. -/
@[expose] def inst (p : Path W S) (args : W → W) : Path W S := fun θ => p (args θ)

/-- B.2. Availability, argument definedness and the decrease check on the residual state. -/
@[expose] def Applicable (d : Resources S) (Λ : Lemmas W S) (M : Measure W)
    (p : Path W S) (e : Entry W S) (args : W → W) : Prop :=
  Λ e ∧ e.claim.dir ≠ .backward ∧ (∀ θ s, p θ s → e.claim.bound (args θ)) ∧
  Available d p (inst e.claim.lhs args) ∧ (e.measured = true →
    ∀ θ f, consume d p (inst e.claim.lhs args) θ f → Decrease (M (args θ)) (M θ))

/-- Symbolic state produced on a successful application. -/
@[expose] def applied (d : Resources S) (p : Path W S) (l : Statement W S)
    (args : W → W) : Path W S :=
  produce d (consume d p (inst l.lhs args)) (inst l.rhs args)

/-- A measured forward application preserves every input model. -/
theorem apply_ox {d : Resources S} {Λ : Lemmas W S} {M : Measure W} {θ : W} {s : S}
    {p : Path W S} {e : Entry W S} {args : W → W} (valid : Below Λ M (numify (M θ)))
    (ok : Applicable d Λ M p e args) (h : p θ s) : applied d p e.claim args θ s := by
  obtain ⟨inCtx, dir, bound, available, dec⟩ := ok
  obtain ⟨x, f, split, left⟩ := available θ s h
  have rest : consume d p (inst e.claim.lhs args) θ f := ⟨s, x, h, split, left⟩
  have l := valid e inCtx (args θ) (fun marked => (dec marked θ f rest).lt)
  exact ⟨x, f, split, (l (bound θ s h)).1 dir x left, rest⟩

/-- The UX interface to consumption retains only frames admitting reconstruction
with *any* heap satisfying the instantiated precondition (cf. the CSE baseline).
This handles predicates with more than one model. -/
@[expose] def uxFrame (d : Resources S) (p a : Path W S) : Path W S :=
  fun θ f => ∀ x s, d.join x f s → a θ x → p θ s

/-- B.2 in the UX mode. A valid reverse lemma and UX consumption suffice. -/
theorem apply_ux {d : Resources S} {θ : W} {s : S} {p : Path W S}
    {l : Statement W S} {args : W → W} (valid : l.valid) (dir : l.dir ≠ .forward)
    (bound : l.bound (args θ))
    (h : produce d (uxFrame d p (inst l.lhs args)) (inst l.rhs args) θ s) : p θ s := by
  obtain ⟨x, f, j, right, frame⟩ := h
  exact frame x s j ((valid _ bound).2 dir x right)

/-- UX replays a successful application using the reverse implication. The
consumed match has to determine its heap uniquely for exact replay. -/
theorem apply_ux_exact {d : Resources S} {θ : W} {s : S} {p : Path W S}
    {l : Statement W S} {args : W → W} (valid : l.valid) (dir : l.dir ≠ .forward)
    (bound : ∀ ρ x, p ρ x → l.bound (args ρ))
    (exactLeft : ∀ ρ x y, l.lhs ρ x → l.lhs ρ y → x = y)
    (unique : ∀ {x f a b}, d.join x f a → d.join x f b → a = b)
    (h : applied d p l args θ s) : p θ s := by
  obtain ⟨x, f, j, right, y, z, initialModel, jy, left⟩ := h
  have lhs := (valid _ (bound θ y initialModel)).2 dir x right
  have eq := exactLeft _ x z lhs left
  subst z
  rwa [unique j jy]

/-- Swapping the two sides reduces a backward lemma to a forward verification. -/
@[expose] def Statement.reverse (l : Statement W S) : Statement W S :=
  ⟨l.bound, l.rhs, l.lhs, .forward⟩

/-- Forward projection for a bidirectional lemma. -/
@[expose] def Statement.direct (l : Statement W S) : Statement W S :=
  { l with dir := .forward }

/-- Both directions together prove equivalence. -/
theorem equivalent {l : Statement W S} (f : l.direct.valid) (g : l.reverse.valid) :
    Statement.valid { l with dir := .both } := by
  intro θ bound
  exact ⟨fun _ => (f θ bound).1 (by simp [Statement.direct]),
    fun _ => (g θ bound).1 (by simp [Statement.reverse])⟩

end Papers.arxiv_2611_28916.Front
