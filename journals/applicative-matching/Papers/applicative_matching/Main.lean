module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted study of Ádám Kurucz, Péter Bereczky and Dániel
Horpácsi, Unification and anti-unification in applicative matching logic
(2026), doi:10.1016/j.jlamp.2026.101128. Article CC BY 4.0.
See README.md for artifact revisions and scope.
-/

public import Std

@[expose] public section

namespace Papers.applicative_matching

/-- Applicative fragment. Symbols may denote arbitrary sets and application is relational. -/
inductive Pat where
  /-- Element variable. -/
  | var (x : Nat)
  /-- Symbol. -/
  | sym (c : Nat)
  /-- Binary application. -/
  | app (f a : Pat)
  /-- Empty pattern. -/
  | bot
  /-- Pointwise implication. -/
  | imp (a b : Pat)
  deriving DecidableEq, Repr

/-- The set of elements matching a pattern at a fixed valuation. -/
abbrev Matches (D : Type) := D → Prop

/-- A model at a fixed valuation of the free element variables. -/
abbrev Model (D : Type) := (Nat → D) × (Nat → Matches D) × (D → D → Matches D)

variable {D : Type} (m : Model D)

/-- Variable valuation. -/
def Model.root : Nat → D := m.1

/-- Interpretation of symbols. -/
def Model.symbol : Nat → Matches D := m.2.1

/-- Interpretation of binary application. -/
def Model.apply : D → D → Matches D := m.2.2

/-- Membership in a pattern's interpretation. -/
def den : Pat → Matches D
  | .var x => fun z => z = m.root x
  | .sym c => m.symbol c
  | .app f a => fun z => ∃ u v, den f u ∧ den a v ∧ m.apply u v z
  | .bot => fun _ => False
  | .imp a b => fun z => den a z → den b z

/-- Substitution for an element variable. -/
def replace (x : Nat) (t : Pat) : Pat → Pat
  | .var y => if x = y then t else .var y
  | .sym c => .sym c
  | .app f a => .app (replace x t f) (replace x t a)
  | .bot => .bot
  | .imp a b => .imp (replace x t a) (replace x t b)

/-- Ordered substitutions, with no distinctness, idempotence or solved-form assumption. -/
abbrev Sub := List (Nat × Pat)

/-- Apply replacements from left to right, including to previously inserted terms. -/
def inst (σ : Sub) (p : Pat) : Pat :=
  σ.foldl (fun q e => replace e.1 e.2 q) p

/-- Simultaneous equality constraints corresponding to the ordered substitutions. -/
def holds (σ : Sub) : Prop :=
  ∀ e ∈ σ, den m (.var e.1) = den m e.2

/-- Composition from Unification.v at v1.0.16, line 662. -/
def compose (σ θ : Sub) : Sub :=
  σ.map fun e => (e.1, inst θ e.2)

/-- The length obstruction applies to every syntax, including the full pattern language. -/
theorem noMapFactors {α β : Type} (a : α) (f : β → α → α) (σ : List α) :
    ¬ ∀ η : List α, ∃ θ, σ.map (f θ) = η := by
  intro h
  obtain ⟨θ, hθ⟩ := h []
  obtain ⟨δ, hδ⟩ := h [a]
  have e := congrArg List.length hθ
  have b := congrArg List.length hδ
  simp only [List.length_map, List.length_cons, List.length_nil] at e b
  omega

/-- Line 666 quantifies over all lists. Even the factorization component alone is impossible. -/
theorem noUniversalFactor (σ : Sub) : ¬ ∀ η : Sub, ∃ θ, compose σ θ = η :=
  noMapFactors (0, Pat.var 0) (fun (θ : Sub) e => (e.1, inst θ e.2)) σ

/-- Semantic Lemma₁. Equality of the entire interpretations licenses replacement. -/
theorem replaceDen (x : Nat) (t p : Pat) (h : den m (.var x) = den m t) :
    den m (replace x t p) = den m p := by
  induction p with
  | var y =>
    simp only [replace]
    split
    · subst y
      exact h.symm
    · rfl
  | sym | bot => rfl
  | app f a ihf iha | imp f a ihf iha => simp only [replace, den, ihf, iha]

/-- Semantic Lemma₂, without assuming acyclicity. -/
theorem instDen (σ : Sub) (p : Pat) (h : holds m σ) : den m (inst σ p) = den m p := by
  induction σ generalizing p with
  | nil => rfl
  | cons e σ ih =>
    exact (ih (replace e.1 e.2 p) (fun a ha => h a (List.mem_cons_of_mem _ ha))).trans
      (replaceDen m _ _ _ (h e List.mem_cons_self))

/-- Semantic Lemma₅. -/
theorem recover (σ : Sub) (p q : Pat) (u : den m (inst σ p) = den m (inst σ q))
    (h : holds m σ) : den m p = den m q := by
  rw [instDen m σ p h, instDen m σ q h] at u
  exact u

/-- A problem is a conjunction of equalities. Multiplicity and order have no semantic effect. -/
abbrev Problem := List (Pat × Pat)

/-- Satisfaction at the fixed valuation. -/
def sat (l : Problem) : Prop := ∀ e ∈ l, den m e.1 = den m e.2

theorem satCons (p q : Pat) (l : Problem) :
    sat m ((p, q) :: l) ↔ den m p = den m q ∧ sat m l := by
  simp [sat]

/-- Concrete elimination operation on the residual equations. -/
def rewriteAll (x : Nat) (t : Pat) (l : Problem) : Problem :=
  l.map fun e => (replace x t e.1, replace x t e.2)

theorem satRewrite (x : Nat) (t : Pat) (l : Problem) (h : den m (.var x) = den m t) :
    sat m (rewriteAll x t l) ↔ sat m l := by
  simp only [sat, rewriteAll, List.forall_mem_map, replaceDen m x t _ h]

/-- Exactly the semantic decomposition assumption needed for the selected equations. -/
def Separates (f t g u : Pat) : Prop :=
  den m (.app f t) = den m (.app g u) → den m f = den m g ∧ den m t = den m u

/-- Nonfailure moves of lines 540–570, retaining the decomposed pair's side condition.
The semantic elimination law even holds for cyclic equations. -/
inductive Move : Problem → Problem → Prop where
  /-- Delete a reflexive equality. -/
  | drop (p l) : Move ((p, p) :: l) l
  /-- Decompose an application equation. -/
  | dec (f t g u l) (h : Separates m f t g u) :
      Move ((.app f t, .app g u) :: l) ((f, g) :: (t, u) :: l)
  /-- Orient a variable to the left. -/
  | orient (x p l) : Move ((p, .var x) :: l) ((.var x, p) :: l)
  /-- Keep the binding and substitute in all other equations. -/
  | elim (x t l) : Move ((.var x, t) :: l) ((.var x, t) :: rewriteAll x t l)
  /-- Select another equation. -/
  | perm {l r} (h : List.Perm l r) : Move l r

theorem stepEquiv {l r : Problem} (h : Move m l r) : sat m l ↔ sat m r := by
  cases h with
  | drop => simp [satCons]
  | dec f t g u l sep =>
    simp only [satCons]
    constructor
    · exact fun ⟨e, a⟩ => ⟨(sep e).1, (sep e).2, a⟩
    · rintro ⟨a, b, c⟩
      exact ⟨by simp only [den, a, b], c⟩
  | orient => simp only [satCons, eq_comm]
  | elim x t l =>
    rw [satCons, satCons]
    exact and_congr_right fun h => (satRewrite m x t l h).symm
  | perm h => exact ⟨fun s e he => s e (h.mem_iff.mpr he), fun s e he => s e (h.mem_iff.mp he)⟩

/-- Finite successful prefixes, including the empty run. -/
inductive Run : Problem → Problem → Prop where
  /-- Stop. -/
  | stop (l) : Run l l
  /-- Continue with another legal move. -/
  | next {l r s} (step : Move m l r) (tail : Run r s) : Run l s

theorem traceEquiv {l r : Problem} (h : Run m l r) : sat m l ↔ sat m r := by
  induction h with
  | stop => rfl
  | next step _ ih => exact (stepEquiv m step).trans ih

/-- Equations represented by a list of bindings. -/
def equations (σ : Sub) : Problem := σ.map fun e => (.var e.1, e.2)

/-- Semantic Lemma₆ from an actual trace ending in variable bindings. -/
theorem solved {p q : Pat} {σ : Sub} (h : Run m [(p, q)] (equations σ)) :
    den m p = den m q ↔ holds m σ := by
  have e := traceEquiv m h
  simp only [sat, equations, List.forall_mem_map] at e
  simpa [holds] using e

/-- A singleton pattern at the valuation. -/
def Functional (p : Pat) : Prop := ∃ a, den m p = fun z => z = a

/-- The common point of two singleton denotations determines both values. -/
theorem singletonConjunction (a b z : D) :
    ((z = a ∧ z = b) ↔ z = a ∧ a = b) ∧
    ((z = a ∧ z = b) ↔ z = b ∧ a = b) :=
  ⟨⟨fun ⟨u, v⟩ => ⟨u, u.symm.trans v⟩, fun ⟨u, w⟩ => ⟨u, u.trans w⟩⟩,
   ⟨fun ⟨u, v⟩ => ⟨v, u.symm.trans v⟩, fun ⟨v, w⟩ => ⟨v.trans w.symm, v⟩⟩⟩

/-- Two outputs of Theorem₁. A successful trace replaces the impossible MGU hypothesis. -/
theorem conjunction {p q : Pat} {σ : Sub} (h : Run m [(p, q)] (equations σ))
    (hp : Functional m p) (hq : Functional m q) (z : D) :
    ((den m p z ∧ den m q z) ↔ den m p z ∧ holds m σ) ∧
    ((den m p z ∧ den m q z) ↔ den m q z ∧ holds m σ) := by
  rw [← solved m h]
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  rw [ha, hb]
  have e : (fun t => t = a) = (fun t => t = b) ↔ a = b := by
    constructor
    · exact fun eq => Eq.mp (congrFun eq a) rfl
    · rintro rfl
      rfl
  rw [e]
  exact singletonConjunction a b z

end Papers.applicative_matching
