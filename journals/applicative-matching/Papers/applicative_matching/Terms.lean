module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted study of Ádám Kurucz, Péter Bereczky and Dániel
Horpácsi, Unification and anti-unification in applicative matching logic
(2026), doi:10.1016/j.jlamp.2026.101128. Article CC BY 4.0.
See README.md for artifact revisions and scope.
-/

public import Papers.applicative_matching.Anti

@[expose] public section

namespace Papers.applicative_matching

/-- Applicative term syntax embedded in patterns, with no logical connectives. -/
def term : Pat → Prop
  | .var _ | .sym _ => True
  | .app f a => term f ∧ term a
  | .bot | .imp _ _ => False

/-- A single-valued applicative algebra. The interpretation of an application
need not be injective for anti-unification. -/
structure Algebra (D : Type) where
  /-- Variable valuation. -/
  val : Nat → D
  /-- Interpretation of symbols. -/
  atom : Nat → D
  /-- Total binary operation. -/
  join : D → D → D

variable {D : Type} (a : Algebra D)

/-- Regard the algebra as a matching model. -/
def Algebra.model : Model D :=
  (a.val, fun c z => z = a.atom c, fun x y z => z = a.join x y)

/-- Compute a value. Nonterms return a default that is never used by the term lemmas. -/
def value : Pat → D
  | .var x => a.val x
  | .sym c => a.atom c
  | .app f t => a.join (value f) (value t)
  | .bot | .imp _ _ => a.val 0

theorem denTerm (p : Pat) (h : term p) :
    den a.model p = fun z => z = value a p := by
  induction p with
  | var | sym => rfl
  | imp | bot => cases h
  | app f t ihf iht =>
    simp only [den, ihf h.1, iht h.2]
    funext z
    simp [Algebra.model, Model.apply, value]

theorem termKeys {p q : Pat} (hp : term p) (hq : term q) :
    ∀ k ∈ keys (generalize p q), term k.1 ∧ term k.2 := by
  induction p generalizing q <;> cases q <;>
    simp [term] at hp hq <;> try contradiction
  all_goals
    first
    | rename_i f t ihf iht g u
      rw [generalize, keys]
      intro k hk
      exact (List.mem_append.mp hk).elim (ihf hp.1 hq.1 k) (iht hp.2 hq.2 k)
    | rw [generalize] <;> try solve | simp
      split <;> simp_all [keys, term]

/-- Anti-unification for all term inputs, with no residual side conditions for the caller. -/
theorem disjunction {p q : Pat} (hp : term p) (hq : term q) (z : D) :
    predAUP a.model (generalize p q) z ↔ den a.model p z ∨ den a.model q z := by
  have v (r : Bool) : viable a.model (generalize p q) r := by
    intro k hk
    obtain ⟨h, j⟩ := termKeys hp hq k hk
    cases r
    · exact ⟨_, denTerm a k.1 h⟩
    · exact ⟨_, denTerm a k.2 j⟩
  rw [output, and_iff_left (v false), and_iff_left (v true)]

/-- Pair injectivity is needed for decomposition in the unification direction. -/
def Pairing : Prop :=
  ∀ x y z w, a.join x y = a.join z w → x = z ∧ y = w

theorem termEquality {p q : Pat} (hp : term p) (hq : term q) :
    den a.model p = den a.model q ↔ value a p = value a q := by
  rw [denTerm a p hp, denTerm a q hq]
  constructor
  · intro h
    exact Eq.mp (congrFun h (value a p)) rfl
  · intro h
    rw [h]

/-- The very same residual pairs express a conjunction of equations in unification. -/
theorem residual (inj : Pairing a) {p q : Pat} (hp : term p) (hq : term q) :
    sat a.model (keys (generalize p q)) ↔ value a p = value a q := by
  induction p generalizing q <;> cases q <;>
    simp [term] at hp hq <;> try contradiction
  all_goals
    first
    | rename_i f t ihf iht g u
      rw [generalize, keys, value, value]
      have append (l r) : sat a.model (l ++ r) ↔ sat a.model l ∧ sat a.model r := by
        simp only [sat, List.mem_append]
        exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
          fun ⟨s, t⟩ e he => he.elim (s e) (t e)⟩
      rw [append, ihf hp.1 hq.1, iht hp.2 hq.2]
      exact ⟨fun ⟨e, b⟩ => by rw [e, b], inj _ _ _ _⟩
    | rw [generalize] <;> try solve | simp
      split
      · rename_i eq
        simp [keys, sat, eq]
      · rw [keys, satCons, termEquality a (by simp [term, *]) (by simp [term, *])]
        simp [sat]

/-- Orient residual equations. Nonvariable pairs are left unresolved by returning none. -/
def orient : Problem → Option Sub
  | [] => some []
  | (.var x, t) :: l => (orient l).map ((x, t) :: ·)
  | (t, .var x) :: l => (orient l).map ((x, t) :: ·)
  | _ => none

theorem orientSat (m : Model D) (l : Problem) (σ : Sub) (h : orient l = some σ) :
    sat m l ↔ holds m σ := by
  induction l generalizing σ with
  | nil =>
    simp [orient] at h
    subst σ
    simp [sat, holds]
  | cons e l ih =>
    have c (x : Nat) (t : Pat) (r : Sub) :
        holds m ((x, t) :: r) ↔ den m (.var x) = den m t ∧ holds m r := by
      simp [holds]
    rcases e with ⟨p, q⟩
    rw [satCons]
    cases p <;> cases q <;> simp only [orient, Option.map_eq_some_iff, reduceCtorEq] at h <;>
      try contradiction
    all_goals
      obtain ⟨r, hr, rfl⟩ := h
      rw [c, ih _ hr] <;> exact and_congr eq_comm Iff.rfl

/-- Return oriented constraints, with no claim of acyclicity or MGU success. -/
def constraints (p q : Pat) := orient (keys (generalize p q))

/-- Both conjunction identities on every successful output of the procedure. -/
theorem constrained (inj : Pairing a) {p q : Pat} (hp : term p) (hq : term q)
    {σ : Sub} (h : constraints p q = some σ) (z : D) :
    ((den a.model p z ∧ den a.model q z) ↔ den a.model p z ∧ holds a.model σ) ∧
    ((den a.model p z ∧ den a.model q z) ↔ den a.model q z ∧ holds a.model σ) := by
  rw [← orientSat a.model _ _ (show orient (keys (generalize p q)) = some σ from h),
    residual a inj hp hq, denTerm a p hp, denTerm a q hq]
  exact singletonConjunction _ _ z

/-- The artifact example, preserving all names as parameters. -/
theorem exampleBindings (f g one x y z : Nat) :
    constraints (.app (.app (.app (.sym f) (.var x)) (.app (.sym g) (.sym one)))
        (.app (.sym g) (.var z)))
      (.app (.app (.app (.sym f) (.app (.sym g) (.var y))) (.app (.sym g) (.var y)))
        (.app (.sym g) (.app (.sym g) (.var x)))) =
      some [(x, .app (.sym g) (.var y)), (y, .sym one), (z, .app (.sym g) (.var x))] := by
  simp [constraints, generalize, keys, orient]

/-- The extra pair-injectivity hypothesis is inhabited for arbitrary valuations. -/
theorem syntacticPairing (v : Nat → Pat) :
    Pairing (⟨v, Pat.sym, Pat.app⟩ : Algebra Pat) :=
  fun _ _ _ _ h => Pat.app.inj h

end Papers.applicative_matching
