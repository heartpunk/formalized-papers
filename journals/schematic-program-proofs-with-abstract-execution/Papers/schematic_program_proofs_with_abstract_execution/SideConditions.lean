module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Side

/-- Source syntax is needed here. A set variable need not be a variable location. -/
inductive Term (X O F R : Type) where
  /-- An ordinary program variable. -/
  | variableLoc (x : X)
  /-- A single heap cell. -/
  | cell (o : O) (f : F)
  /-- An abstract location set name. -/
  | dynamic (r : R)
  /-- The contraction placeholder. -/
  | hole

/-- Free program variables, free heap, and arguments of value subterms. -/
structure Reads (X R : Type) where
  /-- Free program variables in the target. -/
  vars : Ensemble X
  /-- Whether the heap occurs freely. -/
  heap : Bool
  /-- Location constants used under value. -/
  sets : Ensemble R

/-- The two forms of explicit facts inspected by Definition 17. -/
structure Facts (X O F R : Type) where
  /-- A singleton belongs to a specified set. -/
  member : Address X O F → Ensemble (Term X O F R)
  /-- A location term is included in a union. -/
  subset : Term X O F R → Ensemble (List (Term X O F R))

variable {X O F R : Type} [DecidableEq X] [DecidableEq O] [DecidableEq F]

/-- The interpretation of the dynamic location-set constants. -/
abbrev World (X O F R : Type) := R → Region (Address X O F)

/-- Membership after interpretation. The erased slot contributes no locations. -/
def eval (w : World X O F R) : Term X O F R → Region (Address X O F)
  | .variableLoc x => fun a => decide (a = .pv x)
  | .cell o f => fun a => decide (a = .field o f)
  | .dynamic r => w r
  | .hole => fun _ => false

/-- Definition 16 retains the distinction between implication and explicit membership. -/
def Irrelevant (path : World X O F R → Prop) (xs : List (Term X O F R))
    (t : Reads X R) : Prop :=
  ∀ z, z ∈ xs → z = .hole ∨
    ((∀ r, r ∈ t.sets → ∀ w, path w → Apart (eval w z) (w r)) ∧
     (∀ x, z = .variableLoc x → x ∉ t.vars) ∧
     (∀ o f, z = .cell o f → ¬t.heap))

/-- The explicit path facts must be true at each point where the rule is used. -/
def Holds (c : Facts X O F R) (w : World X O F R) : Prop :=
  (∀ a t, t ∈ c.member a → eval w t a = true) ∧
  (∀ t ts, ts ∈ c.subset t → ∀ a, eval w t a = true →
    ∃ u, u ∈ ts ∧ eval w u a = true)

/-- Definition 17. The first tuple has already been filtered to the marked terms. -/
def Overwrites (c : Facts X O F R) (marked targets : List (Term X O F R)) : Prop :=
  ∀ t, t ∈ targets → t = .hole ∨ t ∈ marked ∨
    (∃ x u, t = .variableLoc x ∧ u ∈ marked ∧ c.member (.pv x) u) ∨
    (∃ o f u, t = .cell o f ∧ u ∈ marked ∧ c.member (.field o f) u) ∨
    (∃ ts, (∀ u, u ∈ ts → u ∈ marked) ∧ c.subset t ts)

/-- Every accepted overwrite reduces to actual pointwise coverage in a satisfying world. -/
theorem covers {c : Facts X O F R} {w : World X O F R} {marked targets : List (Term X O F R)}
    (facts : Holds c w) (check : Overwrites c marked targets)
    {t} (ht : t ∈ targets) {a} (ha : eval w t a = true) :
    ∃ u, u ∈ marked ∧ eval w u a = true := by
  rcases check t ht with rfl | h | ⟨x, u, rfl, hu, h⟩ | ⟨o, f, u, rfl, hu, h⟩ | ⟨us, sub, h⟩
  · cases ha
  · exact ⟨t, h, ha⟩
  · simp [eval] at ha
    subst a
    exact ⟨u, hu, facts.1 _ _ h⟩
  · simp [eval] at ha
    subst a
    exact ⟨u, hu, facts.1 _ _ h⟩
  · obtain ⟨u, hu, hit⟩ := facts.2 _ _ h _ ha
    exact ⟨u, sub u hu, hit⟩

/-- All locations directly read by the target, including heap references. -/
def Free (t : Reads X R) : Address X O F → Prop
  | .pv x => x ∈ t.vars
  | .field .. => t.heap

/-- Enforce disjointness also between dynamic locations and directly read variables. -/
def Separated (path : World X O F R → Prop) (xs : List (Term X O F R))
    (t : Reads X R) : Prop :=
  Irrelevant path xs t ∧ ∀ z, z ∈ xs → ∀ w, path w → ∀ a, Free t a → eval w z a = false

/-- The exact read domain of a term after the conservative free-heap approximation. -/
def Accessed (w : World X O F R) (t : Reads X R) (a : Address X O F) : Prop :=
  Free t a ∨ ∃ r, r ∈ t.sets ∧ w r a = true

theorem separate {path : World X O F R → Prop} {xs : List (Term X O F R)} {t : Reads X R}
    {w} (hw : path w) (h : Separated path xs t) {a} (ha : Accessed w t a)
    {z} (hz : z ∈ xs) : eval w z a = false := by
  rcases ha with free | ⟨r, hr, hit⟩
  · exact h.2 z hz w hw a free
  · rcases h.1 z hz with rfl | cond
    · rfl
    · cases e : eval w z a with
      | false => rfl
      | true => have := cond.1 r hr w hw a e; rw [hit] at this; contradiction

/-- On an explicit program variable the additional test is redundant. -/
theorem concreteSafe {path : World X O F R → Prop} {t : Reads X R} (x : X)
    (h : Irrelevant path [.variableLoc x] t) : Separated path [.variableLoc x] t := by
  refine ⟨h, ?_⟩
  intro z hz _ _ a free
  simp at hz
  subst z
  rcases h _ (List.mem_singleton_self _) with e | c
  · contradiction
  · simp only [eval, decide_eq_false_iff_not]
    rintro rfl
    exact c.2.1 x rfl free

/-- A concrete dynamic-set alias missed by the syntactic implication in Definition 16. -/
theorem alias :
    let t : Reads Unit Unit := ⟨fun _ => True, false, fun _ => False⟩
    let xs : List (Term Unit Unit Unit Unit) := [.dynamic ()]
    let w : World Unit Unit Unit Unit := fun _ _ => true
    Irrelevant (fun _ => True) xs t ∧ Accessed w t (.pv ()) ∧
      eval w (.dynamic ()) (.pv ()) = true := by
  refine ⟨?_, .inl trivial, rfl⟩
  intro z hz
  simp at hz
  subst z
  exact .inr ⟨fun _ h => False.elim h, fun _ h => by contradiction,
    fun _ _ h => by contradiction⟩

end Side

end Papers.schematic_program_proofs_with_abstract_execution
