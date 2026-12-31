module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Contracts

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

variable {B C L V T : Type}

/-- The test list in Figure 4. Block and loop labels come from the inactive prefix. -/
def order (k : Kind T) (blocks : List B) (loops : List C) : List (Abrupt B C) :=
  match k with
  | .expression _ => [.exception]
  | .statement =>
    [.exception, .returns, .breaks none, .continues none] ++
    blocks.map (fun b => .breaks (some b)) ++ loops.map (fun l => .continues (some l))

/-- First true flag, in program order. No such flag denotes normal completion. -/
def dispatch (flags : Abrupt B C → Bool) : List (Abrupt B C) → Option (Abrupt B C)
  | [] => none
  | a :: as => if flags a then some a else dispatch flags as

theorem dispatch_none (as : List (Abrupt B C)) (f : Abrupt B C → Bool) :
    dispatch f as = none ↔ ∀ a, a ∈ as → f a = false := by
  induction as with
  | nil => simp [dispatch]
  | cons a as ih =>
    cases h : f a <;> simp [dispatch, h, ih]

theorem dispatch_true {as : List (Abrupt B C)} {f : Abrupt B C → Bool}
    (mutex : ∀ i j, f i = true → f j = true → i = j)
    {a : Abrupt B C} (ha : a ∈ as) (fa : f a = true) : dispatch f as = some a := by
  induction as with
  | nil => contradiction
  | cons i is ih =>
    cases h : f i with
    | true => rw [dispatch, ite_eq_left h, mutex i a h fa]
    | false =>
      simp only [dispatch, h, Bool.false_eq_true, ↓reduceIte]
      cases ha with
      | head => simp [h] at fa
      | tail _ p => exact ih p

/-- A footprint valuation supplies all generated function arguments. -/
abbrev Arguments (c : Contract B C L V) := Store {l // c.reads l = true} V

/-- Symbols for one APE identifier. The same record can be reused across all its calls. -/
structure Symbols [DecidableEq L] (c : Contract B C L V) where
  /-- The mark on the *single* assignable term of this occurrence. -/
  marked : Bool
  /-- A mixed frame cannot be represented as a one-slot occurrence. -/
  marking : ∀ l, c.must l = (marked && c.frame l)
  /-- Pre-state flags. -/
  flags : Arguments c → Abrupt B C → Bool
  /-- The abstract update, with one frame and one footprint term. -/
  update : Family 1 1 L V (Arguments c)
  /-- All frame variations must obey Definition 12. -/
  legal : Interprets update
  /-- Post-state exception function. -/
  exception : Arguments c → Option V
  /-- Post-state result function. -/
  result : Arguments c → V

variable [DecidableEq L]

/-- The concrete tuple passed to the interpretation, retaining the syntax's mark. -/
def terms {c : Contract B C L V} (z : Symbols c) : Fin 1 → Slot L :=
  fun _ => ⟨c.frame, z.marked⟩

theorem markedSlot {c : Contract B C L V} (z : Symbols c) {l : L} (h : c.must l = true) :
    (terms z 0).must = true := by
  rw [z.marking l] at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- Mixed mandatory and optional terms require a different frame arity. -/
theorem mixedNeedsTuple {c : Contract B C L V} {x y : L}
    (hx : c.must x = true) (hf : c.frame y = true) (hy : c.must y = false) :
    ¬Nonempty (Symbols c) := by
  rintro ⟨z⟩
  have e : z.marked = true := markedSlot z hx
  rw [z.marking, e, hf] at hy
  contradiction

/-- Figure 3 or 4, in order. Payload symbols are evaluated after the update. -/
def generate (c : Contract B C L V) (z : Symbols c) (as : List (Abrupt B C))
    (s : Store L V) : EndState B C (Store L V) V :=
  let f := z.flags (value c.reads s)
  let t := evaluate z.update (terms z) (fun _ => value c.reads) s
  ⟨dispatch f as, t, z.result (value c.reads t), z.exception (value c.reads t)⟩

/-- The extra path formulas with normal defined by the inactive flags. -/
def guards (c : Contract B C L V) (z : Symbols c) (as : List (Abrupt B C))
    (s : Store L V) : Prop :=
  let f := z.flags (value c.reads s)
  let t := generate c z as s
  (∀ i, i ∈ as → (f i = true ↔ c.pre i s)) ∧
    (∀ i j, i ∈ as → j ∈ as → f i = true → f j = true → i = j) ∧
    (t.mode = some .exception → t.exc ≠ none) ∧ c.post s t

/-- Figure 3 never assigns to v on the exceptional branch. Statements bypass assignment. -/
def resume (k : Kind T) (v : L) (t : EndState B C (Store L V) V) : Store L V :=
  match k, t.mode with
  | .expression _, none => applyPatch (write v t.result) t.mem
  | _, _ => t.mem

/-- A continuation absorbs the surrounding program context, including abrupt handlers. -/
abbrev Context (B C L V : Type) :=
  EndState B C (Store L V) V → Store L V → Option (Store L V)

/-- The conclusion before replacement, for a single APE with no global constraints. -/
def conclusion (live : Store L V → Region L) (k : Kind T) (v : L) (c : Contract B C L V)
    (path : Store L V → Prop) (ctx : Context B C L V) :
    AbstractSES Unit (Program B C L V) (Store L V) where
  path _ := path
  store _ := id
  instances := Represents live k c
  execute p s := (p.run s).bind fun t => ctx t (resume k v t)

/-- The premise after replacement. The fresh logical symbols are interpreted by z. -/
def premise (k : Kind T) (v : L) (c : Contract B C L V) (as : List (Abrupt B C))
    (path : Store L V → Prop) (ctx : Context B C L V) (z : Symbols c)
    (s t : Store L V) : Prop :=
  let e := generate c z as s
  path s ∧ guards c z as s ∧ ctx e (resume k v e) = some t

/-- Theorems 1 and 3 would in particular give this instance with Skip as initial update
and no old uninterpreted symbols. Any legal extension is allowed. -/
def CoversConclusion (live : Store L V → Region L) (k : Kind T) (v : L)
    (c : Contract B C L V) (as : List (Abrupt B C)) (path : Store L V → Prop)
    (ctx : Context B C L V) : Prop :=
  ∀ t, abstractMeaning (conclusion live k v c path ctx) t →
    ∃ z s, premise k v c as path ctx z s t

/-- Theorems 2 and 4 must reflect each premise result into some source instance. -/
def ReflectsPremise (live : Store L V → Region L) (k : Kind T) (v : L)
    (c : Contract B C L V) (as : List (Abrupt B C)) (path : Store L V → Prop)
    (ctx : Context B C L V) : Prop :=
  ∀ z s t, premise k v c as path ctx z s t →
    abstractMeaning (conclusion live k v c path ctx) t

/-- Derive the exact frame restriction from the printed Definition 12, independently
of the flags, the values of the fresh symbols and the particular arguments. -/
theorem generateFrame (c : Contract B C L V) (z : Symbols c) (as : List (Abrupt B C))
    (s : Store L V) {l : L} (hl : c.frame l = false) : (generate c z as s).mem l = s l := by
  rcases z.legal.1 (terms z) (fun _ => value c.reads s) s l with
    ⟨_, h⟩ | e
  · change c.frame l = true at h
    rw [hl] at h
    contradiction
  · exact e.symm

/-- With no abrupt modes enabled, the dispatch tree actually falls through. -/
theorem noFlags (as : List (Abrupt B C)) :
    dispatch (fun _ => false) as = none := (dispatch_none as _).mpr fun _ _ => rfl

end Papers.schematic_program_proofs_with_abstract_execution
