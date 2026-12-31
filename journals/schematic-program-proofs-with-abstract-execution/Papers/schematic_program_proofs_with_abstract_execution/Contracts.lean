module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

/-- The two allowed kinds of APE, indexed by the object-language type of the result. -/
inductive Kind (T : Type) where
  /-- Statement. -/
  | statement
  /-- Expression with the indicated static result type. -/
  | expression (ty : T)

/-- Def. 7 and Appendix A. B and C index the enclosing block and loop labels. -/
inductive Abrupt (B C : Type) where
  /-- Throw. -/
  | exception
  /-- Return from the enclosing method. -/
  | returns
  /-- None represents an unlabeled break. -/
  | breaks (label : Option B)
  /-- None represents an unlabeled continue. -/
  | continues (label : Option C)
  deriving DecidableEq

/-- The state and mode reached on termination, with the distinguished payload registers. -/
structure EndState (B C S V : Type) where
  /-- Absence of an abrupt mode denotes normal completion. -/
  mode : Option (Abrupt B C)
  /-- Final program memory. -/
  mem : S
  /-- Expression value or return register. -/
  result : V
  /-- A missing exception is the null reference. -/
  exc : Option V

/-- A denotation together with the static information needed by hasToFor. -/
structure Program (B C L V : Type) where
  /-- Divergence has no end state. -/
  run : Store L V → Option (EndState B C (Store L V) V)
  /-- A CFG path is represented by its sequence of assignment targets. -/
  paths : Ensemble (List L)

/-- The behavior part of Definition 7, after valuation of the specification variables. -/
structure Contract (B C L V : Type) where
  /-- Assignable locations, including compulsory ones. -/
  frame : Region L
  /-- Compulsory assignments. -/
  must : Region L
  /-- Every compulsory location occurs in the frame. -/
  subset : Covers frame must
  /-- Accessible locations. -/
  reads : Region L
  /-- Appendix A interprets total as requiring termination. -/
  total : Bool
  /-- Classification by mutually exclusive abrupt preconditions. -/
  pre : Abrupt B C → Ensemble (Store L V)
  /-- Def. 7(4). -/
  mutex : ∀ s i j, pre i s → pre j s → i = j
  /-- The selected postcondition can access the initial heap and final registers. -/
  post : Store L V → Ensemble (EndState B C (Store L V) V)

variable {B C L V T I : Type}

/-- Definition 7. Identifier and result type stay visible after specification instantiation. -/
structure Element (I T B C L V : Type) where
  /-- Identifier shared across occurrences. -/
  name : I
  /-- Statement or expression. -/
  kind : Kind T
  /-- Instantiated behavior and frame annotations. -/
  spec : Contract B C L V

/-- Evaluating the necessary and sufficient preconditions, including normal completion. -/
def Matches (c : Contract B C L V) (s : Store L V) (m : Option (Abrupt B C)) : Prop :=
  ∀ a, m = some a ↔ s ∈ c.pre a

/-- Appendix A(1). A field of a previously uncreated object may change.
The live predicate is always true on externally visible program variables. -/
def FrameFor (live : Store L V → Region L) (c : Contract B C L V)
    (p : Program B C L V) : Prop :=
  ∀ s t, p.run s = some t → ∀ l, live s l = true → c.frame l = false → t.mem l = s l

/-- Appendix A(2) concerns syntactic writes on every path. -/
def HasToFor (c : Contract B C L V) (p : Program B C L V) : Prop :=
  ∀ l, c.must l = true → ∀ path, path ∈ p.paths → l ∈ path

/-- The fresh result slot is in the expression wrapper's assignable locations. -/
def View (k : Kind T) (c : Contract B C L V) :=
  Store {l // c.frame l = true} V × (match k with | .statement => Unit | .expression _ => V)

/-- Observable values supplied to the fresh predicate of Appendix A(3). -/
def observe (k : Kind T) (c : Contract B C L V)
    (t : EndState B C (Store L V) V) : View k c :=
  match k with
  | .statement => (value c.frame t.mem, ())
  | .expression _ => (value c.frame t.mem, t.result)

/-- The p. 49 substitution. All non-accessible heap fields can be varied.
An ordinary non-accessible variable receives a fresh value only if it occurs. -/
def anonymize (heap occurs : Region L) (c : Contract B C L V) (s fresh : Store L V) :
    Store L V :=
  fun l => if (heap l || occurs l) && !c.reads l then fresh l else s l

/-- Appendix A(3), including its asymmetric boxes and the restricted list of
ordinary variables. The separate fresh expression result is observed via View. -/
def FootprintClause (heap occurs : Region L) (k : Kind T) (c : Contract B C L V)
    (p : Program B C L V) : Prop :=
  ∀ s fresh, ∀ test : View k c → Prop,
    (∀ t, p.run s = some t → test (observe k c t)) ↔
    (∀ u, p.run (anonymize heap occurs c s fresh) = some u → u.mode = none →
      test (observe k c u))

/-- The all-input version additionally permits varying variables absent from p. -/
def FootprintFor (k : Kind T) (c : Contract B C L V) (p : Program B C L V) : Prop :=
  ∀ s r, Agree c.reads s r → ∀ test : View k c → Prop,
    (∀ t, p.run s = some t → test (observe k c t)) ↔
    (∀ u, p.run r = some u → u.mode = none → test (observe k c u))

theorem clauseOfAll {p : Program B C L V} {k : Kind T} {c : Contract B C L V}
    (h : FootprintFor k c p) (heap occurs : Region L) : FootprintClause heap occurs k c p := by
  intro s f
  apply h
  intro l hl
  simp [anonymize, hl]

theorem clauseNormal {heap occurs : Region L} {p : Program B C L V} {k : Kind T}
    {c : Contract B C L V} (h : FootprintClause heap occurs k c p)
    {s t} (ht : p.run s = some t) : t.mode = none := by
  have test := h s s (fun _ => False)
  have same : anonymize heap occurs c s s = s := by
    funext l
    simp [anonymize]
  rw [same] at test
  cases m : t.mode with
  | none => rfl
  | some a =>
    exfalso
    apply test.mpr _ t ht
    intro u hu normal
    cases Option.some.inj (hu.symm.trans ht)
    rw [m] at normal
    contradiction

/-- Appendix A(4) uses the diamond on the wrapped program. -/
def TerminationFor (c : Contract B C L V) (p : Program B C L V) : Prop :=
  c.total = true → ∀ s, ∃ t, p.run s = some t

/-- Appendix A(5–6). A mismatching abrupt exit is not caught by the single matching
handler. Its box is vacuous. A normal exit must reach the correct flag. -/
def BehaviorFor (c : Contract B C L V) (p : Program B C L V) : Prop :=
  ∀ s t, p.run s = some t → ∀ requested, Matches c s requested →
    t.mode = none ∨ t.mode = requested → t.mode = requested ∧ t ∈ c.post s

/-- Definition 9 after interpreting the heap mask and occurrence set of p. -/
def ScopedRepresents (live : Store L V → Region L) (heap occurs : Region L)
    (k : Kind T) (c : Contract B C L V) (p : Program B C L V) : Prop :=
  FrameFor live c p ∧ HasToFor c p ∧ FootprintClause heap occurs k c p ∧
  TerminationFor c p ∧ BehaviorFor c p

/-- The useful stronger version that quantifies over all footprint-equivalent states. -/
def Represents (live : Store L V → Region L) (k : Kind T)
    (c : Contract B C L V) (p : Program B C L V) : Prop :=
  FrameFor live c p ∧ HasToFor c p ∧ FootprintFor k c p ∧
  TerminationFor c p ∧ BehaviorFor c p

theorem toScoped {live : Store L V → Region L} {k : Kind T} {c : Contract B C L V}
    {p : Program B C L V} (h : Represents live k c p) (heap occurs : Region L) :
    ScopedRepresents live heap occurs k c p := by
  obtain ⟨f, w, r, t, b⟩ := h
  exact ⟨f, w, clauseOfAll r heap occurs, t, b⟩

/-- The displayed footprint box actually excludes every abrupt exit, even a legal throw. -/
theorem footprintNormal {k : Kind T} {c : Contract B C L V} {p : Program B C L V}
    (h : FootprintFor k c p) {s t} (ht : p.run s = some t) : t.mode = none := by
  exact clauseNormal (clauseOfAll h (fun _ => true) (fun _ => true)) ht

/-- Changing the second box to p' yields frame equality for every terminating pair. -/
def WrappedFootprint (k : Kind T) (c : Contract B C L V) (p : Program B C L V) : Prop :=
  ∀ s r, Agree c.reads s r → ∀ test : View k c → Prop,
    (∀ t, p.run s = some t → test (observe k c t)) ↔
    (∀ u, p.run r = some u → test (observe k c u))

theorem wrappedAgree {k : Kind T} {c : Contract B C L V} {p : Program B C L V}
    (h : WrappedFootprint k c p) {s r t u} (a : Agree c.reads s r)
    (ht : p.run s = some t) (hu : p.run r = some u) :
    observe k c t = observe k c u := by
  apply (h s r a (fun v => observe k c t = v)).mp _ u hu
  intro w hw
  rw [Option.some.inj (hw.symm.trans ht)]

theorem repairNormal {k : Kind T} {c : Contract B C L V} {p : Program B C L V}
    (h : FootprintFor k c p) : WrappedFootprint k c p := by
  intro s r a test
  rw [h s r a test]
  exact ⟨fun b u hu => b u hu (footprintNormal h hu), fun b u hu _ => b u hu⟩

/-- Definition 8 at semantic level. The occurrence type enforces a nonempty fragment.
A single substitution environment contains both location sets and logical symbols. -/
structure Fragment (I T B C L V E Occ P : Type) where
  /-- At least one abstract occurrence. -/
  first : Occ
  /-- Occurrence after the simultaneous substitutions. -/
  element : E → Occ → Element I T B C L V
  /-- Individual global constraints, conjoined at each state. -/
  constraints : E → Ensemble (Store L V)
  /-- Assemble the whole program from the occurrence substitutions. -/
  plug : (Occ → Program B C L V) → P

/-- Definition 10(4–7) at fixed, well-typed, already scope-checked substitution.
The renaming operation comes from the object language's binding conventions. -/
def Legal {E Occ P : Type} (live : Store L V → Region L)
    (f : Fragment I T B C L V E Occ P) (e : E)
    (rename : Occ → Occ → Program B C L V → Program B C L V)
    (sub : Occ → Program B C L V) (p : P) : Prop :=
  (∀ s, s ∈ f.constraints e) ∧ p = f.plug sub ∧
  (∀ i, Represents live (f.element e i).kind (f.element e i).spec (sub i)) ∧
  (∀ i j, (f.element e i).name = (f.element e j).name → rename i j (sub i) = sub j)

/-- Definition 14 after substitution. The counter ranges over legal program instances. -/
structure AbstractSES (K P S : Type) where
  /-- Closed path conditions. -/
  path : K → Ensemble S
  /-- Potentially abstract update. -/
  store : K → S → S
  /-- Legal occurrences of the program counter. -/
  instances : Ensemble P
  /-- Normal execution including any surrounding handlers. -/
  execute : P → S → Option S

/-- Definition 15, preserving the concrete program argument. -/
def abstractK {K P S : Type} (a : AbstractSES K P S) (k : K) (s : S) (p : P) (t : S) :=
  p ∈ a.instances ∧ s ∈ a.path k ∧ a.execute p (a.store k s) = some t

/-- Union over starting stores, concrete programs and interpretations. -/
def abstractMeaning {K P S : Type} (a : AbstractSES K P S) (t : S) : Prop :=
  ∃ s p k, abstractK a k s p t

end Papers.schematic_program_proofs_with_abstract_execution
