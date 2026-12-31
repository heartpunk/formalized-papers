module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Slide
public import Papers.schematic_program_proofs_with_abstract_execution.Contracts

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Division

/-- The five program variables of Example 3. -/
inductive Var where
  /-- Quotient. -/
  | x
  /-- Numerator. -/
  | y
  /-- Denominator. -/
  | z
  /-- Incremented variable. -/
  | a
  /-- Doubled result. -/
  | b
  deriving DecidableEq

/-- Use 32-bit signed integers for the Java arithmetic. -/
abbrev Mem := Store Var Int32

/-- The expression is evaluated before assignment. A division by zero skips the write. -/
def divide : Slide.Action Var Int32 Unit := fun s =>
  if s .z = 0 then (some (), s)
  else (none, applyPatch (write .x (Int32.ofInt ((s .y).toInt.tdiv (s .z).toInt))) s)

/-- The increment occurs before doubling. -/
def increment : Slide.Action Var Int32 Unit := fun s =>
  let t := applyPatch (write .a (s .a + 1)) s
  (none, applyPatch (write .b (2 * t .a)) t)

/-- First frame. -/
def xOnly (v : Var) : Bool := decide (v = .x)

/-- First footprint. -/
def yz (v : Var) : Bool := decide (v = .y ∨ v = .z)

/-- Second frame. -/
def ab (v : Var) : Bool := decide (v = .a ∨ v = .b)

/-- Second footprint. -/
def aOnly (v : Var) : Bool := decide (v = .a)

/-- Listing 4's three frame tests and the four mutex tests hold for all inputs. -/
theorem constraints :
    Apart xOnly ab ∧ Apart xOnly aOnly ∧ Apart ab yz ∧
    (∀ s, (increment s).1 = none) ∧ (∀ s, (divide s).1 = some () ↔ s .z = 0) := by
  refine ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro l h
    cases l <;> first | rfl | contradiction
  · intro l h
    cases l <;> first | rfl | contradiction
  · intro l h
    cases l <;> first | rfl | contradiction
  · intro s
    by_cases hz : s .z = 0 <;> simp [divide, hz]

/-- P as a concrete statement with one possible exception. -/
def program : Program Empty Empty Var Int32 where
  run s := some ⟨(divide s).1.map (fun _ => .exception), (divide s).2, 0,
    (divide s).1.map (fun _ => 1)⟩
  paths p := p = [] ∨ p = [.x]

/-- Instantiated specification of P from Listing 4. -/
def spec : Contract Empty Empty Var Int32 where
  frame := xOnly
  must _ := false
  subset := by intro _ h; contradiction
  reads := yz
  total := true
  pre i s := i = .exception ∧ s .z = 0
  mutex := fun _ _ _ h g => h.1.trans g.1.symm
  post _ _ := True

/-- Two inputs agree on the footprint but disagree on an unassigned frame location. -/
def input (x : Int32) : Mem := fun v => if v = .x then x else 0

/-- No choice of occurrence mask can make the asymmetric p. 49 box admit this throw. -/
theorem failsScoped (heap occurs : Region Var) :
    ¬ScopedRepresents (fun _ _ => true) heap occurs (.statement : Kind Unit) spec program := by
  intro h
  have bad := clauseNormal h.2.2.1 (s := input 0)
    (t := ⟨some .exception, input 0, 0, some 1⟩) rfl
  contradiction

theorem exampleThreePrinted : ¬FootprintFor (Kind.statement (T := Unit)) spec program := by
  intro h
  have bad := footprintNormal h (s := input 0)
    (t := ⟨some .exception, input 0, 0, some 1⟩) rfl
  contradiction

theorem exampleThreeWrapped : ¬WrappedFootprint (Kind.statement (T := Unit)) spec program := by
  intro h
  have agree : Agree spec.reads (input 0) (input 1) := by
    intro v hv
    cases v <;> first | rfl | contradiction
  have bad := wrappedAgree h agree
    (t := ⟨some .exception, input 0, 0, some 1⟩)
    (u := ⟨some .exception, input 1, 0, some 1⟩) rfl rfl
  have e : (0 : Int32) = 1 := congrFun (congrArg Prod.fst bad) ⟨.x, rfl⟩
  exact (by decide : (0 : Int32) ≠ 1) e

/-- Example 4's precondition lacks Figure 1's abrupt-case relevance requirement.
Observing a distinguishes the two orders on a zero divisor. -/
theorem orderMatters :
    (Slide.seq divide increment (input 0)).2 .a = 0 ∧
    (Slide.seq increment divide (input 0)).2 .a = 1 := ⟨rfl, rfl⟩

theorem incrementEffects : Slide.Effects increment ab aOnly := by
  constructor
  · intro s v h
    cases v <;> first | rfl | contradiction
  · intro s t h
    refine ⟨rfl, ?_⟩
    have e : s .a = t .a := h .a rfl
    intro v hv
    cases v <;> first | contradiction | simp [increment, applyPatch, write, e]

/-- At nonzero divisors the full output stores coincide. -/
theorem normalOrder (s : Mem) (nz : s .z ≠ 0) :
    Slide.seq divide increment s = Slide.seq increment divide s := by
  have h : (increment s).2 .z ≠ 0 := nz
  simp only [Slide.seq, divide, ite_eq_right nz, ite_eq_right h]
  apply Prod.ext
  · rfl
  · funext v
    cases v <;> rfl

/-- Second statement of the same concrete substitution. -/
def twice : Program Empty Empty Var Int32 where
  run s := some ⟨none, (increment s).2, 0, none⟩
  paths := single [.a, .b]

/-- The normally completing second occurrence in Listing 4. -/
def second : Contract Empty Empty Var Int32 where
  frame := ab
  reads := aOnly
  must _ := false
  subset := by intro _ h; contradiction
  total := true
  pre _ := fun _ => False
  mutex := by intro _ _ _ h; contradiction
  post _ := fun _ => True

theorem secondValid :
    Represents (fun _ _ => true) (.statement : Kind Unit) second twice := by
  refine ⟨?_, ?_, ?_, fun _ s => ⟨_, rfl⟩, ?_⟩
  · intro s t e l _ hw
    cases Option.some.inj e
    exact incrementEffects.1 s l hw
  · intro _ h
    cases h
  · intro s t agr test
    have e := agree_iff.mp (incrementEffects.2 _ _ agr).2
    simp [twice, observe, second, e]
  · intro _ t e m h _
    cases Option.some.inj e
    cases m with
    | none => exact ⟨rfl, trivial⟩
    | some a => exact False.elim ((h a).mp rfl)

/-- Listing 4 after fixing the frame and predicate substitutions on pp. 16–17.
Keep the two concrete program slots as the program sequence. -/
def listing : Fragment Bool Unit Empty Empty Var Int32 Unit Bool
    (Program Empty Empty Var Int32 × Program Empty Empty Var Int32) where
  first := false
  element _ i := ⟨i, .statement, if i then second else spec⟩
  constraints _ := fun s =>
    Apart xOnly ab ∧ Apart xOnly aOnly ∧ Apart ab yz ∧
    ((divide s).1 ≠ none → (increment s).1 = none)
  plug sub := (sub false, sub true)

/-- At this instantiation Definition 10(6) fails, despite the constraints and the
independently successful Q instance. The predicate of P only reads the given footprint. -/
theorem illegalSubstitution :
    (∀ s, s ∈ listing.constraints ()) ∧
    (∀ s t, Agree yz s t → (s .z = 0 ↔ t .z = 0)) ∧
    ¬Legal (fun _ _ => true) listing () (fun _ _ => id)
      (fun i => if i then twice else program) (program, twice) := by
  refine ⟨fun s => ⟨constraints.1, constraints.2.1, constraints.2.2.1,
    fun _ => constraints.2.2.2.1 s⟩, ?_, ?_⟩
  · intro _ _ h
    rw [h .z rfl]
  · intro h
    exact exampleThreePrinted (h.2.2.1 false).2.2.1

end Division

end Papers.schematic_program_proofs_with_abstract_execution
