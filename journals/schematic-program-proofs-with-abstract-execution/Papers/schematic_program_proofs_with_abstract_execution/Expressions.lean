module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rules
public import Papers.schematic_program_proofs_with_abstract_execution.Execution

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace RepeatedExpression

/-- Four Boolean variables. q saves x between the two evaluations. -/
inductive Var where
  /-- The only assignable and accessible location of the expression. -/
  | x
  /-- Destination of the first assignment. -/
  | v
  /-- Observation between the assignments. -/
  | q
  /-- Destination of the second assignment. -/
  | w
  deriving DecidableEq

/-- No heap fields or labels are needed. -/
abbrev Mem := Store Var Bool

/-- The result type of the expression is Boolean. -/
abbrev expr : Kind Unit := .expression ()

/-- Both occurrences have the same single unmarked slot x. -/
@[expose] def spec : Contract Empty Empty Var Bool where
  frame l := decide (l = .x)
  must _ := false
  subset := by intro l h; contradiction
  reads l := decide (l = .x)
  total := true
  pre _ _ := False
  mutex := by intro _ _ _ h; contradiction
  post _ _ := True

/-- Eager Boolean OR evaluates the right operand even when the left operand is true.
The right operand assigns false to x and has value false. -/
@[expose] def consume : Program Empty Empty Var Bool where
  run s := some ⟨none, applyPatch (write .x false) s, s .x || false, none⟩
  paths p := p = [.x]

/-- All Appendix A conditions, including agreement of the expression result and
the framed memory for *every* pair of stores agreeing on the pre-value of x. -/
theorem legal : Represents (fun _ _ => true) expr spec consume := by
  refine ⟨?_, ?_, ?_, fun _ _ => ⟨_, rfl⟩, ?_⟩
  · intro s t ht l _ h
    cases Option.some.inj ht
    cases l <;> first | rfl | contradiction
  · intro l h
    contradiction
  · intro s r h test
    have same : value spec.frame (applyPatch (write .x false) s) =
        value spec.frame (applyPatch (write .x false) r) := by
      apply agree_iff.mp
      intro l hl
      cases l <;> first | rfl | contradiction
    have read := h .x rfl
    simp [consume, observe, read, same]
  · intro s t ht m condition _
    cases Option.some.inj ht
    cases m with
    | none => exact ⟨rfl, trivial⟩
    | some a => exact False.elim ((condition a).mp rfl)

/-- The result after evaluation and a possible throw. -/
abbrev Exit := EndState Empty Empty Mem Bool

/-- The first assignment followed by the intervening observation q := x. -/
@[expose] def save (a : Exit) : Mem :=
  let t := resume expr .v a
  applyPatch (write .q (t .x)) t

/-- A normal second exit assigns to w. No exception is handled here. -/
@[expose] def finish : Context Empty Empty Var Bool :=
  fun a s => match a.mode with
  | some _ => none
  | none => some s

/-- Evaluate the second occurrence under the supplied substitution. -/
@[expose] def second (p : Program Empty Empty Var Bool) (s : Mem) : Option Mem :=
  (p.run s).bind fun b => finish b (resume expr .w b)

/-- The first and second occurrences are indexed by false and true. Plugging
a substitution runs the two programs with the intervening assignment. -/
def pair : Fragment Unit Unit Empty Empty Var Bool Unit Bool (Mem → Option Mem) where
  first := false
  element _ _ := ⟨(), expr, spec⟩
  constraints _ _ := True
  plug sub s := ((sub false).run s).bind fun a => match a.mode with
    | some _ => none
    | none => second (sub true) (save a)

/-- v := E, q := x, w := E with the same eager OR in both positions. -/
def source : Mem → Option Mem := pair.plug (fun _ => consume)

/-- Definition 10(7) requires the same code here. Renaming is identity. -/
theorem legalPair :
    Legal (fun _ _ => true) pair () (fun _ _ => id) (fun _ => consume) source :=
  ⟨fun _ => trivial, rfl, fun _ => legal, fun _ _ _ => rfl⟩

/-- Execute the concrete expression once at the remaining occurrence. -/
@[expose] def remaining : Mem → Option Mem := second consume

/-- Initially x is true and all three observations are false. -/
@[expose] def initial (l : Var) : Bool := decide (l = .x)

/-- Only the first assignment sees true. -/
@[expose] def final (l : Var) : Bool := decide (l = .v)

theorem original : source initial = some final := by
  change some _ = some _
  apply congrArg some
  funext l
  cases l <;> rfl

/-- Figure 3 has just one possible abrupt completion. -/
abbrev tests := order (B := Empty) (C := Empty) expr [] []

/-- The first generated exit. -/
abbrev gen (z : Symbols spec) := generate spec z tests

/-- The path includes normal completion of the first occurrence. -/
def first (z : Symbols spec) (s : Mem) : Prop :=
  guards spec z tests s ∧ (gen z s).mode = none

/-- Two applications of Figure 3. Even the initial state is left arbitrary. -/
def translated (z₁ z₂ : Symbols spec) (s t : Mem) : Prop :=
  first z₁ s ∧ premise expr .w spec tests (fun _ => True) finish z₂ (save (gen z₁ s)) t

/-- Reusing just the result symbol already makes this final state impossible.
The updates, flags and exception symbols may even be chosen independently. -/
theorem postCollision (z₁ z₂ : Symbols spec) (same : z₁.result = z₂.result) (s : Mem) :
    ¬translated z₁ z₂ s final := by
  rintro ⟨⟨_, normal⟩, _, _, out⟩
  let a := gen z₁ s
  let b := gen z₂ (save a)
  change finish b (resume expr .w b) = some final at out
  unfold finish at out
  cases hb : b.mode <;> rw [hb] at out
  · have eq := Option.some.inj out
    change a.mode = none at normal
    have atX : b.mem .x = false := by
      have h := congrFun eq Var.x
      simpa [resume, expr, hb, applyPatch, write, final] using h
    have priorX : a.mem .x = false := by
      have h := congrFun eq Var.q
      have keep : b.mem .q = save a .q := generateFrame spec z₂ tests _ rfl
      simpa [resume, expr, hb, applyPatch, write, final, keep, save, normal] using h
    have equal : value spec.reads a.mem = value spec.reads b.mem := by
      apply agree_iff.mp
      intro l hl
      cases l <;> first | exact priorX.trans atX.symm | contradiction
    have one : a.result = true := by
      have h := congrFun eq Var.v
      have keep : b.mem .v = save a .v := generateFrame spec z₂ tests _ rfl
      simpa [resume, expr, hb, applyPatch, write, final, keep, save, normal] using h
    have two : b.result = false := by
      have h := congrFun eq Var.w
      simpa [resume, expr, hb, applyPatch, write, final] using h
    have collision : a.result = b.result := by
      change z₁.result (value spec.reads a.mem) = z₂.result (value spec.reads b.mem)
      rw [same, equal]
    exact Bool.false_ne_true (two.symm.trans (collision.symm.trans one))
  · contradiction

/-- An admissible first interpretation producing exactly the first concrete exit. -/
@[expose] def prior : Symbols spec where
  marked := false
  marking _ := rfl
  flags _ _ := false
  update := fill (fun _ => false)
  legal := fillLegal _
  exception _ := none
  result _ := true

theorem firstMatches : first prior initial ∧ consume.run initial = some (gen prior initial) := by
  refine ⟨⟨⟨?_, ?_, ?_, trivial⟩, rfl⟩, ?_⟩
  · intro i _
    exact ⟨fun h => by contradiction, fun h => by contradiction⟩
  · intro i j _ _ h
    contradiction
  · intro h
    contradiction
  · have eq : applyPatch (write .x false) initial = (gen prior initial).mem := by
      funext l
      cases l <;> rfl
    change some (EndState.mk none _ true none) = some _
    rw [eq]
    rfl

/-- A residual input to Definition 4 with the first application still in the store. -/
def pending : SES Unit (Symbols spec) Mem where
  names _ := True
  path k := first (k ⟨(), trivial⟩)
  store k s := save (gen (k ⟨(), trivial⟩) s)
  pc _ := remaining

theorem earlierRun : concrK pending (fun _ => prior) initial final := by
  refine ⟨firstMatches.1, ?_⟩
  have h := original
  simp only [source, pair] at h
  rw [firstMatches.2] at h
  exact h

/-- A necessary instance of Theorem 3. Only the repeated result function must
be inherited from the old vocabulary. Auxiliary registers are projected away. -/
def ExhaustiveHere : Prop :=
  ∀ s t, concrK pending (fun _ => prior) s t →
    ∃ k z u, Extends pending (fun _ => prior) k ∧ z.result = (k ()).result ∧
      translated (k ()) z u t

/-- Both occurrences use the same legal implementation in the original program.
The obstruction survives arbitrary choices of initial state and fresh symbols. -/
theorem theoremThreeReuse : ¬ExhaustiveHere := by
  intro h
  obtain ⟨k, z, u, _, binding, out⟩ := h _ _ earlierRun
  exact postCollision _ _ binding.symm u out

end RepeatedExpression

end Papers.schematic_program_proofs_with_abstract_execution
