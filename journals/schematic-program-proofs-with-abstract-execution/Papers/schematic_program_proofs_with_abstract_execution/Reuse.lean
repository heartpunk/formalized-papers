module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


public import Papers.schematic_program_proofs_with_abstract_execution.Countermodels
public import Papers.schematic_program_proofs_with_abstract_execution.Execution

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Reuse

open Counter

/-- The same normal statement or expression occurs after an update with its
identifier. This contract places no restriction on the new value of x. -/
def spec : Spec :=
  normal (fun l => decide (l = .x)) (fun _ => false) (fun _ => True)

/-- The old vocabulary has one abstract update symbol with this fixed type. -/
abbrev Update := Family 1 1 Cell Bool (Arguments spec)

/-- Its old interpretation always writes false. -/
def prior : Env Unit Update := fun _ => fill (fun _ => false)

/-- Evaluate the earlier occurrence in the symbolic store. -/
def previous (u : Update) : Mem → Mem :=
  evaluate u (fun _ => ⟨spec.frame, false⟩) (fun _ => value spec.reads)

/-- After instantiating the *remaining* program, the prior application is still
in the store. Its identifier therefore occurs in the input of Definition 4. -/
def pending (k : Form) (p : Program Empty Empty Cell Bool) : SES Unit Update Mem where
  names _ := True
  path _ _ := True
  store env := previous (env ⟨(), trivial⟩)
  pc _ s := (p.run s).bind fun t => context t (resume k .dest t)

/-- Both values of x are obtained by actual legal implementations of the same
contract. The first implements the previous update on its frame. -/
theorem alternatives (k : Form) :
    Interprets (prior ()) ∧
    Represents allLive k spec (concrete [.x] (previous (prior ()))) ∧
    Represents allLive k spec (concrete [.x] setX) := by
  refine ⟨fillLegal _, ?_, ?_⟩
  · apply instanceOfNormal
    · intro s l _ h
      cases l <;> first | rfl | contradiction
    · intro s t _ l h
      cases l <;> first | rfl | contradiction
    · exact fun _ => trivial
  · apply instanceOfNormal
    · intro s l _ h
      cases l <;> first | rfl | contradiction
    · intro s t _ l h
      cases l <;> first | rfl | contradiction
    · exact fun _ => trivial

/-- The one-step exhaustiveness question for a residual occurrence.
The old symbol must keep its interpretation while the new symbols for modes
and payloads may be chosen freely. This quantifies only over instances of the
remaining program, without a separate relation to a preceding source term. -/
def StepCovers (k : Form) : Prop :=
  ∀ p s t, Represents allLive k spec p → concrK (pending k p) prior s t →
    ∃ ext, ∃ z : Symbols spec, ∃ u, Extends (pending k p) prior ext ∧ z.update = ext () ∧
      premise k .dest spec (tests k) (fun _ => True) context z (previous (ext ()) u) t

/-- Reusing the update prevents matching the legal residual write of true.
No initial-state choice or extension of the other symbols changes that bit. -/
theorem localGap (k : Form) : ¬StepCovers k := by
  let p := concrete [.x] setX
  let final := resume k .dest (⟨none, setX (previous (prior ()) zero), true, none⟩ : Exit)
  have input : concrK (pending k p) prior zero final := ⟨trivial, rfl⟩
  intro claim
  obtain ⟨ext, z, u, keep, binding, _, _, result⟩ :=
    claim p zero final (alternatives k).2.2 input
  have fixed : z.update = prior () := binding.trans (keep () trivial).symm
  let now := generate spec z (tests k) (previous (ext ()) u)
  have stuck : now.mem .x = false := by
    unfold now generate
    dsimp only
    rw [fixed]
    rfl
  change context now (resume k .dest now) = some final at result
  unfold context at result
  cases h : now.mode <;> rw [h] at result
  · have disagree := congrFun (Option.some.inj result) Cell.x
    unfold final at disagree
    rw [untouched, untouched, stuck] at disagree
    exact Bool.false_ne_true disagree
  · contradiction

/-- The two implementations used to separate the residual semantics cannot
be the very same implementation at both original occurrences. -/
theorem incompatibleHistory :
    concrete [.x] (previous (prior ())) ≠ concrete [.x] setX := by
  intro eq
  have bad := congrArg (fun p => p.run zero) eq
  exact Bool.false_ne_true (congrArg (fun x => x.mem Cell.x) (Option.some.inj bad))

end Reuse

end Papers.schematic_program_proofs_with_abstract_execution
