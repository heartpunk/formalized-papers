module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Sets

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Modal

variable {S : Type}

/-- Page 45, the first tested choice. Both branches execute a first. -/
def original (q : S → Prop) (a b c : S → S → Prop) (s v : S) : Prop :=
  (q s ∧ ∃ u, a s u ∧ b u v) ∨ (¬q s ∧ ∃ u, a s u ∧ c u v)

/-- After factoring out the common prefix, the test sees the intermediate state. -/
def factored (q : S → Prop) (a b c : S → S → Prop) (s v : S) : Prop :=
  ∃ u, a s u ∧ ((q u ∧ b u v) ∨ (¬q u ∧ c u v))

/-- Partial-correctness modality over a possibly nondeterministic relation. -/
def box (r : S → S → Prop) (post : S → Prop) (s : S) : Prop :=
  ∀ t, r s t → post t

/-- Stability suffices for arbitrary postconditions and arbitrary relations. -/
theorem common (q : S → Prop) (a b c : S → S → Prop)
    (stable : ∀ s u, a s u → (q s ↔ q u)) (post : S → Prop) (s : S) :
    box (original q a b c) post s ↔ box (factored q a b c) post s := by
  constructor
  · rintro h v ⟨u, hu, yes | no⟩
    · exact h v (.inl ⟨(stable _ _ hu).mpr yes.1, u, hu, yes.2⟩)
    · exact h v (.inr ⟨fun atS => no.1 ((stable _ _ hu).mp atS), u, hu, no.2⟩)
  · rintro h v (⟨yes, u, hu, hv⟩ | ⟨no, u, hu, hv⟩)
    · exact h v ⟨u, hu, .inl ⟨(stable _ _ hu).mp yes, hv⟩⟩
    · exact h v ⟨u, hu, .inr ⟨fun atU => no ((stable _ _ hu).mpr atU), hv⟩⟩

/-- Conversely, validity for all continuations and predicates forces stability.
The distinguishing branch is a test for reaching a particular post-prefix state. -/
theorem uniform (q : S → Prop) (a : S → S → Prop) :
    (∀ b c post s, box (original q a b c) post s ↔ box (factored q a b c) post s) ↔
      ∀ s u, a s u → (q s ↔ q u) := by
  refine ⟨?_, fun stable b c => common q a b c stable⟩
  intro equivalent s u step
  let b := fun x y => x = u ∧ y = u
  let c := fun _ _ : S => False
  constructor
  · intro yes
    apply (equivalent b c (fun _ => q u) s).mpr _ u (.inl ⟨yes, u, step, rfl, rfl⟩)
    rintro _ ⟨v, _, ⟨hq, hv, _⟩ | ⟨_, impossible⟩⟩
    · exact hv ▸ hq
    · exact False.elim impossible
  · intro yes
    apply (equivalent b c (fun _ => q s) s).mp _ u ⟨u, step, .inl ⟨yes, rfl, rfl⟩⟩
    rintro _ (⟨hq, _⟩ | ⟨_, _, _, impossible⟩)
    · exact hq
    · exact False.elim impossible

/-- A nullary rigid condition is stable. Arbitrary state-dependent substitutions
are a different claim, illustrated here by a Boolean assignment. -/
theorem clash :
    let q := fun s : Bool => s = true
    let a := fun _ t : Bool => t = true
    ¬∀ b c post s, box (original q a b c) post s ↔ box (factored q a b c) post s :=
  fun h => Bool.false_ne_true (((uniform _ _).mp h false true rfl).mpr rfl)

end Modal

end Papers.schematic_program_proofs_with_abstract_execution
