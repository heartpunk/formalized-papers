module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

/-- A mathematical set, by its membership predicate. Like the ensembles in ICTAC
and TCS, this has no finiteness or decidability condition. In particular the possible
substitutions of a schematic program are usually infinite. -/
def Ensemble (A : Type) := A → Prop

instance {A : Type} : Membership A (Ensemble A) := ⟨fun s a => s a⟩

/-- A singleton as a set of states. -/
def single {A : Type} (a : A) : Ensemble A := fun b => b = a

theorem mem_iff {A : Type} {s : Ensemble A} {a : A} : a ∈ s ↔ s a := Iff.rfl

theorem single_iff {A : Type} {a b : A} : b ∈ single a ↔ b = a := Iff.rfl

end Papers.schematic_program_proofs_with_abstract_execution
