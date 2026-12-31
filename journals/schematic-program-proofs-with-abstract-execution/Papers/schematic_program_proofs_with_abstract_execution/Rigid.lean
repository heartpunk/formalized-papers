module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Heap

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Rigid

open Heap

variable {L V A : Type} {n m : Nat}

/-- Strengthen the interpretation by constructing the written patch solely
from the frame and the evaluated arguments. -/
@[expose] def fromArguments (p : (Fin n → Slot L) → (Fin m → A) → Patch L V) :
    Family n m L V A := fun fr a s => applyPatch (p fr a) s

/-- Figure 5 applyOnRigid9 in the sequential-to-parallel context of p. 6.
For this construction, moving the update into the arguments is sound. -/
theorem applyOnRigidNine (p : (Fin n → Slot L) → (Fin m → A) → Patch L V)
    (fr : Fin n → Slot L) (args : Fin m → Store L V → A) (w : Patch L V) (s : Store L V) :
    evaluate (fromArguments p) fr args (applyPatch w s) =
      applyPatch (par w (p fr (fun i => (args i ∘ applyPatch w) s))) s :=
  (seqToPar s w (fun t => p fr (fun i => args i t))).symm

/-- A nontrivial instance where the construction also satisfies Definition 12. -/
theorem fillInstance [DecidableEq L] (f : (Fin m → A) → V) :
    let p := fun (fr : Fin 1 → Slot L) a l =>
      if (fr 0).region l then some (f a) else none
    Interprets (fromArguments p) := by
  have eq : fromArguments (fun (fr : Fin 1 → Slot L) a l =>
      if (fr 0).region l then some (f a) else none) = fill f := by
    funext fr a s l
    cases h : (fr 0).region l <;> simp [fromArguments, applyPatch, fill, anon, h]
  dsimp only
  rw [eq]
  exact fillLegal f

/-- On a two-cell domain, negate each old bit on a full frame. On every
smaller frame write the constant false at all framed locations. -/
@[expose] def negateFull : Family 1 0 Bool Bool Unit :=
  fun fr _ s => anon s (fr 0).region (fun l => both (fr 0).region && !s l)

/-- Full masks can always use the identity bijection. A copied bit is then
the old bit at the very same location. All smaller masks use constant writes. -/
theorem legal : Interprets negateFull := by
  constructor
  · intro fr a s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false => exact .inr (by simp [negateFull, anon, h])
  · rintro fr gr a s i _ ⟨b⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    cases h : both (fr 0).region with
    | false =>
      have small : both (gr 0).region = false := by
        cases g : both (gr 0).region with
        | false => rfl
        | true =>
          have inv : Pairing (gr 0).region (fr 0).region := ⟨b.back, b.to, b.right, b.left⟩
          exact False.elim (Bool.false_ne_true (h.symm.trans (transportFull inv g)))
      refine ⟨⟨b, ?_⟩, fun _ _ => ⟨b, ?_⟩⟩ <;> intro l <;>
        simp [negateFull, anon, l.property, (b.to l).property, h, small]
    | true =>
      have all₁ : ∀ l, (fr 0).region l = true := by
        rintro (_ | _)
        · exact ((Bool.and_eq_true _ _).mp h).1
        · exact ((Bool.and_eq_true _ _).mp h).2
      have g := transportFull b h
      have all₂ : ∀ l, (gr 0).region l = true := by
        rintro (_ | _)
        · exact ((Bool.and_eq_true _ _).mp g).1
        · exact ((Bool.and_eq_true _ _).mp g).2
      let same : Pairing (fr 0).region (gr 0).region :=
        ⟨fun l => ⟨l.val, all₂ _⟩, fun l => ⟨l.val, all₁ _⟩, fun _ => rfl, fun _ => rfl⟩
      refine ⟨⟨same, ?_⟩, fun _ _ => ⟨same, ?_⟩⟩ <;> intro l <;>
        simp [negateFull, anon, same, all₁, all₂, h, g, applyPatch, write]

/-- All cells are certainly written in the application below. -/
@[expose] def full : Fin 1 → Slot Bool := fun _ => ⟨fun _ => true, true⟩

/-- The patch denotation at the single full marked slot. -/
@[expose] def action (args : Fin 0 → Store Bool Bool → Unit) (s : Store Bool Bool) :
    Patch Bool Bool := fun l => some (evaluate negateFull full args s l)

theorem actionExact (args : Fin 0 → Store Bool Bool → Unit) (s : Store Bool Bool) :
    applyPatch (action args s) s = evaluate negateFull full args s ∧
      Writes (action args s) (full 0).region :=
  ⟨rfl, fun _ _ => ⟨_, rfl⟩⟩

/-- Definition 12 alone does not justify the replacement. The sequential
result at the first cell is false. Pushing into the empty tuple yields true. -/
theorem rigidNineFails :
    let w := write false true
    let s := fun _ : Bool => false
    let args : Fin 0 → Store Bool Bool → Unit := Fin.elim0
    let lhs := applyPatch (par w (action args (applyPatch w s))) s
    let rhs := applyPatch (par w (action (fun i => args i ∘ applyPatch w) s)) s
    Interprets negateFull ∧ lhs = evaluate negateFull full args (applyPatch w s) ∧
      lhs false = false ∧ rhs false = true ∧ lhs ≠ rhs := by
  refine ⟨legal, ?_, rfl, rfl, fun h => Bool.false_ne_true (congrFun h false)⟩
  exact (seqToPar _ _ _).trans (actionExact _ _).1

end Rigid

end Papers.schematic_program_proofs_with_abstract_execution
