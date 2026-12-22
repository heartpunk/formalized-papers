module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Composition
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Frame
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Internalization

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Synthesis

open Core

/-- Erase proof annotations while keeping the order of the bi-abductive program. -/
@[expose] def plain : Tree Full.Command → Cmd
  | .leaf c => Full.erase c
  | .seq a b => .seq (plain a) (plain b)

variable {E : Full.Engine} {c : Tree Full.Command} {f : Impl} {q : Spec}
  {g : Candidate} {fix : Repair} {names : Names} {xs : List Nat}

/-- Annotate the leaves after §7 has split all top-level sequences via tree.
Biab.base thus applies separately to the body atoms and return assignment. -/
@[expose] def blocks : Tree Cmd → Tree Full.Command
  | .leaf a => .leaf (.inlineBlock a)
  | .seq a b => .seq (blocks a) (blocks b)

/-- Splitting and annotating the sequence does not change the source program. -/
theorem blocks_plain (c : Cmd) : plain (blocks (tree c)) = c := by
  induction c <;> simp_all [tree, blocks, plain, Full.erase]

/-- A run reconstructed by bi-abduction executes the erased source command. -/
theorem plain_run {s t : State} {o : Outcome} (r : RunTree (Full.concrete E) c s o t) :
    Run .repaired E.γ (plain c) s o t := by
  induction r with
  | base a => exact a
  | next _ _ a b => exact .next a b
  | stop _ h a => exact .stop h a

/-- The symbolic inputs of §8.3 step 1 are well formed, even when there are
no formal parameters. The valuation filling every logical name with null suffices. -/
theorem seed_wf (f : Verify.Function) (q : Spec) : (Verify.seed f q).wf := by
  have boundAll : bound (fun _ => some .null) (Verify.names q) := fun _ _ => ⟨_, rfl⟩
  obtain ⟨ε, h, _⟩ := Verify.seed_model boundAll f opaquePreds
  exact ⟨⟨ε, h.1⟩, fun _ _ => ⟨⟨_, rfl⟩, empty, rfl⟩⟩

/-- Theorem 8 with the composed engine, the actual §6 production rules, the
§7 retry semantics and the proved concrete frame property. The annotations
must erase to the function body followed by its return assignment. The last
conjunct gives the Appendix D.1 reading when that expression is defined. -/
theorem full_synthesis (ctx : Full.Valid E .ux) (production : E.ops.prod = Produce)
    (source : plain c = program f) (support : Supported g.anti xs)
    (generated : synthesise E.ops (Full.admitted E) fix names c
      (Verify.body .repaired E.γ f) q g) :
    final g.outcome ∧ g.valid E.d q (Verify.body .repaired E.γ f) xs ∧
      (Safe E.d .repaired E.γ f q g → Internal E.d .repaired E.γ f q g xs) := by
  have laws : SeedLaws E.d E.ops (Verify.body .repaired E.γ f) q := by
    unfold SeedLaws
    rw [production]
    exact theorem6_produce (seed_wf _ _)
  have body : ∀ s o t, RunTree (Full.concrete E) c s o t →
      (Verify.body .repaired E.γ f).run s o t := by
    intro s o t run
    have step := plain_run run
    rw [source] at step
    exact step
  obtain ⟨done, valid⟩ := theorem8 laws (Full.under ctx) (frame_of_erase Full.erase E.γ)
    body support generated
  exact ⟨done, valid, fun safe => internalize safe done valid⟩

/-- Check strict exactness throughout a bi-abductive program. -/
@[expose] def exactTree (d : Preds) : Tree Full.Command → Prop
  | .leaf a => Full.Printed.ExactFolds d a
  | .seq a b => exactTree d a ∧ exactTree d b

/-- Theorem 8 obligation without filtering the generated paths through Ready. -/
@[expose] def PrintedSynthesis : Prop :=
  Full.Printed.Valid E .ux → E.ops.prod = Produce → exactTree E.d c →
    plain c = program f → Supported g.anti xs →
    synthesise E.ops (Full.Printed.Exec E .ux) fix names c (Verify.body .printed E.γ f) q g →
      final g.outcome ∧ Internal E.d .printed E.γ f q g xs

end Synthesis

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
