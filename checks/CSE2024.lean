import Lean
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Boundaries
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.PlanCases
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.PlannedCases
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Recorded
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.MixedExample
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.UniformExample
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.StoreFrame
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.EndToEnd
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Examples
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.FoldWitness
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.RepairWitness
import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.ReturnExample

open Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning

#print axioms CSE.Uniform.synthesis_all
#print axioms CSE.Uniform.Example.generated
#print axioms CSE.Uniform.Example.printed_gap
#print axioms CSE.Frame.run_small
#print axioms CSE.StoreFrame.gap
#print axioms CSE.StoreFrame.ox
#print axioms CSE.StoreFrame.ux
#print axioms CSE.StoreFrame.Covered.safe
#print axioms CSE.StoreFrame.ux_of_covered
#print axioms CSE.Mixed.ox_iff
#print axioms CSE.Mixed.ux_iff
#print axioms CSE.Mixed.call_ox
#print axioms CSE.Mixed.call_ux
#print axioms CSE.Mixed.engine
#print axioms CSE.Mixed.Example.gap
#print axioms CSE.Synthesis.Recorded.trace_iff
#print axioms CSE.Synthesis.Recorded.synthesis
#print axioms CSE.Synthesis.Recorded.distinction
#print axioms CSE.Synthesis.Recorded.lookup_retry
#print axioms CSE.Planner.plans_iff
#print axioms CSE.Planner.first_eq
#print axioms CSE.Planner.execute_contract
#print axioms CSE.Planner.folded
#print axioms CSE.Planner.spec_plans
#print axioms CSE.Planner.Demo.example4
#print axioms CSE.Planner.Demo.duplicate
#print axioms CSE.Planner.firstFresh_valid
#print axioms CSE.Planner.firstFresh_of_compile
#print axioms CSE.Planner.firstFresh_none
#print axioms CSE.Planner.Demo.retry_cell
#print axioms CSE.Planner.Demo.replay
#print axioms CSE.PlanSearch.sound
#print axioms CSE.PlanSearch.complete
#print axioms CSE.PlanSearch.abort_iff
#print axioms CSE.PlanSearch.contract
#print axioms CSE.PlanSearch.selected
#print axioms CSE.PlanSearch.exhausted
#print axioms CSE.PlanSearch.ux_first
#print axioms CSE.PlanSearch.fold_sound
#print axioms CSE.PlanSearch.Cases.fold_gap
#print axioms CSE.PlanSearch.Cases.cut_or_retry
#print axioms CSE.PlanSearch.Cases.mixed
#print axioms CSE.PlanSearch.collect_eq
#print axioms CSE.PlanSearch.Cases.mixed_outcomes
#print axioms CSE.PlanSearch.Cases.Diagram.diagram
#print axioms Core.theorem1_appendix
#print axioms Core.mutation_appendix
#print axioms Core.theorem1_repaired
#print axioms Core.compile_correct
#print axioms Core.asPath_iff
#print axioms Core.represent
#print axioms Core.lookup_iff
#print axioms Core.theorem3_hidden
#print axioms Core.theorem3_exposed
#print axioms CSE.call_ox
#print axioms CSE.call_ux
#print axioms CSE.FoldExample.theorem3_fold_gap
#print axioms CSE.FoldExample.printed_ox_fails
#print axioms CSE.FoldExample.printed_ux_fails
#print axioms CSE.Full.theorem3_ox
#print axioms CSE.Full.theorem3_ux
#print axioms CSE.theorem6_consume
#print axioms CSE.theorem6_produce
#print axioms CSE.theorem7
#print axioms CSE.RepairExample.theorem7_constrained_fix
#print axioms CSE.biab_semantic
#print axioms CSE.concrete_frame
#print axioms Core.testing_appendix
#print axioms Core.testing_repaired
#print axioms CSE.Verify.verifyOX_sound
#print axioms CSE.Verify.ReturnExample.return_gap
#print axioms CSE.Verify.ReturnExample.synthesis_gap
#print axioms CSE.Verify.extend_context
#print axioms CSE.Synthesis.theorem8
#print axioms CSE.Synthesis.full_synthesis
#print axioms CSE.Examples.Call.example2
#print axioms CSE.Examples.Plan.two_orders

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No CSE2024 declarations found"
  logInfo m!"Checked axioms of {count} declarations."

#print axioms CSE.erase_iff
#print axioms CSE.RepairExample.full_gap
#print axioms CSE.FoldExample.disjoint_cases
#print axioms CSE.Boundaries.mutation_outcomes
#print axioms CSE.Boundaries.mutation_ux
#print axioms CSE.Boundaries.generated
#print axioms CSE.Boundaries.support_gap
#print axioms CSE.RepairExample.retry_wf
#print axioms CSE.FoldExample.actual_arg
#print axioms CSE.Synthesis.blocks_plain
