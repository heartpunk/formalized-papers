import Lean
import Papers.symbolic_execution_formally_explained.Unbounded
import Papers.symbolic_execution_formally_explained.ArrayExecution
import Papers.symbolic_execution_formally_explained.ReceiverCheck
import Papers.symbolic_execution_formally_explained.Forward
import Papers.symbolic_execution_formally_explained.Calculate
import Papers.symbolic_execution_formally_explained.FieldAllocation
import Papers.symbolic_execution_formally_explained.AllocationExample
import Papers.symbolic_execution_formally_explained.Distribution
import Papers.symbolic_execution_formally_explained.FieldArrays
import Papers.symbolic_execution_formally_explained.Functionality
import Papers.symbolic_execution_formally_explained.RecursionExample

open Papers.symbolic_execution_formally_explained

#print axioms Heap.Forward.call_order
#print axioms Heap.Forward.generated_prefix
#print axioms Heap.ArrayPass.checked
#print axioms Heap.ArrayPass.normalizeEq_eval
#print axioms Heap.ArrayPass.recover_extends
#print axioms Heap.ArrayPass.recover_eliminated
#print axioms Heap.ArrayPass.recover_checked
#print axioms Heap.ArrayPass.recover_typed
#print axioms Heap.ArrayPass.recovered_alias
#print axioms Heap.ArrayPass.receiver_gap
#print axioms Heap.ArrayPass.alias_failure
#print axioms Heap.ArrayPass.resume
#print axioms Heap.ArrayPass.create_read
#print axioms Heap.ArrayPass.printed_fault
#print axioms Heap.Forward.generated
#print axioms Heap.ArrayPass.arrays_eq
#print axioms Heap.ArrayPass.fresh_read_eq
#print axioms Heap.ArrayPass.eliminated
#print axioms Heap.ArrayPass.separation
#print axioms Heap.Forward.eliminated
#print axioms Heap.Forward.exact_path
#print axioms Heap.Forward.checked
#print axioms Heap.ReceiverCheck.correct
#print axioms eval_after
#print axioms assignment
#print axioms Basic.correctness
#print axioms Basic.completeness
#print axioms Basic.postcondition
#print axioms Unbounded.store
#print axioms Unbounded.correctness
#print axioms Unbounded.completeness
#print axioms Basic.Witness.concrete_loop
#print axioms Arrays.bases_agree
#print axioms Arrays.two_writes
#print axioms Recursion.substitution_scope
#print axioms Recursion.main_counterexample
#print axioms Recursion.path_scope
#print axioms Recursion.substitution
#print axioms Recursion.assignment
#print axioms Recursion.correctness
#print axioms Recursion.completeness
#print axioms Recursion.Witness.nested_calls
#print axioms Heap.substituteNew_iff
#print axioms Heap.calculate_iff
#print axioms Heap.calculated_checked
#print axioms Heap.calculate_none
#print axioms Heap.selectField_eval
#print axioms Heap.select_created
#print axioms Heap.delta_iff
#print axioms Heap.eval_subst
#print axioms Heap.eval_new
#print axioms Heap.Path.functional
#print axioms Heap.read_ite_iff
#print axioms Heap.strict_distribution
#print axioms Heap.path_of_execution
#print axioms Heap.printed_iff
#print axioms Heap.printed_of_defined
#print axioms Heap.missing_premise
#print axioms Heap.faultTrace_generated
#print axioms Heap.OneClass.fault_prefix
#print axioms Heap.allocation_counterexample
#print axioms Heap.discard_iff
#print axioms Heap.checked_iff
#print axioms Heap.checked_rejects
#print axioms Heap.live_receiver
#print axioms Heap.field_write
#print axioms Heap.fresh_read
#print axioms Heap.createField_correct
#print axioms Heap.OneClass.sorted
#print axioms Heap.OneClass.checked_of_typed
#print axioms Heap.FieldAllocation.scalar_receiver
#print axioms Heap.FieldAllocation.generated
#print axioms Heap.FieldAllocation.prefixes
#print axioms Heap.FieldAllocation.distributed_equality
#print axioms Heap.FieldAllocation.no_path
#print axioms Heap.FieldAllocation.distributed_failure
#print axioms Heap.FieldAllocation.guard_blocks_fault

-- Inspect all imported paper modules, including their private helpers.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.symbolic_execution_formally_explained |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No FAC 2021 declarations found"
  logInfo m!"Checked axioms of {count} declarations."
