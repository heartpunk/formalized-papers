import Lean
import Papers.katamaran.Main

open Papers.katamaran

#print axioms Rounds.generic_spec
#print axioms Rounds.round_spec
#print axioms Rounds.generated
#print axioms Rounds.valid_iff
#print axioms Rounds.shallow
#print axioms Rounds.schedule_iff
#print axioms Rounds.schedule_shallow
#print axioms Rounds.opposing
#print axioms Rounds.all_verified
#print axioms Rounds.adequate
#print axioms Rounds.returns
#print axioms Staged.verified
#print axioms Staged.schedule
#print axioms Staged.opposing
#print axioms Staged.assumed
#print axioms Staged.rejects_iff
#print axioms Staged.refine
#print axioms LinkedLists.Foreign.allocates
#print axioms LinkedLists.Foreign.progress
#print axioms LinkedLists.Foreign.invalid
#print axioms LinkedLists.Foreign.read_iff
#print axioms LinkedLists.Foreign.write_iff
#print axioms LinkedLists.length_contract
#print axioms LinkedLists.Length.unique
#print axioms LinkedLists.copy_contract
#print axioms LinkedLists.Copy.unique
#print axioms LinkedLists.loop_contract
#print axioms LinkedLists.reverse_contract
#print axioms LinkedLists.ReverseLoop.unique
#print axioms shallow_sound
#print axioms vc_sound
#print axioms symbolic_sound
#print axioms adequacy_pure
#print axioms adequacy_closed
#print axioms Printed.impossible
#print axioms Pointwise.defer_ok
#print axioms Artifact.spec_iff
#print axioms Tree.postprocess_sat
#print axioms Tree.empty_polarities
#print axioms SumMaxLen.arithmetic
#print axioms SumMaxLen.symbolic_of_reduced
#print axioms LinkedLists.append_contract
#print axioms MinimalCaps.store_safe
#print axioms assign_discard
#print axioms Surface.branch_wp
#print axioms LinkedLists.missing_open_cons_symbolic
#print axioms SumMaxLen.summaxlen_adequacy
#print axioms MinimalCaps.alias_example
#print axioms postprocessed_adequacy
#print axioms AppendVC.append_total
#print axioms AppendVC.verified
#print axioms AppendVC.length_total
#print axioms AppendVC.copy_total
#print axioms AppendVC.reverseLoop_total
#print axioms AppendVC.reverse_total
#print axioms AppendVC.length_return
#print axioms AppendVC.copy_return
#print axioms AppendVC.reverseLoop_return
#print axioms AppendVC.reverse_return
#print axioms ListSolver.correct
#print axioms ListSolver.residual_iff
#print axioms Tree.closed_prune
#print axioms reflect_sound
#print axioms defer_pending
#print axioms AppendVC.foreign_valid
#print axioms AppendVC.broken_symbolic
#print axioms AppendVC.pointer_cases
#print axioms AppendVC.append_output
#print axioms AppendVC.helper_output
#print axioms Deferred.defer_iff
#print axioms BooleanSolver.artifact
#print axioms BooleanSolver.eliminates
#print axioms BooleanSolver.fork
#print axioms BooleanSolver.generated
#print axioms BooleanSolver.generated_valid
#print axioms MinimalCaps.StoreVC.alias_run
#print axioms MinimalCaps.StoreVC.missing_move
#print axioms BooleanSolver.pruned
#print axioms MinimalCaps.StoreVC.symbolic
#print axioms MinimalCaps.StoreVC.via_generator

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.katamaran |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No Katamaran declarations found"
  logInfo m!"Checked axioms of {count} declarations."
