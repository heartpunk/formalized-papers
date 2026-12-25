import Lean
import Papers.next_700_memory_models.Main

open Papers.next_700_memory_models

#print axioms Obstructions.ox_false
#print axioms Obstructions.linear_not_ux
#print axioms Obstructions.stuck
#print axioms Obstructions.any_post
#print axioms Objects.broken
#print axioms Objects.new_delete
#print axioms Objects.after_delete
#print axioms Objects.unknown_delete
#print axioms Supported.missing_abort
#print axioms Supported.instance_checks
#print axioms Supported.direct
#print axioms Supported.ox_wf
#print axioms Supported.ux
#print axioms Supported.bi_sound
#print axioms Supported.call
#print axioms Supported.repaired
#print axioms Supported.verified_load
#print axioms Supported.guarded_difference
#print axioms Supported.rejects
#print axioms Supported.ex_gap
#print axioms Supported.predicate_aborts
#print axioms Supported.call_entry
#print axioms Supported.top_stuck
#print axioms Supported.rejected
#print axioms consume_ox
#print axioms consume_ux
#print axioms produce_ox
#print axioms produce_ux
#print axioms Printed.store_conventions
#print axioms Printed.counterexample
#print axioms eval_frame_ux
#print axioms bi_of_ux
#print axioms verify_ox
#print axioms extend_verified
#print axioms Simulation.transport_sl
#print axioms Simulation.transport_isl
#print axioms Linear.frame_ox
#print axioms Linear.frame_ux
#print axioms Linear.lookup_ox
#print axioms Linear.lookup_ux
#print axioms Linear.take_ux
#print axioms Linear.give_ox
#print axioms Linear.give_ux
#print axioms Linear.hidden_predicate
#print axioms Linear.branch_coverage
#print axioms Linear.forgetting_guard
#print axioms Linear.no_negative_frame
#print axioms Fractional.permissions
#print axioms Fractional.residual_value
#print axioms BlockHeap.join_wf
#print axioms Figure4.compose
#print axioms Figure4.conflict
#print axioms Figure4.different
#print axioms Objects.after_delete
#print axioms CHERI.full_region
#print axioms CHERI.store_wf
#print axioms CHERI.write_tag
#print axioms Fractional.FVF.produce_chunk_ox
#print axioms Fractional.FVF.consume_chunk_ox
#print axioms consume_produce

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.next_700_memory_models |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No Next700 declarations found"
  logInfo m!"Checked axioms of {count} declarations."
