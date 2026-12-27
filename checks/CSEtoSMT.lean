import Lean
import Papers.arxiv_2611_28916.Main

open Papers.arxiv_2611_28916

#print axioms Front.UX.ghost
#print axioms Front.UX.sound
#print axioms Front.UX.certify
#print axioms Front.UX.Boundary.crossed
#print axioms Check.ux_checked
#print axioms Check.Fresh.ux_valid
#print axioms Check.Fresh.ux_path
#print axioms Check.Fresh.ux_step
#print axioms Check.Fresh.ux_view
#print axioms Check.Fresh.ux_sat
#print axioms Check.Fresh.ux_client
#print axioms Check.Fresh.ux_generated
#print axioms Check.Replay.replay
#print axioms Check.Replay.checked
#print axioms Check.Replay.realize
#print axioms Check.NextCell.generated
#print axioms Check.NextCell.closed
#print axioms Check.NextCell.reachable
#print axioms Check.NextCell.no_unconditional_match
#print axioms Check.Plan.fits
#print axioms Check.Plan.fold
#print axioms Check.Plan.restore
#print axioms Check.Plan.discharge
#print axioms Check.SelectCell.choice_iff
#print axioms Check.SelectCell.remove
#print axioms Check.SelectCell.absent
#print axioms Check.SelectCell.query
#print axioms Check.Search.sound
#print axioms Check.Search.complete
#print axioms Check.Search.covered
#print axioms Check.Search.blocked
#print axioms Check.Search.generated
#print axioms Check.Search.preserves
#print axioms Check.Search.witness
#print axioms Check.Search.Example.positive
#print axioms Check.Search.explain
#print axioms Check.Search.retain
#print axioms Check.Search.total
#print axioms Check.Search.authorized_value
#print axioms Check.Search.undefined_input
#print axioms Check.Search.absent_value
#print axioms Check.Search.value_miss
#print axioms Check.Search.guarded_total
#print axioms Check.Search.report
#print axioms Check.Search.Example.repeated
#print axioms Check.Search.Example.diagnostic
#print axioms Check.Search.wrong_arity
#print axioms Check.Search.abort_iff
#print axioms Check.Search.Example.polarity
#print axioms Check.Fresh.after_extra
#print axioms Check.Fresh.fail_replay
#print axioms Limits.new_no_coverage
#print axioms Limits.new_no_view
#print axioms Limits.call_no_coverage
#print axioms Limits.fig2_not_verified
#print axioms Check.Fresh.joint
#print axioms Check.Fresh.example_checked
#print axioms Check.Fresh.typed_client
#print axioms Examples.Framed.local_reverse
#print axioms Examples.Framed.one_node
#print axioms Examples.Concatr.checked
#print axioms Check.Checked.verified
#print axioms Check.external_ox
#print axioms Check.Source.correspondence
#print axioms Check.Source.denotes
#print axioms Check.Source.wellFounded
#print axioms Check.Source.satisfies
#print axioms Check.Source.model
#print axioms Check.Source.query_iff
#print axioms Check.Source.verify
#print axioms Check.success_external
#print axioms Check.verify_external
#print axioms Front.Data.requests_wf
#print axioms Check.dependency_of_requests
#print axioms SMT.self_call_obstruction
#print axioms Front.ox
#print axioms Front.recursive_verification
#print axioms Front.recursive_return
#print axioms Front.ghost_ox
#print axioms Front.verify_lemma
#print axioms Front.total_verification
#print axioms Front.apply_ux
#print axioms Front.Linear.call_evaluated
#print axioms Front.Linear.lookup_ok_iff
#print axioms Front.Linear.lookup_miss_iff
#print axioms Front.Linear.lookup_err_iff
#print axioms Front.Data.Match.match_ox
#print axioms Front.Data.good
#print axioms Enc.total
#print axioms Enc.sorted
#print axioms Enc.sorted_as
#print axioms Enc.sound
#print axioms Enc.bool_iff
#print axioms Enc.ill_sound
#print axioms Enc.conversion_iff
#print axioms Enc.Native.packet_div
#print axioms SMT.guard_iff
#print axioms SMT.signature_valid
#print axioms SMT.model_exists
#print axioms SMT.frontend_model
#print axioms SMT.extended_equations
#print axioms SMT.ground_sat_iff
#print axioms SMT.negative_test
#print axioms Check.encoded_iff
#print axioms Check.reliable
#print axioms Check.state_ox
#print axioms Check.state_ux
#print axioms Check.entails_sound
#print axioms Check.ghost_ox
#print axioms Check.ghost_ux
#print axioms Check.linear_support
#print axioms Check.guard_iff
#print axioms Check.verify_with_solver
#print axioms SMT.Generated.satisfies
#print axioms Check.equations_iff
#print axioms Check.with_equations
#print axioms Check.verify_with_equations
#print axioms Check.division_iff
#print axioms Check.division_answers
#print axioms Check.reject_nat
#print axioms Check.hidden_contradiction
#print axioms Check.view_queries
#print axioms Examples.Lists.reverse_spec
#print axioms Examples.Trees.Located.add_spec
#print axioms Examples.Trees.Located.rewires

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.arxiv_2611_28916 |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No CSEtoSMT declarations found"
  logInfo m!"Checked axioms of {count} declarations."
