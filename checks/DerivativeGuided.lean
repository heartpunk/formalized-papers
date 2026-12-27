import Lean
import Papers.derivative_guided_symbolic_execution.Main

open Papers.derivative_guided_symbolic_execution

#print axioms RE.nullable
#print axioms RE.deriv_correct
#print axioms RE.recognition
#print axioms Derivative.quotients
#print axioms Derivative.residual
#print axioms Derivative.nullable_iff
#print axioms empty_prefix
#print axioms Guided.preserves
#print axioms Guided.simulates
#print axioms Search.sound
#print axioms Program.no_uniform_lift
#print axioms Guided.lift_word
#print axioms Naive.complete
#print axioms Program.falsification_iff
#print axioms Search.dead
#print axioms Program.residual_program
#print axioms reachable_iff
#print axioms Qual.stratify_correct
#print axioms Table.next_correct
#print axioms Calc.correct
#print axioms mixed_prefix
#print axioms Prefix.sound
#print axioms layer_sound
#print axioms layer_covers
#print axioms cover_locally
#print axioms target_not_uniform
#print axioms intersect_correct
#print axioms finite_layers_suffice
#print axioms Linked.history_not_falsifying
#print axioms Linked.reachable_history
#print axioms Linked.bad_not_dead
#print axioms Linked.relink
#print axioms Linked.split_later
#print axioms empty_union
#print axioms distance_is_not_a_falsification_bound
#print axioms Table.test_correct
#print axioms Table.generated

#print axioms Program.inclusion_gap
#print axioms Program.sorted_before
#print axioms Program.Scoped.sound
#print axioms Program.Scoped.boolean_append
#print axioms Program.Scoped.complete
#print axioms Program.Scoped.simulate
#print axioms Program.typed_complete
#print axioms Program.rejects_unit
#print axioms Program.typed_falsification_iff
#print axioms typed_finite_layers_suffice

#print axioms Program.Scoped.dead
#print axioms sorted_falsification
#print axioms Linked.cuts
#print axioms Program.probes
#print axioms Program.generated_dead
#print axioms Linked.Harness.execute
#print axioms Linked.Harness.history_iff
#print axioms Linked.Harness.split_layers
#print axioms Linked.Harness.comparison
#print axioms Program.residual_fails
#print axioms Linked.display_mismatch
#print axioms Linked.Harness.pinned_support
#print axioms Table.validity_gap
#print axioms Table.checked_delta
#print axioms Linked.Harness.engine_accepts
#print axioms Linked.Harness.initial_nonempty
#print axioms Linked.printed_W
#print axioms Linked.diagram_derivatives

#print axioms Bounded.mem_iff
#print axioms Linked.Bounded.prefixes_iff
#print axioms Linked.Bounded.admits_iff
#print axioms Linked.Bounded.violates_iff
#print axioms Linked.Bounded.check_iff
#print axioms Linked.Bounded.necessary
#print axioms Linked.Bounded.produces
#print axioms Linked.Bounded.shortest
#print axioms Linked.Bounded.threshold
#print axioms Linked.Bounded.cutoff
#print axioms Linked.Bounded.run
#print axioms Linked.Bounded.found
#print axioms SFA.step_iff
#print axioms SFA.initialized
#print axioms SFA.configs_iff
#print axioms SFA.star_gap
#print axioms SFA.aligned_union_gap
#print axioms Linked.Contract.selected
#print axioms Linked.Contract.context
#print axioms Linked.Contract.remainder
#print axioms Linked.Remove.entered
#print axioms Linked.Contract.quotient
#print axioms Linked.Contract.generated
#print axioms Linked.Contract.query_iff
#print axioms Linked.Contract.distinguishes
#print axioms Signature.same_word
#print axioms Linked.Harness.exact_api
#print axioms Linked.Harness.typed_engine
#print axioms Scope.issued_unique
#print axioms Scope.fresh
#print axioms Scope.evaluated
#print axioms Scope.stratified
#print axioms Scope.append_iff
#print axioms Scope.future
#print axioms Scope.leaf
#print axioms Program.listed
#print axioms Program.legal
#print axioms Program.typed_budget
#print axioms Linked.Harness.replay
#print axioms Linked.Harness.observed
#print axioms Linked.Remove.lookup_iff
#print axioms Linked.Remove.detect_iff
#print axioms Linked.Remove.expands
#print axioms Linked.Remove.produced
#print axioms Linked.Remove.compress
#print axioms Linked.Remove.minimum
#print axioms Linked.Remove.complete
#print axioms Linked.Remove.sound
#print axioms Linked.Remove.examples
#print axioms Linked.Remove.realized
#print axioms DistToDead.zero_iff
#print axioms DistToDead.one_iff
#print axioms DistToDead.universal
#print axioms ReachableDistToDead.universal
#print axioms ReachableDistToDead.two
#print axioms Linked.Remove.required_link
#print axioms Linked.Remove.fresh_segment
#print axioms Linked.RemoveAux.selected
#print axioms Linked.RemoveAux.before_iff
#print axioms Linked.RemoveAux.tail_iff
#print axioms Linked.RemoveAux.outer
#print axioms Linked.RemoveAux.minimum
#print axioms Linked.RemoveAux.complete
#print axioms Linked.RemoveAux.movable
#print axioms Linked.RemoveAux.distinguishes
#print axioms Linked.RemoveAux.example_run

-- Keep path generation and minimum-length proofs independent of classical
-- choice. The bridge into the existing program semantics uses its usual audit.
open Lean in
run_cmd do
  for name in [``Bounded.mem_iff, ``Linked.Bounded.search, ``Linked.Bounded.shortest,
      ``Linked.Bounded.threshold, ``Linked.Bounded.cutoff, ``Linked.Bounded.run,
      ``SFA.configs_iff, ``Program.listed, ``Program.legal, ``Linked.Harness.replay,
      ``ReachableDistToDead.universal, ``ReachableDistToDead.two,
      ``Linked.Remove.required_link, ``Linked.Remove.fresh_segment,
      ``Linked.Remove.minimum, ``Linked.Remove.complete, ``Linked.Remove.sound,
      ``Linked.RemoveAux.minimum, ``Linked.RemoveAux.complete, ``Linked.RemoveAux.movable,
      ``Linked.RemoveAux.distinguishes, ``Linked.RemoveAux.example_run] do
    for ax in ← collectAxioms name do
      if ax == ``Classical.choice then
        throwError "{name} unexpectedly uses classical choice"

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.derivative_guided_symbolic_execution |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No DerivativeGuided declarations found"
  logInfo m!"Checked axioms of {count} declarations."
