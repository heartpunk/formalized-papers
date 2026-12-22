import Lean
import Papers.compositional_symbolic_por.Main

open Papers.compositional_symbolic_por

#print axioms Artifact.sameS_iff
#print axioms Artifact.includes_symbolic
#print axioms Artifact.includes_concrete
#print axioms Artifact.sym_reduction
#print axioms Artifact.con_reduction
#print axioms Artifact.both_runs
#print axioms Artifact.total_runs
#print axioms Artifact.if_total_runs
#print axioms Artifact.extra_symbolic
#print axioms Artifact.extra_concrete
#print axioms Artifact.mixed_choice
#print axioms Artifact.branch_orders
#print axioms Artifact.branch_switch
#print axioms Artifact.par_simple_steps
#print axioms Artifact.par_simple
#print axioms Artifact.count
#print axioms Artifact.all_orders
#print axioms Artifact.last_display
#print axioms Artifact.first_if
#print axioms feasible_prefix
#print axioms direct_bisim
#print axioms direct_correct
#print axioms direct_complete
#print axioms Printed.corollary_2_14
#print axioms Printed.direct_empty
#print axioms symbolic_equivalence
#print axioms concrete_equivalence
#print axioms sym_transport
#print axioms con_transport
#print axioms abstraction_congruence
#print axioms reorder_sym
#print axioms reorder_con
#print axioms symbolic_por_bisim
#print axioms concrete_por_bisim
#print axioms symbolic_por_runs
#print axioms concrete_por_runs
#print axioms symbolic_if_runs
#print axioms concrete_if_runs
#print axioms Bisim.reduce_symbolic
#print axioms Bisim.reduce_concrete
#print axioms por_bisim
#print axioms por_correct
#print axioms Printed.corollary_5_2
#print axioms Printed.por_empty
#print axioms por_complete
#print axioms total_bisim
#print axioms total_correct
#print axioms total_complete
#print axioms diagram
#print axioms if_bisim_runs
#print axioms por_of_subrelations
#print axioms total_of_subrelation
#print axioms Representatives.total
#print axioms Representatives.both
#print axioms Representatives.merge
#print axioms Representatives.covers
#print axioms Continuation.direct
#print axioms Continuation.reduced
#print axioms Search.terminals_sound
#print axioms Search.terminals_complete
#print axioms Examples.example_2_9
#print axioms Examples.last_display_impossible
#print axioms Examples.outcomes_iff
#print axioms Examples.trace_count
#print axioms Examples.false_count
#print axioms Examples.adjacent_count
#print axioms Examples.example_3_3
#print axioms Printed.example_3_3_iff
#print axioms Printed.example_3_3_literal
#print axioms Examples.example_3_6
#print axioms assignments_iff
#print axioms Examples.example_4_2
#print axioms Examples.dependent_but_commuting

#print axioms Examples.literal_no_target
#print axioms Examples.literal_run
#print axioms Examples.literal_no_last

-- Include private helpers and every imported declaration from this package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.compositional_symbolic_por |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No SymbolicPOR declarations found"
  logInfo m!"Checked axioms of {count} declarations."
