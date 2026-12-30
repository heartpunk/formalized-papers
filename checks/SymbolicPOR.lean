import Lean
import Papers.compositional_symbolic_por.Main

open Papers.compositional_symbolic_por

#print axioms IsContext.comp
#print axioms IsContext.injective
#print axioms ContextRed.under
#print axioms under_iff
#print axioms Matches.liftContext
#print axioms Reorder.acc_subst
#print axioms Reorder.symbolic
#print axioms Reorder.concrete
#print axioms sym_reorder_reduction
#print axioms Artifact.increment
#print axioms Artifact.free_writes_iff
#print axioms Artifact.eval_ignore
#print axioms Artifact.rejects_all
#print axioms Artifact.generic_runs
#print axioms Exchange.criterion
#print axioms Exchange.strict
#print axioms Exchange.runs
#print axioms Exchange.orientation
#print axioms Artifact.predicate_matters
#print axioms Artifact.disjoint
#print axioms Artifact.applyTrace_id
#print axioms Artifact.pc_syntax
#print axioms Artifact.rocqPC_eval
#print axioms Artifact.sameS_rocq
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

-- Manifest entries discharged by the core language or constructor equations.
example {α : Type} {m n : Var → α} (h : m = n) (x : Var) : m x = n x := congrFun h x
example {α : Type} (x : Trace α) : x.cat .empty = x := rfl
example {α : Type} (x y : Trace α) (a : α) :
    (x.cat y).snoc a = x.cat (y.snoc a) := rfl
example {α : Type} {x y : Trace α} {a b : α} (h : x.snoc a = y.snoc b) :
    x = y ∧ a = b := Trace.snoc.inj h
example {α : Type} (x : Trace α) (a : α) : x.snoc a ≠ .empty := by intro h; cases h
example : ("x" : Var) ≠ "y" := by decide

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
