import Lean
import Comparison

open Comparison

#print axioms Lowering.agreement
#print axioms Lowering.abs_lower
#print axioms compiled
#print axioms advance
#print axioms finite_agreement
#print axioms symbolic_agreement
#print axioms terminal_agreement
#print axioms no_sub
#print axioms no_skip
#print axioms abs_outside
#print axioms skip_vs_empty
#print axioms assignment_fanout
#print axioms missing_label
#print axioms terminal_coverage
#print axioms stuck_sequence
#print axioms Fault.reaches_fault
#print axioms Fault.printed_boundary
#print axioms spin

-- Inspect all comparison modules, including their private helpers.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Comparison |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No comparison declarations found"
  logInfo m!"Checked axioms of {count} declarations."
