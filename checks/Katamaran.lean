import Lean
import Papers.katamaran.Main

open Papers.katamaran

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
