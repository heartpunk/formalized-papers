import Lean
import King1976

#print axioms King1976.commutativity
#print axioms King1976.Leaf.unique
#print axioms King1976.Leaf.witness
#print axioms King1976.Tree.sat_step
#print axioms King1976.Tree.leaf_sat
#print axioms King1976.Tree.property_one
#print axioms King1976.Tree.to_raw
#print axioms King1976.Tree.of_raw
#print axioms King1976.Tree.leaf_to
#print axioms King1976.Tree.leaf_of
#print axioms King1976.Tree.witness
#print axioms King1976.Tree.power_one
#print axioms King1976.Tree.Same.observe_eq
#print axioms King1976.Tree.leaf_of_classical

-- Include private helpers and reject any unexpected transitive axiom.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `King1976 |>.isPrefixOf mod then
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound ||
              (name == ``King1976.Tree.leaf_of_classical && ax == ``Classical.choice) do
            throwError "{name} uses unexpected axiom {ax}"
  if count == 0 then throwError "No King1976 declarations found"
  logInfo m!"Checked axioms of {count} King1976 declarations."
