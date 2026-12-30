import Papers.higher_order_pattern_anti_unification.Examples
import Lean

open Papers.higher_order_pattern_anti_unification

#print axioms LongNormal.hasType
#print axioms matcher_unique
#print axioms matcher_sound
#print axioms matcher_complete
#print axioms Examples.example_one_merge_computes
#print axioms Examples.example_one_result_pattern
#print axioms Examples.collision_matcher_exists
#print axioms Examples.collision_inputs_normal
#print axioms Examples.collision_closures_distinct

-- Include every declaration in the package, including private helpers.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.higher_order_pattern_anti_unification |>.isPrefixOf mod then
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound do
            throwError "{name} uses unexpected axiom {ax}"
        count := count + 1
  if count == 0 then throwError "No anti-unification declarations found"
  logInfo m!"Checked axioms of {count} declarations."
