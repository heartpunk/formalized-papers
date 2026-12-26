import Lean
import TCS

#print axioms TCS.Paper.not_BAnd_assoc
#print axioms TCS.Paper.not_Prg_assoc
#print axioms TCS.Paper.compose_step'
#print axioms TCS.Paper.proposition_two
#print axioms TCS.Paper.proposition_two_printed_counterexample
#print axioms TCS.Paper.proposition_two_raw
#print axioms TCS.Paper.encode_while
#print axioms TCS.Paper.theorem_four
#print axioms TCS.Paper.while_T'
#print axioms TCS.Paper.while_T_literal_false

-- Include private helpers and reject any unexpected transitive axiom.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `TCS |>.isPrefixOf mod then
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound ||
              (mod != `TCS.Paper && ax == ``Classical.choice) do
            throwError "{name} uses unexpected axiom {ax}"
  if count == 0 then throwError "No TCS declarations found"
  logInfo m!"Checked axioms of {count} TCS declarations."
