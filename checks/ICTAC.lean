import Lean
import ICTAC

#print axioms ICTAC.Paper.lemma_one
#print axioms ICTAC.Paper.partial_function_unconditional
#print axioms ICTAC.Paper.theorem_two_injective
#print axioms ICTAC.Paper.theorem_two
#print axioms ICTAC.Paper.corollary_two

-- Include private helpers and reject any unexpected transitive axiom.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if `ICTAC |>.isPrefixOf mod then
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
            throwError "{name} uses unexpected axiom {ax}"
  if count == 0 then throwError "No ICTAC declarations found"
  logInfo m!"Checked axioms of {count} ICTAC declarations."
