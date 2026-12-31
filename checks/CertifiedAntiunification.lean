import Papers.arxiv_2110_11700.Main

open Papers.arxiv_2110_11700

#print axioms lemma1
#print axioms theorem2
#print axioms certify
#print axioms certified
#print axioms update
#print axioms liftTrace
#print axioms serial
#print axioms allChildren
#print axioms combine
#print axioms generated
#print axioms Examples.example2
#print axioms Examples.repeated
#print axioms Examples.cyclic
#print axioms Examples.scopeIff
#eval Examples.example4
#guard Examples.example4 == [(.gen, [], []), (.step 1, [], []), (.step 2, [1], []),
  (.trans 1, [], [.gen, .step 1]), (.trans 2, [], [.trans 1, .step 2])]
#print axioms Examples.decReferences
#print axioms Examples.staleEquation
#print axioms Examples.stepRepair
