import Papers.applicative_matching.Journal

open Papers.applicative_matching

#print axioms noUniversalFactor
#print axioms traceEquiv
#print axioms conjunction
#print axioms output
#print axioms normal
#print axioms initialFailure
#print axioms deleteFailure
#print axioms notSeparating

#guard generalize (.app (.sym 1) (.sym 1)) (.app (.sym 2) (.sym 2)) ==
  .app (.hole (.sym 1, .sym 2)) (.hole (.sym 1, .sym 2))
#print axioms disjunction
#print axioms constrained
#print axioms exampleBindings
#print axioms decompositionFailure

#print axioms axDefined
#print axioms equalAtIff
#print axioms captureFailure

#print axioms noPrintedMGU
#print axioms conflicting
#print axioms repeats
#print axioms matching
#print axioms eqcon
#print axioms Example3.example3

#print axioms literalFailure
#print axioms unsolvedLoop
#print axioms eqconRight
#print axioms compositionFailure
