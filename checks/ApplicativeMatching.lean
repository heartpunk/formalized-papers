import Papers.applicative_matching.Figures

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
#print axioms equalAtDoubleNeg
#print axioms equalAtDecidable
#print axioms equalAtWitness
#print axioms equalAtIff
#print axioms captureFailure

#print axioms noPrintedMGU
#print axioms conflicting
#print axioms selectRule
#print axioms terminalIff
#print axioms Example3.solvedNotTerminal
#print axioms repeats
#print axioms matching
#print axioms eqcon
#print axioms Example3.example3

#print axioms literalFailure
#print axioms unsolvedLoop
#print axioms eqconRight
#print axioms compositionFailure
#print axioms Example3.viaTrace
#print axioms proseFailure
#print axioms Page16.sharing
#print axioms Page16.replay
#print axioms Page16.compareSchedules

#print axioms ConstructorModel.bothReadings
#print axioms ConstructorModel.constructorInj
#print axioms ConstructorModel.figureWithDefinedness
#print axioms Binding.differentSlots
