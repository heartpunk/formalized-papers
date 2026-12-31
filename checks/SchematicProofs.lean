import Papers.schematic_program_proofs_with_abstract_execution.Applications
import Papers.schematic_program_proofs_with_abstract_execution.Basics
import Papers.schematic_program_proofs_with_abstract_execution.Compilation
import Papers.schematic_program_proofs_with_abstract_execution.Contracts
import Papers.schematic_program_proofs_with_abstract_execution.Control
import Papers.schematic_program_proofs_with_abstract_execution.Countermodels
import Papers.schematic_program_proofs_with_abstract_execution.Division
import Papers.schematic_program_proofs_with_abstract_execution.Execution
import Papers.schematic_program_proofs_with_abstract_execution.Expressions
import Papers.schematic_program_proofs_with_abstract_execution.FrameRead
import Papers.schematic_program_proofs_with_abstract_execution.Heap
import Papers.schematic_program_proofs_with_abstract_execution.ListingThree
import Papers.schematic_program_proofs_with_abstract_execution.Loops
import Papers.schematic_program_proofs_with_abstract_execution.Modal
import Papers.schematic_program_proofs_with_abstract_execution.Normalization
import Papers.schematic_program_proofs_with_abstract_execution.Occurrences
import Papers.schematic_program_proofs_with_abstract_execution.Overwrite
import Papers.schematic_program_proofs_with_abstract_execution.Refactoring
import Papers.schematic_program_proofs_with_abstract_execution.Refinity
import Papers.schematic_program_proofs_with_abstract_execution.Reuse
import Papers.schematic_program_proofs_with_abstract_execution.Rewriting
import Papers.schematic_program_proofs_with_abstract_execution.Rigid
import Papers.schematic_program_proofs_with_abstract_execution.Rules
import Papers.schematic_program_proofs_with_abstract_execution.Sets
import Papers.schematic_program_proofs_with_abstract_execution.SideConditions
import Papers.schematic_program_proofs_with_abstract_execution.Slide
import Papers.schematic_program_proofs_with_abstract_execution.SlideExamples
import Papers.schematic_program_proofs_with_abstract_execution.Statements
import Papers.schematic_program_proofs_with_abstract_execution.Stores
import Papers.schematic_program_proofs_with_abstract_execution.Tagged

open Papers.schematic_program_proofs_with_abstract_execution

#print axioms Motion.costs
#print axioms Motion.hoist
#print axioms Motion.positiveTrips
#print axioms Motion.boundaries
#print axioms Pipeline.move
#print axioms Pipeline.reposition
#print axioms Pipeline.later
#print axioms Pipeline.runLast
#print axioms Pipeline.passConsumers
#print axioms Pipeline.intermediate
#print axioms Pipeline.originalSchedule
#print axioms Pipeline.pipeline
#print axioms Pipeline.overlap
#print axioms Compiler.sameObservations
#print axioms Compiler.unionGap
#print axioms Examples.countdown
#print axioms Examples.inductiveBound
#print axioms Examples.exitValue
#print axioms Examples.exampleOne
#print axioms Examples.weakInvariant
#print axioms Examples.assignment
#print axioms Examples.branch
#print axioms Examples.labelExample
#print axioms Examples.literalLabel
#print axioms Compilation.restored
#print axioms Compilation.flags
#print axioms Compilation.mode
#print axioms Compilation.memory
#print axioms Compilation.compiled
#print axioms Compilation.exactExecution
#print axioms clauseOfAll
#print axioms clauseNormal
#print axioms toScoped
#print axioms footprintNormal
#print axioms wrappedAgree
#print axioms repairNormal
#print axioms Refactoring.onAll
#print axioms Refactoring.prefixFromEffects
#print axioms Refactoring.outsideCatch
#print axioms Refactoring.intoFinally
#print axioms Refactoring.finallyGap
#print axioms Refactoring.extractIff
#print axioms Refactoring.inlineBeforeSuffix
#print axioms Refactoring.moveToCallerIff
#print axioms Refactoring.moveToCaller
#print axioms Refactoring.moveByWholeBody
#print axioms Refactoring.moveGap
#print axioms Refactoring.decomposedCondition
#print axioms Counter.instanceOfNormal
#print axioms Counter.untouched
#print axioms Counter.allocates
#print axioms Counter.freshGap
#print axioms Counter.tacletAllows
#print axioms Counter.theoremOneFrame
#print axioms Counter.theoremThreeFrame
#print axioms Counter.requiredTag
#print axioms Counter.inhabited
#print axioms Counter.forced
#print axioms Counter.admittedHere
#print axioms Counter.precisionGap
#print axioms Counter.theoremTwoPointwise
#print axioms Counter.theoremFourPointwise
#print axioms Counter.simpleMiss
#print axioms Counter.simpleExtra
#print axioms Division.constraints
#print axioms Division.failsScoped
#print axioms Division.exampleThreePrinted
#print axioms Division.exampleThreeWrapped
#print axioms Division.orderMatters
#print axioms Division.incrementEffects
#print axioms Division.normalOrder
#print axioms Division.secondValid
#print axioms Division.illegalSubstitution
#print axioms conservative
#print axioms graft
#print axioms ofStar
#print axioms preciseRun
#print axioms lemmaOne
#print axioms lemmaTwoRetained
#print axioms Lost.both
#print axioms Lost.lemmaTwoFails
#print axioms RepeatedExpression.legal
#print axioms RepeatedExpression.legalPair
#print axioms RepeatedExpression.original
#print axioms RepeatedExpression.postCollision
#print axioms RepeatedExpression.firstMatches
#print axioms RepeatedExpression.earlierRun
#print axioms RepeatedExpression.theoremThreeReuse
#print axioms Heap.dropSix
#print axioms Heap.dropAbstractAnonInSelect
#print axioms Heap.dropAbstractAnon
#print axioms Heap.dropStoreToValue
#print axioms Heap.reorderAbstractAnon
#print axioms Heap.flattenAbstractHeapUpdate
#print axioms Heap.pushHeapUpdateToEnd
#print axioms Heap.retainLegal
#print axioms Heap.abstractHeapUpdateFails
#print axioms Heap.extractFails
#print axioms Heap.crossLegal
#print axioms Heap.contractionFails
#print axioms Heap.extractAcrossCalls
#print axioms Heap.aliasInterpretation
#print axioms Heap.transportFull
#print axioms Heap.sizeLegal
#print axioms Heap.sharedField
#print axioms ListingThree.entered
#print axioms ListingThree.otherClauses
#print axioms ListingThree.mixed
#print axioms ListingThree.failsScoped
#print axioms ListingThree.rejected
#print axioms Loops.finalMarker
#print axioms Loops.uniqueExit
#print axioms Loops.ordinaryExit
#print axioms Loops.perInput
#print axioms Loops.strongestFails
#print axioms Loops.twoInputs
#print axioms Loops.independent
#print axioms Loops.split
#print axioms Loops.initGap
#print axioms Loops.flagWitness
#print axioms Loops.splitCosts
#print axioms Loops.extraSetup
#print axioms Modal.common
#print axioms Modal.uniform
#print axioms Modal.clash
#print axioms Rewrite.lexTrans
#print axioms Rewrite.lexTotal
#print axioms Rewrite.orderTrans
#print axioms Rewrite.orderTotal
#print axioms Rewrite.independentFrames
#print axioms Rewrite.uniqueWriter
#print axioms Rewrite.normalForm
#print axioms Occurrences.ofRepresentation
#print axioms Occurrences.allowedExample
#print axioms Occurrences.localNormal
#print axioms Occurrences.absent
#print axioms Occurrences.forcedLocally
#print axioms Occurrences.precisionLocal
#print axioms Occurrences.simpleLocal
#print axioms Overwrite.requiredSubset
#print axioms Overwrite.specification
#print axioms Overwrite.survives
#print axioms Overwrite.dropUpdateFour
#print axioms Overwrite.dropUpdateThree
#print axioms Overwrite.assignPatch
#print axioms Overwrite.dropElementary
#print axioms Overwrite.disjoint
#print axioms Overwrite.reorderEntries
#print axioms Overwrite.reorderElementary
#print axioms Refactoring.commonPostfix
#print axioms Refactoring.commonPrefix
#print axioms Refactoring.disjunction
#print axioms Refactoring.conjunction
#print axioms Refactoring.afterCatch
#print axioms Refactoring.emptyAverage
#print axioms Refactoring.missingReturn
#print axioms Refactoring.exceptionTestFails
#print axioms Refactoring.withReset
#print axioms Refactoring.elseBranch
#print axioms Refactoring.resetTest
#print axioms Refactoring.noRelevantEffects
#print axioms Refactoring.irrelevantTest
#print axioms Refactoring.payloadMatters
#print axioms Refactoring.hoare
#print axioms Reuse.alternatives
#print axioms Reuse.localGap
#print axioms Reuse.incompatibleHistory
#print axioms Rewrite.expose
#print axioms Rewrite.unchanged
#print axioms Rewrite.overridden
#print axioms Rewrite.dropFour
#print axioms Rewrite.dropThree
#print axioms Rewrite.reorderOne
#print axioms Rewrite.reorderTwo
#print axioms Rewrite.checkedOverwrite
#print axioms Rewrite.dropFive
#print axioms Rewrite.dropTwo
#print axioms Rewrite.dropFiveAlias
#print axioms Rewrite.dropAnonInUpdate
#print axioms Rewrite.dropAnonAlias
#print axioms Rigid.applyOnRigidNine
#print axioms Rigid.fillInstance
#print axioms Rigid.legal
#print axioms Rigid.actionExact
#print axioms Rigid.rigidNineFails
#print axioms dispatch_none
#print axioms dispatch_true
#print axioms markedSlot
#print axioms mixedNeedsTuple
#print axioms generateFrame
#print axioms noFlags
#print axioms mem_iff
#print axioms single_iff
#print axioms Side.covers
#print axioms Side.separate
#print axioms Side.concreteSafe
#print axioms Side.alias
#print axioms Slide.frameAgree
#print axioms Slide.introductorySwap
#print axioms Slide.commute
#print axioms Slide.swap
#print axioms Slide.test
#print axioms Slide.obligationIff
#print axioms Slide.exampleFour
#print axioms Slide.listingThree
#print axioms Slide.temporary
#print axioms Slide.effectsOfRepresentation
#print axioms Slide.representedSwap
#print axioms Slide.scopedEffects
#print axioms Slide.scopedSwap
#print axioms Slide.tinyLegal
#print axioms Slide.wrappedSwapFails
#print axioms RepeatedStatement.comparePoints
#print axioms RepeatedStatement.pinned
#print axioms RepeatedStatement.allowed
#print axioms RepeatedStatement.scopeMatters
#print axioms RepeatedStatement.original
#print axioms RepeatedStatement.firstMatches
#print axioms RepeatedStatement.earlierRun
#print axioms RepeatedStatement.actualUpdate
#print axioms RepeatedStatement.twoCalls
#print axioms RepeatedStatement.theoremOneReuse
#print axioms RepeatedStatement.sameAfterSwap
#print axioms agree_iff
#print axioms seqToPar
#print axioms applyOnTarget
#print axioms assignmentTrace
#print axioms precomposeArguments
#print axioms fillLegal
#print axioms Tagged.transport
#print axioms Tagged.away
#print axioms Tagged.overlap
#print axioms Tagged.rightSlot
#print axioms Tagged.legal
#print axioms Tagged.printedEquation
#print axioms Tagged.printedExtraction
#print axioms Tagged.printedOrder
#print axioms FrameRead.legal
#print axioms FrameRead.updateSwapFails
#print axioms FrameRead.normalGoalFails
#print axioms FrameRead.missingDependence
#print axioms FrameRead.sideCondition
#print axioms FrameRead.dropTwoFails
#print axioms FrameRead.actionExact
#print axioms FrameRead.parallelDropFails
#print axioms Refactoring.eagerOrChanges
#print axioms Refactoring.eagerAndChanges
#print axioms Refactoring.resetInsertionChanges
#print axioms Loops.sameFragment

#print axioms Refinity.prefixGoal
#print axioms Refinity.hiddenWrite
#print axioms Refinity.callerView
#print axioms Refinity.extractGoal
