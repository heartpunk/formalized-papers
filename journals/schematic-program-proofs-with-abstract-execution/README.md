# Schematic Program Proofs with Abstract Execution

This package checks a denotational interpretation of the journal article.
It contains proofs and countermodels. It does not certify KeY or the
translation from Java to JavaDL.

## Source & Attribution

Dominic Steinhöfel and Reiner Hähnle,
[Schematic Program Proofs with Abstract Execution](https://doi.org/10.1007/s10817-023-09692-0),
subtitle *Theory and Applications*, Journal of Automated Reasoning 68,
article 7 (26 March 2024).
[Springer PDF](https://link.springer.com/content/pdf/10.1007/s10817-023-09692-0.pdf),
57 pages, SHA-256 `8f4d2b80d14dedf2d7ebe680695b279cc04ce025dcdbf18b415012a1ba1b7276`.
© The Authors 2024, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
on p. 48. This independent AI-assisted adaptation expresses mathematical
definitions and examples in Lean, adds proofs and countermodels, and
separates proposed changes to the assumptions. No endorsement is implied.
Original Lean code is MIT OR Apache-2.0. The standalone package selects
Apache-2.0.

The [KeY archive](https://www.key-project.org/material/AbstractExecution/AbstractExecution.zip)
accompanies FM 2019, reference 79. Its examples belong to that earlier
edition. The journal distinguishes the new semantics and rules on pp. 4–5
and describes the AE rules in KeY as axiomatic on p. 43.

The authors’ [refactoring page](https://www.key-project.org/applications/proving-refactoring-rules-with-abstract-execution/)
also supplies Refinity. The archive inspected here had SHA-256
`471f0669283f078e0b74526d6ad2ff55a211b01687663e8b16410c05976dad60`.
In its `de/uka/ilkd/key/proof/rules/abstractExecutionRules.key`, lines 48–94,
the assignment to the result register follows the update. Lines 95–176
use a method frame, restrict the loop context and include a separate
heap condition. In `abstractUpdateRules.key`, lines 38–62, side conditions
compute the replacement for application and extraction. Reading those
rules alone cannot establish what the implementation constructs. No KeY,
Refinity or conference code or proof was executed or incorporated.

## Two saved Refinity proof goals

[Refinity.lean](Papers/schematic_program_proofs_with_abstract_execution/Refinity.lean)
models the goals of two saved proofs under `abstract_execution/` in `examples.zip` in
[the KeY 2.7 AE distribution](https://www.key-project.org/material/AbstractExecution/key-2.7-AE.jar)
identified above. That directory's `README.txt`, lines 6–8, traces its
examples to the FM 2019 submission. They help compare the journal's
claims with earlier formal work. Both goals require equality of the returned value, the
exception and the relevant substore, under two arbitrary predicates.
The two registers are separate from the program store. A normal fall-through
or a return of null gives two null registers. Both results below concern
deterministic, terminating fragments, including abrupt exits. They do not
establish the validity of every KeY proof step or verify its Java frontend.

* `ConsolidateDuplicateConditionalFragments/ExtractPrefixCorrect/`,
  `consolidateDuplicateConditionalFragments.aer.zproof`. See
  `src/Problem.java` lines 3–51 and 54–103 and the enclosed proof,
  lines 103–127. `prefixGoal` allows the guard to throw and the common
  prefix to return or throw. They cannot both exit abruptly at the given
  input. Each write set misses the other’s inputs, the write sets are
  disjoint and neither writes a relevant cell. The journal's
  `prefixResult` needs a fragment to avoid relevant writes only when
  the other fragment exits abruptly on that input. With the indicated inputs
  determining writes, control and the guard result, an early exit only
  requires agreement on relevant cells. `hiddenWrite` witnesses different
  final stores. When both fragments finish normally, the entire input
  to the chosen continuation agrees. The continuation may read any cell.
* `ExtractMethod/CorrectSpecified/extractMethodRefactoring.aer.zproof`.
  See `src/Problem.java` lines 3–28, 32–48 and 51–68 and the enclosed
  proof, lines 96–123. `extractGoal` uses the same calculation on the
  accessible values for the required write and the shared frame. It writes
  the caller variable directly on one side. On the other it initializes a
  temporary, uses the temporary as destination, then copies the returned
  value back. The calculation, suffix inputs and observation exclude the
  temporary. The prefix and suffix may exit abruptly. The middle fragment
  completes normally. The proof does not need the additional disjointness
  of the suffix footprint and the middle frame. Name independence of the
  calculation is explicit in this model. Definition 12 alone does not
  establish it, as `Tagged.printedExtraction` illustrates.

The journal’s negative examples below do not automatically apply to the
archived inputs. In the same examples directory,
`ReplaceExceptionWithTest/CorrectWithoutRollback` checks the handler’s
**reads** against the try block’s writes (lines 4–7), where p. 36 compares
two write sets. `DecomposeConditional/Correct` excludes guard writes
(lines 24 and 86). `SplitLoop/Correct/SplitLoop.aer` limits initialization
to the guard footprint (lines 30–35).
`RemoveControlFlag/Correct/RemoveControlFlag.aer` excludes the continue
used in our p. 37 counterexample and requires a break in the replacement
(lines 90–102, 178–205).
`ReplaceExceptionWithTest/CorrectRollback/replaceExceptionWithTest.aer`
already resets on both sides (lines 22–31, 52–61). Its goal leaves open
whether adding the reset preserves an existing handler. The JavaDL template
`de/uka/ilkd/key/refinity/instantiation/footprintProblem.key`, lines 63–83,
wraps both executions.

The three saved proofs in the FM 2019 archive and the
[GPCE 2021 case studies](https://github.com/se-tud/GPCE21-case-studies/tree/43cfbad7a5b32495fbca431bf03160f86cad8dd3)
cited in §5.6 are separate developments. No full correspondence with
either is claimed. The article’s license applies to the article. We used
the software artifacts only as references for independent mathematical
work. We make no licensing claim over their contents.

## What the countermodels test

The question on pp. 20–24 is whether each replacement preserves exactly
the results admitted by Definitions 9–15. These tests concern the printed
semantic clauses in the models described here. They do not establish a
KeY defect or a failure of the earlier calculus cited on p. 23, footnote 3.

### Theorem 3 and the shared result function

Use a Boolean expression `E` with frame and footprint both `{x}`, no
exceptions, and an unrestricted normal postcondition. Java’s eager Boolean
OR in `x | (x = false)` evaluates both operands. It returns the original
value of `x` and leaves `x` false. The same expression fills both slots of
`v = E; q = x; w = E;`. From `x = true`, the result in order
`(v, q, w, x)` is `(true, false, false, false)`.

In Figure 3 the function for the result depends on the **post-state**
footprint. Page 21 reuses it at subsequent occurrences of the identifier.
The saved `q` and final `x` force both post-state arguments to be false.
The result function must give the same answer twice, contradicting the
different values of `v` and `w`. This holds even with independent updates,
arbitrary initial stores and fresh destination registers.

In [Expressions.lean](Papers/schematic_program_proofs_with_abstract_execution/Expressions.lean),
`legalPair` checks one substitution in the original fragment.
`firstMatches` realizes the first concrete exit including the result.
`earlierRun` exhibits the residual input under that interpretation.
`postCollision` rules out all pairs of translations sharing the result
function, and `theoremThreeReuse` specializes this to conservative extensions.

### Theorem 1 under the printed occurrence list

Take a statement `P` with optional frame `{x}`, empty footprint and
trivial normal postcondition. Instantiate both occurrences of
`P; y = x; x = true; P;` by the empty statement, starting with all bits
false. The occurrence list of Appendix A(3) on p. 49 is empty for this
candidate. Varying only occurring ordinary variables admits it. The
stronger all-input condition would reject it.

Read Definition 12(2) as quantifying over **all** replacements of the
same size. A marker is a location-set operator on p. 13. Adding it keeps
the singleton’s cardinality. In the state with just `x` true, first
compare unmarked and marked `x`. Condition 3 compares marked `x` and
marked `y` in that same state. Condition 2 compares marked `y` with
unmarked `x` after copying false back to `x`. This restores the initial
store. Thus the shared update must give the same value at `x` on the
two inputs. The saved `y` and final `x` require different values.

[Statements.lean](Papers/schematic_program_proofs_with_abstract_execution/Statements.lean)
checks the original and residual runs and the transport argument. The
result concerns the ordinary-variable model with auxiliary registers
projected away. It leaves open the reading where Condition 2 permits
only changes preserving the marker. In both repeated-program tests the
projected state records every relevant program variable.

### Two narrower tests

* **Allocation.** A fresh object can initialize a field outside the
  frame. The finite model in `Countermodels.lean` permits this under
  Appendix A(1) while Definition 12(1) forbids the abstract update to
  change that field. For a non-null object the disjunction on p. 52,
  lines 31–36, also permits this change. `Counter.tacletAllows` checks
  that disjunction separately. This is a finite test of the clauses.
* **A free residual instance.** `Reuse.localGap` preserves an old update
  that writes false while the remaining occurrence is allowed to write
  true. `Reuse.incompatibleHistory` rules out a common implementation
  for those two choices. Only the single-step observation follows from
  this test. The repeated programs above use one implementation each.

### Theorems 2 and 4 in the ordinary-variable model

Let `x` and `y` be ordinary Boolean variables. A total normal program with
frame `{x}`, empty footprint and postcondition `y → x` exists. Set `x` to
true. Every represented implementation must do so. At `y = true` the
postcondition requires it. If `y` occurs in the program, the fresh copy in
Appendix A(3) lets us compare this run to the one at `y = false`. If
`y` does not occur, the program cannot see it. `Occurrences.Code` executes
over the projection onto occurring variables and reinstalls the result.
`Occurrences.absent` derives the latter fact from this construction.
`Occurrences.precisionLocal` covers every such occurrence set. The rule
admits a constant-false update at `y = false` even though the result cannot
come from any legal instance. A separate expression destination leaves
`x` unchanged. The same problem occurs in the simple rule on p. 20.

This uses unrestricted interpretations under Definition 12. Restricting
them to globally realizable programs as suggested on p. 24 requires a
further condition. One sufficient case in `Compilation.lean` constructs
flags, transformer and payloads from a fixed total implementation by
re-embedding footprint values in a store. `Compilation.exactExecution`
proves the replacement correct for every continuation. It requires one
assignable cell outside the footprint, no other changes, footprint
dependence of the output and control information, and satisfaction of
the mode and postcondition contracts. It selects only the interpretations
built by `Compilation.compile`.

### Why a frame can hide a read

In Definition 12(2), pp. 18–19, the state precedes the existential
bijection. For a two-cell frame, write one true bit and one false bit.
If the frame contains `x`, make `x` true. Otherwise the frame is `{y,z}`.
Copy the old `x` to `y` and its complement to `z`. On every other frame
size write false within the frame. No argument is consulted.
`FrameRead.legal` checks the clauses for every replacement and marker.
The bijection can match cells by output color *after* seeing the state.
Copying an old value to a paired cell cannot affect the comparison.

On p. 31 let this first update have frame `{y,z}`. Let the second set
`x` to true. Both have empty accessible sets. From an all-false store,
the two orders disagree at `y`. `normalGoalFails` gives separating
interpretations of the predicates in the normal branch of Example 4.
The dependency intended in the prose on p. 18 rules out the example.
`Slide.commute` and the represented-program proofs use this stronger
property. They remain separate from the displayed abstract-update goal.

The same example tests Figure 5’s `dropUpdate′2` with an update as target.
The elementary assignment to `x` passes Definition 16. Both substitutions
agree on every listed input. Yet `parallelDropFails` keeps the outer write
on **both** sides of the p. 6 parallel equation and obtains different
answers at `y`. The equality of syntactic read observations in `dropTwo`
therefore does not suffice for all targets.

## Interpretation and open boundaries

* A program supplies deterministic execution and static assignment-target
  traces. A wrapper can also observe abrupt exits. A missing result denotes
  divergence in the wrapped semantics. Scope, typing, parsing and CFG
  extraction remain external. State predicates and updates denote already
  interpreted terms. `Star` is finite closure on frontiers. The proof
  device `Run` permits well-founded expansions of unbounded depth when
  branching is infinite. `ofStar` relates them.
* On p. 48 Appendix A(1) copies each variable into its pre-state
  register. `FrameFor` expresses preservation outside the frame on
  initially live locations. Appendix A(4) uses total for required
  termination. The prose on p. 13 reverses total and partial. For the
  additional `returnsValSpec` on p. 50 this model uses the single return
  case of Definition 7 with a result register.
* `ScopedRepresents` varies heap fields and occurring variables outside
  the footprint. The stronger `Represents` permits varying even absent
  variables. `toScoped` proves the implication. Both use the left box
  around `p′` and the right box around `p` on p. 49. The false predicate
  shows these exclude abrupt exits. `WrappedFootprint` changes the second
  box. Even then Listings 3 and 4 fail when division skips an assignment.
  The distinguishing inputs vary only the assigned variable itself.
  `SlideExamples.lean` supplies a different pair of legal wrapped
  instances to test the missing relevance condition in Listing 4.
  Its `scopedSwap` uses total implementations projected onto occurring
  ordinary variables. It preserves the abrupt reason and payloads.
  `representedSwap` instead assumes all-input agreement.
* The rule interpreter uses one evaluated assignable term and one
  footprint term. `Rules.lean` carries the mark on the single slot and
  enforces it against the contract at every location. Mixed tuples like
  Listing 3 require more slots and are outside this interpreter.
  `Family` in the underlying semantics supports arbitrary arities.
  Flags use the pre-state and payloads the post-state. Label lists come
  from the enclosing blocks and loops. All flags false means normal.
  Figure 4's payload superscripts are read as the current identifier.
* Parallel assignments use the same pre-state. A `Patch` distinguishes
  skipping from writing an old value. `Rewrite.expose` realizes a state
  transformer as a patch remembering mandatory writes. Optional writes
  of an unchanged value cannot be recovered from Definition 12 alone.
  `Overwrite.lean` filters marked slot terms and folds the actual suffix
  in parallel. Its proofs derive the winning writes even when several
  entries contribute to coverage. The normalizer orders independent
  patches by stable sorting.
* `Rigid.lean` tests applyOnRigid9 inside the sequential-to-parallel
  equation on p. 6. A full marked frame on two cells admits negation of
  both old bits. Moving an earlier assignment into empty arguments
  loses its effect on the negation. `fromArguments` gives a sufficient
  construction. `Tagged.lean` checks the exact singleton comparison
  on p. 28 and extraction of a marked slot. The singleton domain in
  `Heap.retainLegal` permits no distinct-address comparison. Separate
  two-address examples use `sharedField` and `extractAcrossCalls`.
* On p. 30 both catch clauses write `exc`, but the initialization and
  result tuples use `_exc`. The template
  `de/uka/ilkd/key/refinity/relational/refinityRelationalProblem.key`,
  lines 62–73, uses `exc` consistently. `Slide.obligationIff` starts with
  the two supplied outcomes. `Refinity.triple` models consistent registers.
  Neither result validates the mixed spellings.
* On p. 36, moving a prefix `p` of a method with suffix `q` compares
  `extracted (followed p q)` with `followed p (extracted q)`.
  A write in `p` followed by a throw in `q` distinguishes them. Checking
  both fragments individually misses this case. `moveByWholeBody`
  proves sufficiency when the original body and remaining suffix
  preserve the local on throws and the prefix cannot return.
  `inlineBeforeSuffix` is the helper where the suffix is already
  outside both calls.
* The application results concern the effects stated in the table.
  IDE behavior, automatic invariant discovery, concurrent Java execution,
  machine performance and full LLVM translation are outside this model.
  Section 5.6 describes earlier work on product families without giving
  the normal form or composition rules. Empirical reports and future
  work are outside this inventory.

## Source map

Pages are the printed article pages. A row groups a distinct obligation
with any closely coupled definitions. **Refuted** means a checked
counterexample to the specific reading described. **Implemented** covers
definitions or operations. **Proved** names a checked mathematical result
within the stated scope. **Partial** leaves the source obligation open.
Module links point into
[`Papers/schematic_program_proofs_with_abstract_execution`](Papers/schematic_program_proofs_with_abstract_execution).

### Execution and concretization

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| §1.1, the unconstrained swap (p. 2) | **Refuted**. The two orders distinguish y when the old x differs from 1. The printed example names x, which ends at 1 in both orders. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `introductorySwap` |
| Figure 1 and §5.1.3, Slide Statements (pp. 3, 4, 33) | **Proved**. For terminating deterministic actions, the three disjointness assumptions, exclusive abrupt exits and relevance restrictions preserve the mode, payload and observed locations. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `seq`, `result`, `swap` |
| §2.1, simultaneous and sequential assignment (p. 6) | **Proved**. A patch keeps explicit writes. Right-biased parallel composition applied to the pre-state agrees with executing the second update in the first result. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `par`, `seqToPar`, `applyOnTarget` |
| Definitions 1–3, SES and concretization (pp. 7, 8) | **Implemented**. Denotations over an interpretation restricted to the state vocabulary. Concretization and meaning take the two unions independently. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `concrK`, `concr`, `meaning` |
| Example 1, countdown and weaker lower bounds (pp. 8, 9) | **Proved**. The concrete loop reaches zero. The abstract suffix gives the interval from k+2 to 2. For k ≤ 0 only the guarded preservation obligation is checked separately. No general claim about inductiveness is inferred. | [Basics](Papers/schematic_program_proofs_with_abstract_execution/Basics.lean) `inductiveBound`, `exampleOne`, `weakInvariant` |
| §2.2, transitions and multistep execution (p. 9) | **Implemented**. Star implements finite rounds of steps or retained leaves. Run permits well-founded expansion with unbounded depth at infinite branching. Every finite-round derivation from a singleton embeds in Run. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `Run`, `graft`, `ofStar` |
| Figure 2 and Example 2, assignment (p. 9) | **Proved**. Move a pure assignment from the active program into the symbolic store under an arbitrary continuation. | [Basics](Papers/schematic_program_proofs_with_abstract_execution/Basics.lean) `prefixUpdate`, `push`, `assignment` |
| Figure 2, conditional (p. 9) | **Proved**. The two disjoint path extensions in the updated store give exactly the input concretizations. | [Basics](Papers/schematic_program_proofs_with_abstract_execution/Basics.lean) `choose`, `branch` |
| Definitions 4 and 5, exhaustiveness and precision (p. 10) | **Implemented**. Extension fixes input names only. The initial state may vary. Precision uses the original interpretation. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `conservative`, `Exhaustive`, `Precise` |
| Definition 6 and its decrement example (p. 10) | **Refuted**. The implication-as-left-operand parse fails at a false auxiliary formula. Under universal concretization the decrement label also holds at negative inputs with an empty path. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `label`, `Valid`<br>[Basics](Papers/schematic_program_proofs_with_abstract_execution/Basics.lean) `literalLabel`, `labelExample` |
| Lemma 1, precision reflects invalidity (p. 10) | **Proved**. A bad reachable output contradicts input validity by tracing its concrete result back under the same interpretation. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `preciseRun`, `lemmaOne` |
| Lemma 2, exhaustive verification (p. 10) | **Refuted**. Two singleton rounds of finite Star let a dropped name reappear with a different interpretation. Retaining the postcondition names throughout suffices. | [Execution](Papers/schematic_program_proofs_with_abstract_execution/Execution.lean) `both`, `lemmaTwoFails`, `lemmaTwoRetained` |
| Listing 3, guard and exceptional assertion (pp. 11, 12) | **Proved**. On entry the specified body throws, so the assertion is unreachable. Its formula holds on the resulting state assuming preservation of the tested predicate and x = −1 on exception. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `listingThree` |
| §3.1, concrete instance of Listing 3 (pp. 11, 49) | **Refuted**. At y = 0 the body sets x to −1 and leaves z unchanged on the throw. The other representation clauses hold. Varying only z at equal w and y still distinguishes the wrapped outputs. | [ListingThree](Papers/schematic_program_proofs_with_abstract_execution/ListingThree.lean) `otherClauses`, `failsScoped`, `rejected` |
| §3.1, mandatory temporary assignment (p. 12) | **Proved**. A mandatory functional write to a distinct temporary permits both simplifications modulo that cell. A skipped write can expose the original setup. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `temporary` |
| §3.1, frame order and renamed effects (pp. 12, 16, 19) | **Refuted**. Reversing a two-slot template need not alter x. Two legal concrete clear operations agree. Separately, Definition 12 alone need not preserve the first result after both slots change. | [Statements](Papers/schematic_program_proofs_with_abstract_execution/Statements.lean) `clear`, `sameAfterSwap`<br>[Tagged](Papers/schematic_program_proofs_with_abstract_execution/Tagged.lean) `family`, `legal`, `printedOrder` |

### Abstract programs and substitutions

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| §3.2.1, heap and variable locations (p. 13) | **Implemented**. An address distinguishes the name of a variable from its value. Filter, singleton, anonymization, marking and restriction operate on evaluated regions. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `Slot`, `value`, `agree_iff` |
| Definition 7, abstract program elements (pp. 13, 14) | **Partial**. The instantiated type, frame, footprint, must-write and mutually exclusive exit contracts are represented. Restrictions on syntax, typing and access to special registers remain external. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `EndState`, `Contract`, `Element` |
| Definition 8, abstract fragments (p. 14) | **Partial**. Nonempty occurrences, environment, constraints and assembly are present. There is no lexical declaration or scope checker for the Java context. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `Fragment` |
| Definition 9, representation via Appendix A (p. 15) | **Implemented**. The conjunction for interpreted programs uses fresh values only for heap fields and ordinary variables occurring in the program. The stronger all-input version implies it. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `toScoped`, `View`, `observe` |
| Definition 10, legal substitutions (pp. 15, 16) | **Partial**. At fixed types the model checks assembly, constraints, the stronger representation test and a supplied renaming. The two-expression example assembles a program from a single substitution. General substitution and binder handling remain open. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `Legal`<br>[Division](Papers/schematic_program_proofs_with_abstract_execution/Division.lean) `listing`, `illegalSubstitution`, `failsScoped`<br>[Expressions](Papers/schematic_program_proofs_with_abstract_execution/Expressions.lean) `pair`, `source`, `legalPair` |
| Appendix A(1), frame condition (pp. 48, 49) | **Implemented**. Pre-state copies capture the old values. Every terminating exit preserves initially live locations outside the frame. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `FrameFor`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `live`, `allocates` |
| Appendix A(2), compulsory writes (p. 49) | **Implemented**. Every supplied CFG path must contain each marked target. The program representation includes paths as assignment traces. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `Program`, `HasToFor` |
| Appendix A(3), footprint condition (p. 49) | **Implemented**. Anonymization varies non-accessible heap fields and only occurring ordinary variables. The two different boxes force normality on termination. Wrapping both is analyzed separately. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `clauseOfAll`, `WrappedFootprint`, `wrappedAgree` |
| Appendix A(4), totality (pp. 13, 49) | **Implemented**. Appendix A requires termination in total mode, including caught abrupt exits. The prose on p. 13 reverses the two names. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `TerminationFor` |
| Appendix A(5–6), normal and abrupt completion (pp. 49, 50, 51) | **Implemented**. The selected handler imposes the expected flag and postcondition when its box returns normally. An unmatched abrupt mode can escape that box. Returns use the single specification in Definition 7. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `Matches`, `BehaviorFor` |
| Example 3 and Listing 4, concrete instantiation (pp. 16, 17, 49) | **Refuted**. Signed 32-bit division at zero leaves x unchanged. The printed footprint fails, and wrapping both boxes still distinguishes two old x values. The second statement and the global constraints pass. | [Division](Papers/schematic_program_proofs_with_abstract_execution/Division.lean) `secondValid`, `illegalSubstitution`, `failsScoped` |
| Definition 11, abstract update notation (p. 18) | **Implemented**. A family is one identifier with fixed numbers of frame slots and argument terms. Multiple uses share the same family. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `Slot`, `Family` |
| Definition 12, abstract interpretation (pp. 18, 19) | **Implemented**. A bijection transports one changed slot at a time. Condition 2 quantifies over all equal-cardinality replacements, including changes of marker. Condition 3 also compares two marked slots without copying. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `Interprets`, `fill`, `fillLegal`<br>[Statements](Papers/schematic_program_proofs_with_abstract_execution/Statements.lean) `comparePoints`<br>[Tagged](Papers/schematic_program_proofs_with_abstract_execution/Tagged.lean) `legal` |
| Definition 13, valuation (p. 19) | **Implemented**. All right-hand terms are evaluated in the pre-state before invoking the interpretation. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `evaluate` |
| Definitions 14–15, abstract SES (p. 19) | **Implemented**. Fix an interpretation, input and legal instance, then take the union over all three. | [Contracts](Papers/schematic_program_proofs_with_abstract_execution/Contracts.lean) `AbstractSES`, `abstractK`, `abstractMeaning` |

### Execution rules

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| §4.1, abstractStatementSimple (p. 20) | **Refuted**. The simple rule permits a constant-false write impossible for any legal occurrence-local implementation of the inhabited Boolean contract. The separate allocation witness concerns only the finite model. | [Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `simple`, `simpleMiss`, `simpleExtra`<br>[Occurrences](Papers/schematic_program_proofs_with_abstract_execution/Occurrences.lean) `allowedExample`, `simpleLocal` |
| Figures 3 and 4, execution of an APE (pp. 20, 21, 22, 23) | **Partial**. Flags, post-state payloads, ordered exits and assignment support one assignable term with its actual mark, and one footprint term. Listing 3 needs mixed slots. General tuples and whole-program symbol allocation are open. | [Rules](Papers/schematic_program_proofs_with_abstract_execution/Rules.lean) `terms`, `markedSlot`, `mixedNeedsTuple`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `requiredTag`<br>[ListingThree](Papers/schematic_program_proofs_with_abstract_execution/ListingThree.lean) `mixed` |
| Theorem 1, statement exhaustiveness (pp. 10, 16, 18, 19, 20, 22, 23, 24, 48, 49, 52) | **Refuted**. Under the p. 49 occurrence list and the all-replacements reading of Definition 12(2), the same empty statement is legal twice. Saving the first x before setting x true forces final values no shared update can produce. The alternative marker-preserving reading remains open. | [Rules](Papers/schematic_program_proofs_with_abstract_execution/Rules.lean) `CoversConclusion`, `generateFrame`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `theoremOneFrame`, `tacletField`, `tacletAllows`<br>[Reuse](Papers/schematic_program_proofs_with_abstract_execution/Reuse.lean) `StepCovers`, `localGap`, `incompatibleHistory`<br>[Statements](Papers/schematic_program_proofs_with_abstract_execution/Statements.lean) `twoCalls`, `ExhaustiveHere`, `theoremOneReuse` |
| Theorem 2, statement precision (pp. 15, 24, 49) | **Refuted**. The statement rule admits an impossible constant-false update. Across all occurrence sets of the ordinary-variable model, varying y or projecting it away forces x true. The contract has a legal implementation. | [Rules](Papers/schematic_program_proofs_with_abstract_execution/Rules.lean) `ReflectsPremise`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `admittedHere`, `precisionGap`, `theoremTwoPointwise`<br>[Occurrences](Papers/schematic_program_proofs_with_abstract_execution/Occurrences.lean) `absent`, `forcedLocally`, `precisionLocal` |
| Theorem 3, expression exhaustiveness (pp. 10, 16, 19, 20, 21, 24, 48, 49, 52) | **Refuted**. The same legal expression returns the old x and clears x twice. Saving the first post-x forces both post-footprints to be false. A shared result function would make both results equal. The legal original and the residual step both have checked executions. | [Rules](Papers/schematic_program_proofs_with_abstract_execution/Rules.lean) `resume`, `generateFrame`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `theoremThreeFrame`, `tacletField`, `tacletAllows`<br>[Reuse](Papers/schematic_program_proofs_with_abstract_execution/Reuse.lean) `StepCovers`, `localGap`, `incompatibleHistory`<br>[Expressions](Papers/schematic_program_proofs_with_abstract_execution/Expressions.lean) `earlierRun`, `ExhaustiveHere`, `theoremThreeReuse` |
| Theorem 4, expression precision (pp. 21, 24, 49) | **Refuted**. The expression destination cannot repair the same impossible write. Across all occurrence sets of the ordinary-variable model, varying y or projecting it away forces x true. The contract has a legal implementation. | [Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `admittedHere`, `precisionGap`, `theoremFourPointwise`<br>[Occurrences](Papers/schematic_program_proofs_with_abstract_execution/Occurrences.lean) `absent`, `forcedLocally`, `precisionLocal` |

### Update simplifications

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| §4.2.1, concrete reduction (p. 25) | **Proved**. The three assignments yield the claimed parallel patch and positive postcondition. Later writers dominate direct assignments. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `assignmentTrace`, `seqToPar`, `applyOnTarget`<br>[Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `dropThree` |
| Definition 16, irrelevance (pp. 25, 26) | **Implemented**. The test distinguishes syntax from denotation. A dynamic set can intersect naked free reads. Strengthening to semantic separation rules out that alias. | [SideConditions](Papers/schematic_program_proofs_with_abstract_execution/SideConditions.lean) `alias`, `Separated`, `separate` |
| Definition 17, overwrite (p. 26) | **Proved**. Matching terms, explicit membership and inclusion in a union of marked terms imply actual coverage in every world satisfying the facts. | [SideConditions](Papers/schematic_program_proofs_with_abstract_execution/SideConditions.lean) `Overwrites`, `Holds`, `covers`<br>[Overwrite](Papers/schematic_program_proofs_with_abstract_execution/Overwrite.lean) `required`, `mask`, `requiredSubset` |
| Figure 5, dropUpdate′2 (p. 27) | **Refuted**. The test preserves the explicitly listed reads. For an abstract update target, the written value can still depend on an omitted variable. Both sides retain the same outer write. | [SideConditions](Papers/schematic_program_proofs_with_abstract_execution/SideConditions.lean) `concreteSafe`<br>[Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `dropTwo`<br>[Overwrite](Papers/schematic_program_proofs_with_abstract_execution/Overwrite.lean) `location`, `dropElementary`<br>[FrameRead](Papers/schematic_program_proofs_with_abstract_execution/FrameRead.lean) `legal`, `sideCondition`, `dropTwoFails`, `parallelDropFails` |
| Figure 5, dropUpdate3 (pp. 26, 27) | **Proved**. A marked later slot selected by the overwrite test overrides the elementary write even with intervening and following updates. A concrete write is itself representable as a marked entry. | [Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `expose`, `dropThree`, `checkedOverwrite`<br>[Overwrite](Papers/schematic_program_proofs_with_abstract_execution/Overwrite.lean) `assign`, `assignPatch`, `dropUpdateThree` |
| Figure 5, dropUpdate4 (p. 27) | **Proved**. Filter the actual later slots by their marks, collect the terms, then use the syntactic test. Right-biased folding preserves a write at every covered location. Marked writes count even when the value stays equal. | [Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `expose`, `dropFour`, `checkedOverwrite`<br>[Overwrite](Papers/schematic_program_proofs_with_abstract_execution/Overwrite.lean) `block`, `survives`, `dropUpdateFour` |
| Figure 5, dropUpdate5 (p. 27) | **Refuted**. A dynamic set denoting the directly read x passes Definition 16 with an empty suffix. A legal update changes x. The strengthened test preserves observations. | [Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `dropFiveAlias`, `dropFive`<br>[Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `aliasInterpretation` |
| Figure 5, contraction (pp. 27, 28) | **Refuted**. The printed equation fails even for three distinct variables. The retained second singleton reads a tag of the other singleton. Definition 12 compares only the slot being replaced. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `crossLegal`, `slots`, `contractionFails`<br>[Tagged](Papers/schematic_program_proofs_with_abstract_execution/Tagged.lean) `legal`, `pair`, `printedEquation` |
| Figure 5, reorderUpdate1 and reorderUpdate2 (p. 27) | **Proved**. For tuple arguments of value, the set tests imply disjoint masks. The parallel fold can swap an abstract pair or an elementary write and abstract entry. Identifier order selects the direction. | [Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `reorderOne`, `reorderTwo`<br>[Overwrite](Papers/schematic_program_proofs_with_abstract_execution/Overwrite.lean) `disjoint`, `reorderEntries`, `reorderElementary` |
| §4.2.2, normal form of a conflict-free block (p. 28) | **Proved**. The constructed stable sort puts abstract names first in lexical order. Pairwise independent evaluated patches retain the same multiplicities and parallel semantics. | [Normalization](Papers/schematic_program_proofs_with_abstract_execution/Normalization.lean) `Independent`, `independentFrames`, `normalForm` |
| Figure 5, applyOnRigid9 (pp. 6, 19, 27, 28) | **Refuted**. A legal two-address transformer negates both bits on the full marked frame. In the sequential-to-parallel equation, pushing the first write into empty arguments changes false to true at the first cell. A patch built from arguments alone suffices. | [Stores](Papers/schematic_program_proofs_with_abstract_execution/Stores.lean) `evaluate`, `seqToPar`, `precomposeArguments`<br>[Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `transportFull`<br>[Rigid](Papers/schematic_program_proofs_with_abstract_execution/Rigid.lean) `action`, `actionExact`, `rigidNineFails` |
| Figure 5, extractHasTo (pp. 27, 28, 29) | **Refuted**. Even replacing one singleton by another can change the value assigned to the same marked second location. An extraction indexed only by identifier and position with empty arguments cannot match both. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `extractFails`, `crossLegal`, `extractAcrossCalls`<br>[Tagged](Papers/schematic_program_proofs_with_abstract_execution/Tagged.lean) `family`, `legal`, `printedExtraction` |

### Heap rules

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| Figure 11, abstractHeapUpdate (pp. 50, 51) | **Refuted**. A legal one-slot update can depend on frame cardinality. On a two-address heap two calls then change the same field differently. No single anonymizing function of the empty footprint matches both. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `sizeLegal`, `fieldMask`, `sharedField` |
| Figure 11, dropUpdate6 (p. 50) | **Proved**. Outside the frame a field read is unchanged when the middle patch is omitted. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `dropSix` |
| Figure 11, dropAnonInUpdate (pp. 50, 51) | **Refuted**. A dynamic mask may cover a field read through a free heap despite the literal test. The strengthened condition restores the rule. | [Rewriting](Papers/schematic_program_proofs_with_abstract_execution/Rewriting.lean) `dropAnonAlias`, `dropAnonInUpdate` |
| Figure 11, dropAbstractAnonInSelect (p. 50) | **Proved**. A field outside the mask retains its previous value. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `dropAbstractAnonInSelect` |
| Figure 11, dropAbstractAnon (p. 50) | **Proved**. A fixed outer mask covering the inner one erases it when the outer replacement is held independent. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `dropAbstractAnon` |
| Figure 11, dropStoreToValue (p. 50) | **Proved**. A write outside a selected region preserves the full tuple of observed values. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `dropStoreToValue` |
| Figure 11, flattenAbstractHeapUpdate (p. 50) | **Proved**. The heap projection agrees after flattening a nested update, including later conflicts. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `Mixed`, `parallel`, `flattenAbstractHeapUpdate` |
| Figure 11, pushHeapUpdateToEnd (p. 50) | **Proved**. Updates to the heap and a separate program variable commute in parallel. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `pushHeapUpdateToEnd` |
| Figure 11, reorderAbstractAnon (pp. 50, 52) | **Proved**. Disjoint anonymization masks commute. Lexical order selects one direction of the equality. | [Heap](Papers/schematic_program_proofs_with_abstract_execution/Heap.lean) `reorderAbstractAnon` |

### Refactoring obligations

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| Equation (1), refactoring proof obligation (p. 30) | **Proved**. For supplied deterministic outcomes with decidable equality, validity for every pair of Boolean predicates forces termination and the postcondition. Each assumption alone allows divergence. The Java wrappers are outside this theorem. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `collected`, `obligation`, `obligationIff` |
| Example 4, represented implementations and wrapping (pp. 17, 30, 31, 49) | **Proved**. The occurrence-based footprint test suffices for total variable-only implementations. Wrapping both boxes permits abrupt exits and the full swap can then fail under Listing 4. | [Slide](Papers/schematic_program_proofs_with_abstract_execution/Slide.lean) `exampleFour`<br>[SlideExamples](Papers/schematic_program_proofs_with_abstract_execution/SlideExamples.lean) `inputs`, `scopedEffects`, `scopedSwap`<br>[Division](Papers/schematic_program_proofs_with_abstract_execution/Division.lean) `normalOrder`, `orderMatters`<br>[Occurrences](Papers/schematic_program_proofs_with_abstract_execution/Occurrences.lean) `Projected`, `install`, `program`<br>[SlideExamples](Papers/schematic_program_proofs_with_abstract_execution/SlideExamples.lean) `wrappedSwapFails` |
| Example 4, normal abstract-update sequent (pp. 18, 19, 31) | **Refuted**. Under Definition 12 alone even disjoint updates with empty input sets can fail to commute at a relevant cell. Two predicates distinguish the possible outputs. | [FrameRead](Papers/schematic_program_proofs_with_abstract_execution/FrameRead.lean) `updateSwapFails`, `normalGoalFails`, `missingDependence` |
| §5.1.2 and Listing 5, strongest invariants (pp. 31, 32, 33) | **Proved**. Under invariant preservation and uniqueness of a final state, any two terminating runs reach equal states. The marker may encode abrupt termination. Exit reasons and payload equality are not inferred. | [Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `Strong`, `finalMarker`, `uniqueExit` |
| §5.1.2, existence for deterministic loops (p. 32) | **Refuted**. An always-true guard with no abrupt exit has no witness. Even immediate termination need not give one invariant for two inputs. A fixed terminating input admits a constructive semantic invariant. | [Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `twoInputs`, `ordinary`, `perInput`<br>[Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `strongestFails` |
| §5.1.3, identical fragments of if (p. 33) | **Proved**. Postfix extraction permits partial, effectful guards. The prefix proof for terminating actions uses Slide conditions, requiring only relevant cells to agree on early exit. Both cases allow side effects. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `commonPostfix`, `commonPrefix`<br>[Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `prefixFromEffects`<br>[Refinity](Papers/schematic_program_proofs_with_abstract_execution/Refinity.lean) `prefixResult`, `prefixGoal`, `hiddenWrite` |
| §5.1.3, identical fragments of try and catch (p. 34) | **Proved**. The handler sees the caught payload. The common postfix cannot see that local parameter or throw. Explicit returns propagate. | [Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `catchOnly`, `outsideCatch`<br>[Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `handle`, `afterCatch` |
| §5.1.3, moving a postfix to finally (p. 34) | **Refuted**. If the prohibition on returns refers only to the try body, a returning handler can skip the postfix. Fall-through on all terminating handled paths suffices. | [Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `withFinally`, `finallyGap`, `intoFinally` |
| §5.1.3, sequential conditional consolidation (p. 34) | **Proved**. Short-circuit disjunction is sound when the common branch never falls through, even with side effects. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `orElseTest`, `disjunction` |
| §5.1.3, eager disjunction (p. 34) | **Proved**. Without short circuiting an extra effect of the second guard can change the final state. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `eagerOrChanges` |
| §5.1.3, nested conditional consolidation (p. 34) | **Proved**. Short-circuit conjunction preserves the result even with ordinary fall-through. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `andThenTest`, `conjunction` |
| §5.1.3, eager conjunction (p. 34) | **Proved**. Without short circuiting an extra effect of the second guard can change the final state. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `eagerAndChanges` |
| §5.1.3, method extraction and inlining (pp. 34, 35) | **Proved**. For a single caller local and shared state the return cannot be swallowed and the old local must agree on throws. The empty average witnesses write loss. | [Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `extracted`, `extractIff`<br>[Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `originalAverage`, `extractedAverage`, `emptyAverage` |
| Figure 7, missing return (p. 35) | **Proved**. The extracted method falls through at inputs other than zero and one. The source method returns that input. Java compiler reachability diagnostics were not reproduced. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `originalReturn`, `extractedReturn`, `missingReturn` |
| §5.1.3, Decompose Conditional (p. 36) | **Refuted**. A Boolean-only method returning a test on an incremented parameter can lose the write to a caller local. Branch extraction has the ordinary method restrictions. | [Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `decomposedCondition`, `extractIff` |
| §5.1.3, Move Statements to Callers (pp. 34, 36) | **Proved**. The exact criterion accounts for suffix throws. Excluding prefix returns and preserving the local on throws of the whole body and remaining suffix suffices. Applying extraction checks to the fragments separately can fail. | [Control](Papers/schematic_program_proofs_with_abstract_execution/Control.lean) `moveToCaller`, `moveGap`, `moveByWholeBody` |
| §5.1.3, replacing an exception with a test (p. 36) | **Refuted**. The first proposed condition misses reads by a normal handler. Separate writes still change a relevant bit. The second condition suffices for a pure exact test and shared handler independent of the catch parameter. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `observeExit`, `irrelevantTest`, `payloadMatters`<br>[Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `exceptionTestFails` |
| §5.1.3, reset prefix (p. 36) | **Proved**. An existing reset to fixed defaults suffices for a pure exact test and handler independent of the catch parameter. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `ExactTest`, `elseBranch`, `resetTest` |
| §5.1.3, adding a reset to an existing handler (p. 36) | **Refuted**. As a claim of preserving the original program this fails for every default independent of the written cell. The resulting pair can agree while both differ from the original. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `resetInsertionChanges` |

### Loops, cost and other applications

| Source | Result and scope | Lean evidence |
| --- | --- | --- |
| §5.1.3, Split Loop (p. 37) | **Refuted**. When Init must write the guard but may also write elsewhere, repeating it can erase P’s result. Splitting works with an isolated counter and commuting total workers. | [Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `initGap`, `iterate`, `split` |
| §5.1.3 and §5.2, split cost (pp. 36, 37, 38) | **Refuted**. In an additive model the second traversal repeats setup, guard and updates. Even a free guard can leave extra cost. The two traversals cost at most twice as much at unchanged worker prices. | [Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `bodyCost`, `splitCosts`, `extraSetup` |
| §5.1.3, Remove Control Flag (p. 37) | **Refuted**. One shared fragment decrements a signed counter and conditionally continues. From 2 the flag version finishes at 1, the immediate break at 2, and the duplicated fragment before break at 0. | [Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `flagged`, `duplicated`, `flagWitness`<br>[Loops](Papers/schematic_program_proofs_with_abstract_execution/Loops.lean) `decrementQ`, `sameFragment` |
| §5.2 and Figure 8, Code Motion (p. 38) | **Refuted**. The recurrences yield both printed cost expressions. With zero iterations the transformed code may cost more and alter x. One iteration gives no strict saving even at positive P cost. | [Applications](Papers/schematic_program_proofs_with_abstract_execution/Applications.lean) `costs`, `positiveTrips`, `boundaries` |
| §5.3 and Figure 9, computational unit repositioning (pp. 39, 40) | **Proved**. For distinct arrays with defined accesses, moving the third statement preserves every serial output. | [Applications](Papers/schematic_program_proofs_with_abstract_execution/Applications.lean) `third`, `move`, `reposition` |
| §5.3, pipeline example (pp. 39, 40) | **Proved**. In two ordered stages, completing statement 3 at i suffices before statements 1 and 2 at i+1. Either order is allowed within i. All finished schedules match the serial loop on distinct arrays. | [Applications](Papers/schematic_program_proofs_with_abstract_execution/Applications.lean) `originalSchedule`, `pipeline`, `overlap` |
| §5.4, sequential refinement (pp. 40, 41) | **Proved**. A shared intermediate assertion implies partial correctness of sequential composition on all normal exits. | [Refactoring](Papers/schematic_program_proofs_with_abstract_execution/Refactoring.lean) `followed`, `hoare` |
| §5.5 and Figure 10, dual branch rule (pp. 41, 42) | **Partial**. The observable-set union fails for decoded branches and a common set suffices. No proof connects this abstraction to the printed LLVM insertion and register numbering. | [Applications](Papers/schematic_program_proofs_with_abstract_execution/Applications.lean) `branch`, `sameObservations`, `unionGap` |
| §6 and Appendix C, KeY taclet correspondence (pp. 43, 44, 52) | **Partial**. The field disjunction on lines 31–36 is checked for the finite allocation example. Taclet substitution, casts, schema variables and implementation correspondence remain open. | [Rules](Papers/schematic_program_proofs_with_abstract_execution/Rules.lean) `generate`, `order`<br>[Countermodels](Papers/schematic_program_proofs_with_abstract_execution/Countermodels.lean) `tacletField`, `tacletAllows` |
| §7, common prefix in dynamic logic (p. 45) | **Proved**. For arbitrary continuations and postconditions the displayed equivalence holds exactly when the prefix preserves the truth of the test. A rigid condition suffices. A state-dependent substitution can clash. | [Modal](Papers/schematic_program_proofs_with_abstract_execution/Modal.lean) `common`, `uniform`, `clash` |

## Reproduction

Use Lean 4.36.0. From the repository root run `lake build --wfail SchematicProofs`
and `lake env lean checks/SchematicProofs.lean`. From this directory run
`lake build --wfail`,
`lake exe runLinter --no-build Papers.schematic_program_proofs_with_abstract_execution`
and `lake exe axioms --root Papers`.
