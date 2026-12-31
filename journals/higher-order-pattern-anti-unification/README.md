# Higher-Order Pattern Anti-Unification in Linear Time

Alexander Baumgartner, Temur Kutsia, Jordi Levy and Mateu Villaret,
*Journal of Automated Reasoning* 58 (2017), pp. 293–310.
[Published article](https://doi.org/10.1007/s10817-016-9383-3) ·
[open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6109779/).

This is an independent, AI-assisted Lean adaptation of part of the article,
not a port of its Java artifact and not an author-endorsed formalization.
The relational and executable reference proofs were developed with OpenAI
ChatGPT (Mote), including the fresh-closure correction and Theorems 1–4.
OpenAI Codex (Folio) assisted with rank accounting, indexed Mer execution, the compact
algorithm, its correctness proofs and worked examples.
The paper is © The Author(s) 2016, CC BY 4.0; the paper and any adapted
source material retain [those terms](https://creativecommons.org/licenses/by/4.0/).
Original Lean implementation work is offered under MIT OR Apache-2.0
(see repository license).
The package metadata selects the Apache-2.0 option for Formal Papers validation.

## Checked scope (partial)

| Source | Lean |
|---|---|
| §2, simple types, terms, η-long β-normal terms, Miller patterns | [Syntax.lean](Papers/higher_order_pattern_anti_unification/Syntax.lean) |
| §2, capture-safe binder/free substitution, finite composition, typed βη conversion, generality preorder | [Substitution.lean](Papers/higher_order_pattern_anti_unification/Substitution.lean) |
| §2, existence and uniqueness of η-long β-normal representatives of typed βη conversion | [Normalization.lean](Papers/higher_order_pattern_anti_unification/Normalization.lean), [NormalizationSound.lean](Papers/higher_order_pattern_anti_unification/NormalizationSound.lean) |
| Theorem 3 groundwork, normal instance inversion, repeated-head occurrence agreement and actual saturated-store key classification | [InstanceInversion.lean](Papers/higher_order_pattern_anti_unification/InstanceInversion.lean), [OccurrenceAgreement.lean](Papers/higher_order_pattern_anti_unification/OccurrenceAgreement.lean), [MergeKeys.lean](Papers/higher_order_pattern_anti_unification/MergeKeys.lean), [MergeTransport.lean](Papers/higher_order_pattern_anti_unification/MergeTransport.lean), [ComposedMerge.lean](Papers/higher_order_pattern_anti_unification/ComposedMerge.lean) |
| Theorem 3 groundwork, actual global decomposition tree and its bound-coordinate normal output | [BoundCalls.lean](Papers/higher_order_pattern_anti_unification/BoundCalls.lean), [DecompositionTrees.lean](Papers/higher_order_pattern_anti_unification/DecompositionTrees.lean), [BoundSupport.lean](Papers/higher_order_pattern_anti_unification/BoundSupport.lean) |
| Theorem 3, canonical support covariance, coherent free-head specialization, and leastness against arbitrary competitors | [CoordinateChange.lean](Papers/higher_order_pattern_anti_unification/CoordinateChange.lean), [BoundTrees.lean](Papers/higher_order_pattern_anti_unification/BoundTrees.lean), [TreeCovariance.lean](Papers/higher_order_pattern_anti_unification/TreeCovariance.lean), [Specialization.lean](Papers/higher_order_pattern_anti_unification/Specialization.lean), [Leastness.lean](Papers/higher_order_pattern_anti_unification/Leastness.lean) |
| Theorem 4 and Corollary 1, arbitrary-interleaving leastness and mutual generality of terminal images | [Interleaving.lean](Papers/higher_order_pattern_anti_unification/Interleaving.lean) |
| Lemma 1 exact three-phase strategy and phase input-size bounds; Lemma 2 structural amortization potential; Lemma 3 trimmed-vector bound and functional rank reconstruction | [ThreePhases.lean](Papers/higher_order_pattern_anti_unification/ThreePhases.lean), [ExtendedSize.lean](Papers/higher_order_pattern_anti_unification/ExtendedSize.lean), [TrimmedArguments.lean](Papers/higher_order_pattern_anti_unification/TrimmedArguments.lean) |
| Lemmas 5–6 executable trie grouping, bit-node visit bound, exact finite key serialization, grouped Mer execution and weight accounting | [BitTrie.lean](Papers/higher_order_pattern_anti_unification/BitTrie.lean), [KeySerialization.lean](Papers/higher_order_pattern_anti_unification/KeySerialization.lean), [Indexed.lean](Papers/higher_order_pattern_anti_unification/Indexed.lean), [BatchedMerge.lean](Papers/higher_order_pattern_anti_unification/BatchedMerge.lean) |
| Executable reference anti-unifier, actual rule sequence and total least normal result for well-formed fresh singleton input | [ExecutablePhases.lean](Papers/higher_order_pattern_anti_unification/ExecutablePhases.lean) |
| Definition 1, Dec/Abs/Sol/Mer relational transition system and Theorem 1 termination | [Rules.lean](Papers/higher_order_pattern_anti_unification/Rules.lean) |
| Definition 1, constructive progress, terminal-state characterization, existence of a saturated derivation and two-phase schedule | [Terminal.lean](Papers/higher_order_pattern_anti_unification/Terminal.lean), [Phases.lean](Papers/higher_order_pattern_anti_unification/Phases.lean) |
| Definition 1, preservation of represented state invariants and opened-binder scope | [Invariants.lean](Papers/higher_order_pattern_anti_unification/Invariants.lean), [Scope.lean](Papers/higher_order_pattern_anti_unification/Scope.lean) |
| Theorem 2(a), typed η-long Miller-pattern representatives of actual rule images and their accumulated composition; Theorem 2 combined | [Renaming.lean](Papers/higher_order_pattern_anti_unification/Renaming.lean), [PatternApplication.lean](Papers/higher_order_pattern_anti_unification/PatternApplication.lean), [PatternSubstitution.lean](Papers/higher_order_pattern_anti_unification/PatternSubstitution.lean), [ClosurePatterns.lean](Papers/higher_order_pattern_anti_unification/ClosurePatterns.lean), [RulePatterns.lean](Papers/higher_order_pattern_anti_unification/RulePatterns.lean) |
| Theorem 2(b), actual whole-sequence witness soundness modulo typed βη | [Transport.lean](Papers/higher_order_pattern_anti_unification/Transport.lean) |
| Theorem 2 groundwork: shared finite state witnesses and closure instantiation | [Instantiation.lean](Papers/higher_order_pattern_anti_unification/Instantiation.lean) |
| Concrete single Sol derivation | [RuleExamples.lean](Papers/higher_order_pattern_anti_unification/RuleExamples.lean) |
| Definition 2, simultaneous permuting matcher and uniqueness under the occurrence premise | [Matcher.lean](Papers/higher_order_pattern_anti_unification/Matcher.lean) |
| Example 1, full first-bullet executable input and leastness; final merge shape and one representative regression | [Examples.lean](Papers/higher_order_pattern_anti_unification/Examples.lean) |
| Lemma 4, functional equivalence for same-typed long-normal inputs with explicit range freshness; joint pair classification | [Closure.lean](Papers/higher_order_pattern_anti_unification/Closure.lean) |
| Example 1 remaining inputs, printed discrepancy, and Example 2 quadratic family | [FurtherExamples.lean](Papers/higher_order_pattern_anti_unification/FurtherExamples.lean) |
| §5 compact frame, indexed Sol and typed Mer signatures | [Compact.lean](Papers/higher_order_pattern_anti_unification/Compact.lean), [Narrow.lean](Papers/higher_order_pattern_anti_unification/Narrow.lean), [Coordinates.lean](Papers/higher_order_pattern_anti_unification/Coordinates.lean) |
| §5 Theorem 5, bounded word input to explicit least generalizer, counted visits | [WordInput.lean](Papers/higher_order_pattern_anti_unification/WordInput.lean), [WordFrame.lean](Papers/higher_order_pattern_anti_unification/WordFrame.lean), [WordKey.lean](Papers/higher_order_pattern_anti_unification/WordKey.lean), [WordRows.lean](Papers/higher_order_pattern_anti_unification/WordRows.lean), [WordSolve.lean](Papers/higher_order_pattern_anti_unification/WordSolve.lean), [Projected.lean](Papers/higher_order_pattern_anti_unification/Projected.lean), [WordLabels.lean](Papers/higher_order_pattern_anti_unification/WordLabels.lean) |
| Lemma 4, counterexample to literal unrestricted statement | [Examples.lean](Papers/higher_order_pattern_anti_unification/Examples.lean) |

Terms use typed symbols and de Bruijn indices. The mutually inductive
normal/neutral judgments express the paper's η-long β-normal grammar;
`LongNormal.hasType` establishes the type of every term it accepts.
`Pattern` restricts free heads to distinct η-expanded bound variables;
the two input terms of anti-unification need not be patterns.

The matcher operates on a list of pairs, with exactly one map across the
whole list. It aligns the free-symbol occurrences in corresponding terms,
collects the candidate bindings, and checks bijectivity, types, preservation
of symbols outside the domain, and equality of the renamed terms.
`matcher_sound`, `matcher_complete`, and `matcher_unique` establish
soundness, existence of a returned candidate given a matcher on the
specified occurrence domain, and extensional uniqueness. These are
syntactic results for the de Bruijn representation.
The separate normalization-by-evaluation model proves uniqueness of
η-long β-normal representatives for typed βη conversion:
`LongNormal.unique_of_conv` follows from semantic preservation of each
actual contraction and quotation fixing all already-long-normal terms.
The logical-relations proof `Typed.normalize_correct` establishes that
quotation of any well-typed raw term is η-long and converted from that
term by the actual syntactic conversion relation. `longNormal_exists_unique`
combines existence and uniqueness without importing a normalization axiom.

`fresh_closure_iff` proves the closing construction under the explicit
freshness condition that a free occurrence left rigid on the source side
cannot be a selected range variable. Both input terms have a common type
and are η-long normal. The closing order is exactly the first-occurrence
order; the converse constructs a positional map and proves it satisfies
Definition 2. The inverse of abstraction establishes injectivity of
closing under a fixed vector. `fresh_pair_closure_iff` applies the same
construction to paired AUP components using a rigid typed constructor.

The four rules are formalized as a relation on finite pending/store
collections and a finite substitution, selecting an AUP up to list
permutation. The types and fresh-variable premises are explicit, Abs opens
both bodies with one fresh variable, Sol retains exactly the argument
subsequence appearing on either side, and Mer uses a single permutation
for both sides. `Step.decreases`, `step_terminates` and `Steps.bound`
prove Theorem 1's decreasing measure and exact bound on the number of
steps. This representation leaves accumulated substitution terms as raw
representatives modulo typed βη conversion; it does not implement the
normalization required by the paper's η-long presentation. `Step.preservesWellFormed` proves preservation
of the represented state invariants for all four rules, including opening
normal terms, fresh generalizers, typed substitution images, and narrowed
store arguments. The accumulated substitution retains raw terms;
Theorem 2(a) now proves the existence of normal pattern representatives.
A well-formed state is terminal exactly when the pending collection is
empty and no stored pair admits Mer. `State.pending_progress` constructs
a rule step from each selected pending AUP, including fresh typed symbols
and aligned typed child spines. `State.findMerge` is a finite search of
distinct stored pairs through the existing simultaneous matcher.
`State.terminal_reachable` uses the decreasing measure and constructive
progress to prove existence of a finite saturated derivation.
`State.two_phase_reachable` additionally proves a decomposition-only
derivation to an empty pending collection followed by a merge-only
derivation to a saturated store, as used in the paper's complexity and
leastness arguments.

The soundness groundwork constructs the paper's common witnesses directly
from the current AUPs: for each side, `State.witness` maps every pending or
solved generalization variable to the corresponding closed input.
`State.witness_typed` checks every image type and `State.witness_instantiates`
proves that this one simultaneous substitution really instantiates every
current AUP call. This rests on proved closure application (including
η-expanded arguments) and typed βη congruence. `Step.preservesScoped` derives the opened-binder scope condition from
the actual rules and `initial_scoped` establishes it for the initial state.
This is necessary for the capture-free closure/substitution exchange in
the witness proof. `Step.deltaTransport` proves each of Dec, Abs, Sol and
Mer transports the single simultaneous witness on every old-state symbol.
`Steps.witnessTransport` composes the transport across a finite sequence
for the tracked initial generalizer. `theorem_two_instances` establishes
Theorem 2(b) for arbitrary same-typed η-long inputs and a fresh initial
generalizer, using the actual final state's two typed finite witness maps,
not independent existential matches. It even applies before termination.
The result is semantic generality of the raw substitution representatives
modulo typed βη-conversion.

The generic typed Miller-pattern substitution theorem now constructs a normal
pattern representative under a simultaneous substitution of closed normal
pattern images. Binder closure of a typed fresh call with distinct selected
arguments is itself a normal pattern. `Step.deltaPattern` derives this
for every actual Dec, Abs, Sol and Mer singleton substitution image.
`Steps.preservesPatternRepresentatives` proves pointwise existence of
normal representatives through the finite composed substitutions.
`theorem_two` combines these with the actual final-state witnesses to
prove both parts of Theorem 2 for a single η-long pattern representative.
`normal_generalization_exists` combines this with terminal reachability,
without assuming the existence of a terminal derivation. The leastness
proof (Theorem 3) uses checked local inversion lemmas: normal instances preserve abstractions and rigid spines, and a
free-head substitution instance at a typed bound argument vector is
literally the same normalized image's peeled body with the argument
indices renamed. The repeated-occurrence theorem derives one common binder correspondence
for both normal instance pairs from the same free-head arguments, and
proves that normal instances cannot depend on other binder indices.
The actual saturated store has at most one representative of any typed
canonical paired closure key: `store_mergeKey_iff` derives the corrected
Lemma 4 freshness premise from the proved reachable-state scope invariant,
and `reachable_terminal_key_unique` derives uniqueness from the actual
Mer rule and terminality. The merge phase preserves exactly the set of
canonical keys, so every disagreement class produced during decomposition
has one representative in the saturated store. The actual rule invariant
`State.activeFixed` also establishes that every active generalizer is still
unresolved by the accumulated substitution. `merge_image_exists` now
proves the actual accumulated substitution image of each pre-merge stored
generalizer is convertible to a retained representative's mapped call
with one valid simultaneous matcher; the image transport proof composes
the actual Mer assignments. `decomposition_tree_images` extracts a global proof tree from the actual
decomposition phase and subsequent merge phase. Every node has a normal
body in its binder coordinates, closing which is convertible to its actual
final substitution image; `initial_decomposition_tree` gives this for the
fresh root. `DecompTree.support` proves that its normal open body has
exactly the external binder-index support of its two inputs, through
actual Dec, Abs, Sol and saturated representative leaves. The canonical
bound-coordinate representation proves a unique computed decomposition
for each input pair in a saturated store, covariant under typed partial
binder maps on the actual input support. Every occurrence of a free head
in an arbitrary competing Miller pattern receives a closed specialization
of its entire computed subtree, including rigid subtrees. Repeated
occurrences have literally identical specialization images. The finite
list of these obligations produces one typed coherent substitution.
`theorem_three` proves Theorem 3 for the paper's arbitrary initially
opened binder vector, with an actual terminating decomposition-then-merge
derivation. `theorem_three_opened_two_phase` further proves leastness for
every completed two-phase derivation from that initial AUP. The competing
pattern is arbitrary; no premise assumes it is already least.

`interleaved_run_images` reconstructs the canonical bound tree and
actual accumulated image for every active AUP across any terminal
sequence, including Mer before further pending work has finished. The
Mer case transports the retained representative's whole subtree through
its actual typed simultaneous matcher, rather than assuming phase
commutation. `terminal_run_least` gives leastness for every terminal
schedule; `theorem_four` proves mutual generality of any two such
outputs and `corollary_one` gives uniqueness modulo that preorder.
These results cover the initially opened vector, not only closed inputs.

A concrete Sol derivation is checked with its typed input, freshness
and clash premises, reduction sequence, resulting substitution and store.

The two executable paths have separate correctness proofs. Neither has
a complete proof of the paper's running-time bound. The compact path's
counted operations and remaining costs are detailed below.

## Source observations

- The first bullet of Example 1 gives two disagreements sharing a
  metavariable through a simultaneous swap of arguments. The Lean
  example reconstructs this matcher without supplying the swap to
  the algorithm. The full first-bullet input now has a certified reference execution
  yielding a least normal result; an executable regression checks the
  printed shared-head shape and one retained store representative. This
  regression is an evaluated test, not a kernel theorem of the exact
  selected fresh name.
- In the second bullet of Example 1, the inputs have rigid head `g` but
  the printed result has rigid head `f`. With the input type of `f`,
  this is ill-typed (`permutation_printed_binary`). Even assigning it
  a ternary overload cannot yield that output from the compact Dec frame
  for any hole fillings (`permutation_printed_overload`). The reference
  tests check the result with `g` and the third bullet's nested result,
  renaming fresh heads by type and checking one and two representatives
  respectively. `further_least` certifies leastness for both reference runs.
- Example 2's `Quadratic.typed` family uses n lambdas and an n-ary rigid
  spine with constant disagreements. Each input has size 2n + 1
  (`input_size`). The actual compact frame contains n pending equations,
  each in the same n-binder context (`shared`). Expanding their argument
  vectors costs n² entries (`expanded_size`). The identical contexts
  are a value-level result. Physical pointer identity is outside this proof.
- Theorem 3's abstraction step writes the binder substitution in the
  opposite direction to rule Abs. Its proof also assumes without loss
  of generality that the compared pattern is already an lgg; the
  Lean proof in `theorem_three` avoids this premise.
- Lemma 4 states its hypotheses for arbitrary selected variable sets.
  With `t = f(y,x)`, `s = f(y,y)`, `D = {x}`, `R = {y}`,
  a valid matcher sends `x` to `y`. The prescribed closures are
  `λx.f(y,x)` and `λy.f(y,y)`, which are not α-equivalent.
  The Lean examples verify the occurrence hypotheses, typing, long
  normality, successful matching and inequality of the closures. This
  does not refute the merge application, where selected variables
  originate as globally fresh bound names. The functional equivalence is proved with explicit freshness, and the
  actual store application derives the premise from the reachable-state
  scope invariant.
- The paper's generality relation is most naturally a preorder before
  taking the mutual-instance quotient; Theorem 4 expresses mutual
  generality. The relation is formalized with finite well-typed substitutions and typed βη conversion; reflexivity and transitivity are checked. Uniqueness of long-normal representatives is checked separately.

- **Corollary 1 (p. 303) and Lemma 1 (p. 304).** Their displayed
  conclusions show an empty pending component. We use the p. 298
  convention that execution continues until no rule applies. Consider
  f(a,a) against f(b,b) at base type. After Sol the pending list can
  be empty while the image f(U,V) still has distinct variables. Merging
  the two identical disagreements yields f(W,W). The checked
  `Examples.pre_merge_not_instance` shows that a single substitution
  on W cannot give the distinct arguments even modulo typed βη. It
  checks the obstruction at the image level, without assuming any
  completeness of the matcher. A three-phase run stopped before Mer
  saturation need not give the final result.
- **Section 6 (p. 308).** The stronger uniqueness wording also lists
  free renaming and α-equivalence. In Example 1 (p. 299, first bullet),
  retaining the other representative changes f(Y₁(x,y),Y₁(y,x)) to
  f(Y₂(y,x),Y₂(x,y)) beneath the same two lambdas. The checked
  `Examples.reverse_match`, `both_orientations` and
  `reverse_generalities` establish the swap, both resulting normal
  images and mutual generality. `last_merge_choices` checks both Mer
  steps to terminal states and the two normal root images from the same
  well-formed pre-Mer store, tracking the root substitution entry.
  The display on p. 299 retains the Dec names Y₁ and Y₂ at Sol, where
  Definition 1 (p. 298) asks for fresh names. A literal replay must
  distinguish the Dec children from the new Sol variables and keep
  the composed bindings.
  `empty_pending_insufficient` checks that this state still admits a step.
  These are checks of the last merge, without a replay of the entire
  named prefix that populated the store. `reverse_not_renaming` rules out
  every pointwise free-symbol renaming, with α already represented
  by de Bruijn equality. This distinction leaves Theorem 4's
  mutual-instance result intact.

## Checked executable and cost-model scope

The reference function `antiUnifyReference` accepts a fresh well-formed
singleton AUP and returns a least normal Miller pattern. Its correctness
theorem derives an actual terminal sequence through three executable
phases and typed normalization of the resulting substitution image.
It is an independent reference implementation, not the paper's Java
artifact or an implementation meeting its time bound.

- Lemma 1: actual Dec/Abs, Sol, then Mer strategy, output-equivalent to
  every terminal interleaving.
- Lemma 2: extended size ≤ three times paper node size; exact structural
  charges of Dec (twice arity plus two) and Abs (two abstractions plus their
  bound occurrences) telescope across the actual first phase. Its
  residual input size is at most the original pair.
- Lemma 3: Sol preserves total input weight; each trimmed argument vector
  and their combined store length are bounded by input occurrences.
  The occurrence/rank-based reference reconstruction is exactly the
  original-order subsequence, but uses list membership and comparison
  sorting rather than the desired indexed linear implementation.
- Lemma 4: corrected functional equivalence and common simultaneous
  canonical paired key, injective accumulator preorder serialization,
  with at most five typed tokens per unit of pair input size. The
  reference closure construction and interning do not yet have linear
  operation bounds.
- Lemma 5 kernel: executable binary trie produces the exact equal-key
  classes. It visits at most three times the sum of bit-key lengths plus
  one terminal position per item, plus one. Finite-alphabet binary rank
  words have explicit width `log2(alphabet.length)+1`; injectivity is
  proved on the actual finite vocabulary, not postulated over an infinite
  token type. Label lists store references, not serialized label bits;
  bit-level label cost remains separate.
- Lemma 6 functional part: actual grouped Mer executor succeeds, discards
  exactly all but one representative per canonical key class, and
  produces a saturated actual terminal derivation. Each removed AUP's
  input weight is counted once, with total ≤ original store size. The
  trie visit bound counts grouping after key construction only.

### Compact first phase and indexed Sol arguments

[Compact.lean](Papers/higher_order_pattern_anti_unification/Compact.lean)
takes two de Bruijn terms. `Compact.compile` descends under paired lambdas
with one shared context cell, peels matching rigid spines using accumulators,
and emits a deferred disagreement exactly at a clash. Its output is a
normal skeleton with pointers to the original subterms. `compile_inputs`
proves that for every pair of same-typed long-normal inputs, its residual
payload is at most N = |t| + |s| and the measured visits are at most 8N.
The hole assignments witnessed by a terminal reference run reconstruct
the reference result via `Frame.plug`. This is a semantic bridge. The
compiler itself never calls the reference solver or allocates names.

[Narrow.lean](Papers/higher_order_pattern_anti_unification/Narrow.lean)
adds `Compact.prepare`, returning the frame, pending disagreements and
binder vectors. A depth-aware traversal collects the external de Bruijn
occurrences. One array groups row IDs by index, a second groups positions
by row. A sweep handles all occurrences of the same index at once, emitting
it once per row in outermost-first order. `prepare_lookup` proves exact
ordered support with no clipped indices. `restrictTo_sol` identifies that
order with the named Sol filter on any well-formed AUP in bound coordinates.
`prepare_count` bounds measured visits by 25N, including size initialization,
spine and frame traversal, extraction, row lengths, both array allocations,
bucket headers and indexed updates. Counts assume unit-cost symbol tests
and word operations as in §5. They do not certify compiled machine time,
garbage collection or copy-on-write behavior. The compact Sol bound uses
the **original pair size**, because the width is the original left term
size. For n lambdas over two distinct constants the residual payload is
only two, but the algorithm still sweeps n + 1 slots. This leaves the
standalone O(|P|) execution claim of Lemma 3 open.

[Coordinates.lean](Papers/higher_order_pattern_anti_unification/Coordinates.lean)
adds `Compact.batch`, computing typed first-occurrence signatures jointly
across the two sides of each disagreement. A stack tracks binder types
and a reusable array tracks positions. `batch_spec` proves the resulting
keys exact and bounds visits through key construction by 56N. `batch_iff`
identifies equality of keys at actual row indices with a simultaneous
typed correspondence on the live support. `align_output` transports
a terminal call across that correspondence given two terminal derivations
in the same well-formed, scoped, clashing and merge-saturated state.

[Sparse.lean](Papers/higher_order_pattern_anti_unification/Sparse.lean)
partitions variable-length word sequences. It reuses an array for all
prefixes and drains only occupied slots. `Sparse.partition_spec` identifies
each nonempty class with its labels in original order and bounds visits
by alphabet extent plus four times total key length including terminals.

[Partition.lean](Papers/higher_order_pattern_anti_unification/Partition.lean)
serializes each bound index as one word. Other tokens use delimited
exact bit blocks. `groups_cover` and `groups_iff` prove coverage and exact
typed correspondence on the computed groups. `groups_reference` derives
the terminal premises and shows agreement of the actual reference calls
in each group after alignment. `batch_partition_cost` bounds the counted
visits by 70N + 4V + 3 where V is the explicit non-index payload volume.
The result counts partition visits to emitted digits. Generating these
digits, including the full type and name serializations, is still outside
the cost theorem. The regressions check the three computed partitions of
Example 1 and test freshness and head sharing before renaming.

### Constructed compact output

[Calls.lean](Papers/higher_order_pattern_anti_unification/Calls.lean)
builds one template for each class, in its first row's narrowed order.
The parameters point into the shared first-occurrence coordinates with
their actual types. The result type is recovered from the canonical head,
including bound heads. Array lookup translates those positions into each
member's local indices. A reusable scratch array serves all representatives.
[Linked.lean](Papers/higher_order_pattern_anti_unification/Linked.lean)
proves that `Batch.templates` succeeds and all rows carry a link to a
representative with the same typed key (`templates_spec`).

[Images.lean](Papers/higher_order_pattern_anti_unification/Images.lean)
builds finite substitutions from the class representatives. Typed argument
permutations let repeated uses of each head recover the required left or
right subterm with the same image.
[ReferenceBridge.lean](Papers/higher_order_pattern_anti_unification/ReferenceBridge.lean)
constructs a specialization from the reference store's heads to the compact
class calls, allowing different choices of representatives and binder order.

[Output.lean](Papers/higher_order_pattern_anti_unification/Output.lean)
proves `solve_least` and `materialize_least`. For any two same-typed
η-long β-normal inputs, `Compact.solve` returns a shared frame with class
links. Its `Solution.decode` output is a Miller pattern generalizing both
inputs and an instance of every competing Miller pattern. The syntax-tree
consumer `Compact.materialize` chooses fresh names above the maximum
input name length, expands higher-order parameters and fills the frame.
Only the correctness proof uses the reference run. Regressions compare
the three actual outputs with Example 1 (correcting the second head as
above), plus a function-typed parameter and a zero-hole input.

### Executed rank costs in the third phase

For Lemmas 5–6, `State.mergeBatched` uses `State.indexGroups`. Each
equation’s token row contributes to a single store dictionary. The
implementation serializes typed tokens with distinct tags, UTF-8 names,
type trees and self-delimiting integers. `Indexed.key_inj` proves exact
identity. `Indexed.intern` constructs a word only for a new terminal.
`Indexed.first_rank` proves that each observed token has a singleton
bucket containing its first position encoded at the chosen width.
This word is shared during lookup and copied into each emitted bit row.

`State.indexGroups_spec` preserves the reference partition, representative
order and grouping visit count. The dictionary visits exactly 2 × Σ (key length + 1)
over token occurrences, counting
one insertion pass and one lookup pass. `State.indexGroups_visits` adds
the grouping trie bound. These are node visits. They exclude serialization,
word construction, row copying, matching and substitution. Long names and
repeated type trees can make the serialized volume large.

`State.rankGroups` retains the previous scan as a reference for comparison.
`State.rankGroups_spec` bounds typed equality calls by (5 × store weight)².
`rankedWords_distinct` gives n(n+1)/2 comparisons for n distinct tokens
encoded against their own sequence. This does not give a lower bound on
reachable stores.

### Shared Mer updates

`State.merPlan` records each computed permutation with references to its
source and retained AUP. A `StoreView` retains the current class tail,
later groups and earlier representatives without flattening them on every
removal. `State.merPlan_expand` recovers the same result as the original
executor, including order and failure. `State.merPlan_correct` proves
success on scoped, well-formed solved states with one link per Mer step.
`State.mergeBatched` expands this plan once at the phase boundary. The output
path `antiUnifyReference` uses `antiUnifyImage` to update only the initial
generalizer’s image. `antiUnifyImage_eq` checks equality with projection
from full execution, including the failure case. Applying each link still
traverses the current term and can duplicate subterms.

### Quadratic work in raw serialization and decoding

These are implementation examples for this package. Section 5 of the
article (XML anchor `Sec6`) uses constant-space pointers, symbols and
de Bruijn indices.

Let τₙ be the curried type of n base arguments returning base type o.
Set Hₙ = (τₙ → o) → o. Under one λh of type Hₙ on each side, use matching
binary trees with n leaves and rigid binary head b. The left leaves are
h (λx : τₙ. c) and the right leaves are c, with c : o. For n ≥ 1 the
combined paper size is 6n. In the bit-block path each of the n disagreement keys serializes
τₙ at the lambda and Hₙ at the external occurrence. Even with one
resulting class, the payload volume V is at least quadratic before any
sharing can help. Expanding the argument h at each output leaf also
requires at least n argument occurrences per leaf. The shared solution
defers that expansion to decoding.

There is a separate cost in the syntax-tree consumer. For t₀ = X and
tₙ₊₁ = b(tₙ,X), the left operand of list append in `Term.freeOccurrences`
has length n + 1 at the next outer application. Repeated copying can
therefore be quadratic when collecting names for `materialize`.
These observations concern the concrete encodings and decoder. They
explain the input and output boundaries of the word algorithm below.

## Theorem 5 under the word model

In §5 (pp. 303–307, Remarks 2–3), the paper counts pointers, symbols
and de Bruijn indices as words. We use **N = |t| + |s|** with the §2
size. Each head and abstraction contributes one, while binary application
constructors cost visits but contribute no extra size. The number of
applications is less than the size of each tree (`Term.appCount_lt_size`).
Type trees, string bytes and repeated binder contexts do not enter N.

[WordLabels.lean](Papers/higher_order_pattern_anti_unification/WordLabels.lean)
proves `Compact.Words.compute_labelled` for every same-typed pair of
η-long β-normal terms. It accepts any numbering injective on the union
of their used symbols and binder annotations, with IDs below m.
`compute` returns an **explicit tree of local calls** within
**144N + 4m + 7 counted visits**. A linear address range suffices.
`compute_encoded` gives **148N + 7** for the supplied representation.
The executable checks compare the rendered output with `Compact.materialize`
on all three Example 1 inputs, a higher-order argument and a rigid
case without holes, under both canonical and padded reversed numbering.

### Representation and charge

- `Compact.Words.encode` in `WordInput.lean` uses a bit trie to intern typed symbol identities and
  lambda annotations. The input consists of original term pointers with
  a matching tree of cached identifiers. A lambda's ID also identifies
  the type of a use of its binder. There are at most N dictionary
  occurrences. `code_get`, `code_lt`, `code_inj` and `encode_spec` prove
  lookup, range and equality reflection, including structural equality
  of types. The unbounded fallback for keys absent from the dictionary
  cannot occur at input sites. The proof-only `layout`
  inverts any valid numbering, using app tokens as padding at unused
  positions. The algorithm uses the given word trees directly. The cost
  retains the range m for sparse labels. No malformed annotation is
  assumed to represent a source term.
  This range matters even when an ID fits in a word. For two disagreeing
  base constants labelled 0 and m−1, with m ≥ 2, `emit` produces the
  digit 4m−2. The array in `Sparse.partition` needs at least 4m−1 slots.
  The word-size convention alone does not give a linear address range.
- `prepareWords_spec` and `batch_spec` give **56N** visits through typed
  signatures. Dec compares constant IDs or de Bruijn indices. Abs carries
  binder type IDs forward. The resulting frame retains the original
  terms and contexts, so the existing indexed narrowing and signature
  proofs apply. A type reference can be copied without copying its tree.
- `issue_spec` gives **32N** additional visits to emit keys from cached
  labels, remapped indices and a stack of binder IDs. `key_inj` reflects
  equality of both terms and the sequence of external types jointly.
  `partition_namespace` gives **20N + 4m + 1** for the actual sparse partition,
  including the extent scan and array initialization. For the supplied
  vocabulary, `partition_bound` specializes this to **24N + 1**. The alphabet
  extent is at most 8N + 4m + 1 and total key length with terminals at most
  3N. `groups_eq` preserves each ordered class even if the order among
  classes changes. `Sparse.partition_charge` preserves arbitrary label
  weights and therefore multiplicities.
- [LinkCost.lean](Papers/higher_order_pattern_anti_unification/LinkCost.lean)
  and `slots_eq` give **20N + 2** for linking. The count includes the
  scratch and slot arrays, representative lookups, parameter projection,
  scanning each representative head and following its type's codomain
  links, and attaching every member. `scanHead_spec` bounds that type
  traversal by the actual applied spine. Domain types remain pointers.
  `unique_link` fixes the template from the first member of each class.
  One visit packages the frame, hole list and linked slots.
  [WordSolve.lean](Papers/higher_order_pattern_anti_unification/WordSolve.lean)
  proves this intermediate result equals `Compact.solve`.
- [Projected.lean](Papers/higher_order_pattern_anti_unification/Projected.lean)
  adds **16N + 3** through the final return. Each row's occurrence
  collection, array allocation, local index reads and curried head type
  construction are counted, followed by replacement of all frame holes.
  `member_bound` uses signature equality to charge the representative's
  parameters to each member's own support. The tree retains each head
  ID, curried type and local list of binder indices and types. It has
  no remaining lookup into the original disagreements or templates.

### Boundaries and remaining claims

A visit denotes a bounded unit of work in a word implementation with
shared pointers, direct-address arrays and amortized stack updates.
The proof counts visits in the executable definitions. It does not
formalize a compiler or machine semantics for each primitive. There is
no separate bound on Lean's array copying under reference counting,
stack growth, garbage collection, allocation overhead or bit operations.
In particular, the code uses `Nat`, and the constant-word convention
applies to indices, counters and pointer access.

`execute` runs the raw encoder and then `run`. Its reported count covers
`run` only. Constructing the input dictionary and probing it can read
long names and repeated type trees. `build_visits` counts trie insertion
by serialized volume. No linear-in-N bound is claimed for serialization,
probes, or obtaining canonical IDs from arbitrary raw labels. The older
`Solution.decode` also projects arguments outside its own count.
The new `compute` includes that work. Only rendering integer heads as
fresh names and expanding typed arguments to η-long syntax remain for
`Tree.render`. The name length limit can be supplied from the input
vocabulary or computed separately. The bound excludes printing,
substitution witnesses and the reference substitution sequence.

The end-to-end result uses the original N throughout. It leaves distinct
phase statements to check separately.

- **Lemma 2.** The initial frame and residual bound are checked and
  `descend_spec` preserves the counted first pass. The compact skeleton
  records the effect on the initial generalizer with pending holes.
  A separately exposed representation of the complete intermediate
  named substitution and a proof that it replays the exact Dec/Abs
  trace are outside this result.
- **Lemma 3.** Weight preservation and correct narrowing are checked.
  The width sweep still costs up to the original input size even when
  the remaining problem has constant weight, as described above.
- **Lemma 6.** Grouping and linking are checked on the derived rows.
  A standalone O(|S|) update of an arbitrary Sol store and its incoming
  substitution remains open. The alphabet and stack costs here depend
  on the original trees. The shared result retains only the links needed
  by the initial generalizer.

## Validation

From the repository root:

```sh
lake build --wfail HigherOrderPatternAntiUnification
lake env lean checks/HigherOrderPatternAntiUnification.lean
```

The standalone package additionally uses the repository's pinned PaperLib
validation path. No Mathlib or PaperLib modules are imported by the proofs.
See [source provenance](../../PROVENANCE.md#higher-order-pattern-anti-unification).
