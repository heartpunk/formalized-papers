# Higher-Order Pattern Anti-Unification in Linear Time

Alexander Baumgartner, Temur Kutsia, Jordi Levy and Mateu Villaret,
*Journal of Automated Reasoning* 58 (2017), pp. 293–310.
[Published article](https://doi.org/10.1007/s10817-016-9383-3) ·
[open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6109779/).

This is an independent, AI-assisted Lean adaptation of part of the article,
not a port of its Java artifact and not an author-endorsed formalization.
The relational proofs were extended with OpenAI ChatGPT (Mote),
including the fresh-closure correction and Theorems 1–4.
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
| Definition 1, Dec/Abs/Sol/Mer relational transition system and Theorem 1 termination | [Rules.lean](Papers/higher_order_pattern_anti_unification/Rules.lean) |
| Definition 1, constructive progress, terminal-state characterization, existence of a saturated derivation and two-phase schedule | [Terminal.lean](Papers/higher_order_pattern_anti_unification/Terminal.lean), [Phases.lean](Papers/higher_order_pattern_anti_unification/Phases.lean) |
| Definition 1, preservation of represented state invariants and opened-binder scope | [Invariants.lean](Papers/higher_order_pattern_anti_unification/Invariants.lean), [Scope.lean](Papers/higher_order_pattern_anti_unification/Scope.lean) |
| Theorem 2(a), typed η-long Miller-pattern representatives of actual rule images and their accumulated composition; Theorem 2 combined | [Renaming.lean](Papers/higher_order_pattern_anti_unification/Renaming.lean), [PatternApplication.lean](Papers/higher_order_pattern_anti_unification/PatternApplication.lean), [PatternSubstitution.lean](Papers/higher_order_pattern_anti_unification/PatternSubstitution.lean), [ClosurePatterns.lean](Papers/higher_order_pattern_anti_unification/ClosurePatterns.lean), [RulePatterns.lean](Papers/higher_order_pattern_anti_unification/RulePatterns.lean) |
| Theorem 2(b), actual whole-sequence witness soundness modulo typed βη | [Transport.lean](Papers/higher_order_pattern_anti_unification/Transport.lean) |
| Theorem 2 groundwork: shared finite state witnesses and closure instantiation | [Instantiation.lean](Papers/higher_order_pattern_anti_unification/Instantiation.lean) |
| Concrete single Sol derivation | [RuleExamples.lean](Papers/higher_order_pattern_anti_unification/RuleExamples.lean) |
| Definition 2, simultaneous permuting matcher and uniqueness under the occurrence premise | [Matcher.lean](Papers/higher_order_pattern_anti_unification/Matcher.lean) |
| Example 1, first bullet, final merging matcher and resulting pattern's shape | [Examples.lean](Papers/higher_order_pattern_anti_unification/Examples.lean) |
| Lemma 4, functional equivalence for same-typed long-normal inputs with explicit range freshness; joint pair classification | [Closure.lean](Papers/higher_order_pattern_anti_unification/Closure.lean) |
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

The implementation is not a claim about the paper's complexity. In
particular, list search and equality checks need not be linear-time. The
paper's word-cost assumption, phase decomposition and indexed shared
representations remain to be formalized.

## Source observations

- The first bullet of Example 1 gives two disagreements sharing a
  metavariable through a simultaneous swap of arguments. The Lean
  example reconstructs this matcher without supplying the swap to
  the algorithm. The full transformation sequence and instance
  substitutions are future work.
- In the second bullet of Example 1, the inputs have rigid head `g` but
  the printed result has rigid head `f`. The rule Dec preserves the
  head; this appears to be a typographical error.
- Theorem 3's abstraction step writes the binder substitution in the
  opposite direction to rule Abs. Its proof also assumes without loss
  of generality that the compared pattern is already an lgg; the
  eventual formal proof must establish that existence or avoid the
  premise.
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

## Remaining paper scope

The executable linear-time algorithm and complexity claims in Section 6
remain outside this milestone. Its Lemma 1 requires a further separation
of Dec/Abs from Sol, on top of the proven decomposition-and-merge
phase division; output equivalence now follows from Theorem 4. Lemma 2
requires indexed shared argument vectors and subterm pointers, occurrence
links for Abs, constant-time substitution-index lookup, and an amortized
extended-size bound. Lemma 3 requires constructing trimmed argument
vectors by traversing input occurrences rather than scanning every
original binder list. Lemma 4's functional statement has been established
with the necessary freshness condition, but the actual linear-time
decision procedure and cost proof have not. Lemma 5 requires a trie or
other justified grouping of serialized paired canonical closure keys,
with explicit representation and label costs. Lemma 6 requires batching
Mer by these keys and proving each removed disagreement is processed
within its own input-size bound. Theorem 5 combines these phase costs.
The paper counts pointer, symbol and de Bruijn index operations as
constant-time words; it explicitly distinguishes bit-level logarithmic
factors. The present list and tree representation does not meet those
algorithmic cost assumptions. The
functional reduction of Lemma 4 under the proper freshness premise is
proved under the stated freshness condition; its linear-time cost remains open.

## Validation

From the repository root:

```sh
lake build --wfail HigherOrderPatternAntiUnification
lake env lean checks/HigherOrderPatternAntiUnification.lean
```

The standalone package additionally uses the repository's pinned PaperLib
validation path. No Mathlib or PaperLib modules are imported by the proofs.
See [source provenance](../../PROVENANCE.md#higher-order-pattern-anti-unification).
