# TracerX in 2020

This package treats the conference example and the [extended report](#extended-report) separately. Both build with the same targets.

## FASE 2020 worked example

`Main.lean`, for the edition recorded in [formalization.yaml](formalization.yaml), covers only §1 Example 1 and Figures 2–3
of [TracerX: Dynamic Symbolic Execution with Interpolation (Competition
Contribution)](https://doi.org/10.1007/978-3-030-45234-6_28), pp. 530–534.
The paper gives a pruning principle in prose and a worked example, not
numbered mathematical theorems. Its Lean theorems are independent derived
claims, not translations of paper theorem statements.

### Source and attribution

Joxan Jaffar, Rasool Maghareh, Sangharatna Godboley and Xuan-Linh Ha,
FASE 2020, LNCS 12076, DOI 10.1007/978-3-030-45234-6_28.
Paper © 2020 The Authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Author-hosted publisher PDF](https://rasoolmaghareh.github.io/papers/Jaffar2020_Chapter_TracerXDynamicSymbolicExecutio.pdf)
SHA-256: `0886fc2787be17796382a9eb73a8739511da4f8d255645e3c4bd361c3926ba99`.
The Lean program and proofs independently express its mathematical content,
using the source's arithmetic example and predicates. No source manuscript,
figures, tool code, or Isabelle proofs are copied. No author endorsement
is implied. Original Lean code is MIT OR Apache-2.0 under the repository license; its standalone package selects the Apache-2.0 option for the PaperLib metadata.

### Scope and map

- `subsumed_safe`: the paper's local implication rule, with the safety
  predicate of a fixed continuation and its sound summary explicit.
- `first`, `second`, `run`: Fig. 2, integer addition and the two independent
  Boolean choices, starting at zero. All reachable values fit in ordinary
  C int; the symbolic formulas use mathematical integers.
- `suffix_wp_exact`, `interpolant_exact_for_all_choices`, `first_update_wp`,
  `root_interpolant_exact`: Fig. 3 and its arithmetic predicates. The
  conjunction is stronger than the guarded WP for a fixed choice; it is
  exactly the safety condition when quantified over both choices.
- `interpolantCheck`, `interpolant_check_iff`, `checked_prune_safe`: decidable
  satisfaction of the conjunctive predicate and its safety consequence.
- `exploredPaths`, `path_counts`, `explored_outcomes`, `right_subtree_safe`,
  `pruning_preserves_failure`: the example's single local pruning decision,
  comparing four original paths against two explored paths for failure reachability.
- `example_safe`: all four original inputs satisfy the assertion.

### Computing the example’s annotations

On pp. 531–532, Example 1 pulls the assertion back through the addition
and skip edges, then conjoins the children. `learn` implements this for
finite lists of excluded integer values. `learn_exact` proves the transfer
for any increment and list. Starting with the excluded value 28,
`learned_suffix_exact` and `learned_root_exact` recover the displayed
predicates at 4a and 1a. At 13 with the second choice false, the guarded
condition holds but the conjunction fails (`fixed_choice_gap`).

`traverse` uses that computed suffix at 4b. It reproduces the two paths
from zero and keeps all four at 13 and 28 (`traversal_example`).
`fallback_exact` characterizes that decision and `traverse_preserves_failure`
proves failure reachability in both directions for every starting integer.
Nonzero starts are a derived test of the method. Figure 2 initializes x to zero.

This is a bounded worked example. It does not formalize a general
interpolant construction, solver, search algorithm, loop handling,
heap/LLVM/tool semantics, or empirical coverage results. No dependencies
on other papers or AYXG. The extended arXiv 2012.00556 text is not a source
of this adaptation. The short chapter's upstream eligibility is uncertain
because upstream excludes empirical/tool works lacking standalone mathematical
theorems; this is for local review, not upstream submission.

## Extended report

[TracerX: Dynamic Symbolic Execution with Interpolation](https://arxiv.org/abs/2012.00556v1)
by the same four authors, 1 December 2020, 27 pages.
[Versioned PDF](https://arxiv.org/pdf/2012.00556v1) SHA-256
`e573057c4bf7fc6222ac357f962d0a3bcebfd6c77d948b56641c5d0f721a61e4`.
The [arXiv nonexclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)
applies to that deposit. The conference license does not carry over.
The [Report modules](Papers/tracerx_fase_2020/Report/) independently formalize
the mathematics without importing source prose, code or figures. The Boolean
countermodel solver reuses the four valuations and completeness proof from
`Main.lean`. No later edition is a source.

### What fails and what the proofs establish

- **Figure 5, pp. 7–8.** `dsei` (file `Traversal.lean`, namespace
  `Report`) traverses an ordered finite symbolic tree with supplied stores,
  program points and terminal assertions. It caches completed summaries at
  each point. Lines 10 and 15 distinguish tagged infeasibility from successful
  results, without testing arbitrary returned formulas for unsatisfiability.
  `Counterexample.false_masks_error` witnesses a feasible parent returning
  false before visiting a failing sibling. Even a semantic false test would
  stop at this first child. Figure 6 rule 3b can handle an infeasible
  assumption on its own, but the Figure 5 caller bypasses it.
  The two pure backward transfers run together after both children succeed.
  Figure 6 uses atom substitution for assignments and explicit opposite
  guards for negation. The solver interface takes the guard as one atom.
- **Definition 5.1 and Corollaries 5.2–5.3, pp. 9–11.** `Star` reads the
  indexed projections as projections of each factor onto its own support.
  The definition also mentions an unindexed Ψ. Projecting the whole
  conjunction instead would still leave an unsatisfiable conjunction
  unsatisfiable. `empty_frame` shows both cancellations fail with a false
  frame on empty support. `frame` and `cancel_frame` construct the valuation
  extension using a satisfying frame valuation.
- **Figure 7, p. 10.** `coreLoop_correct` checks greedy deletion with an exact
  entailment solver. `separate` takes the prose partition reading, propagating
  through at most one new atom per dependency hop and partitioning after as
  many rounds as there are atoms. `Printed.loop` instead preserves both
  accumulators across passes, testing for a fixed point after each scan.
  `Printed.stale_far` shows why the two readings differ. Exhausting the
  explicit pass budget in that version returns no result.
- **Theorem 5.4, p. 11.** Take Boolean context y, guard x and goal x = y.
  Together the inputs are satisfiable and imply equality. Both separation
  readings retain x alone. Setting x true and y false disproves the second
  entailment (`Counterexample.theorem54_fails`, `Printed.printed54_fails`).
  The far context and near goal share y. Equation (1) does not give the
  separation used in step (b′). The independent repair `checked` tests
  context implication and guarded sufficiency, falling back to the context.
  `checked_sound` proves both properties under an exact solver and the input
  entailment. The printed traversal continues to use unchecked abduction.
- **Example 5.5, Figure 8, pp. 11–12.** `Example.independent_t` justifies
  projecting away t at the split. `assignments` verifies each update against
  the assertion. `representatives` and `exact_query` prove a finite solver
  exact over all integer stores for these atoms. `computation` runs both
  guard transfers with the printed interval treated as one constraint.
  `reuse` checks the resulting conjunction at 2a and 2b and rejects the
  plain core at 2b. `safe_suffix` proves safety from the computed result.
  `first_visit` and `visits` run the Figure 5 traversal on the guard fork
  twice with the assignment preimages as leaf assertions. The first call
  caches the learned summary. `cache_hit` proves that the visit at 2b returns
  that entry independently of the continuation and that the ordinary core
  would fail its entailment test.
- **Location ambiguity in Figure 8.** Example 5.5 distinguishes encounters
  of the same point with letters. Yet 3a and 3b have different outgoing
  assignments. Section 3.1, p. 5, explicitly requires the same outgoing
  transitions for reuse at the same program point. Following that criterion
  to recover the two summaries used on p. 12, `suffix` distinguishes
  these assignment sites while sharing the key for 2a and
  2b. With the shared numeric key 3, `numeric_key` checks that our
  point-indexed cache instead reuses 3a at 3b and loses the lower bound
  on y. The resulting summary admits (x, y, z) = (0, 0, 2), which violates
  the assertion after the second assignment. This store lies outside both
  incoming contexts. The test concerns the cache interpretation and does
  not establish a bug in the authors’ implementation.
- **Figure 4 revisited, p. 12 immediately before §5.2.** `Signed.lean`
  interprets x as the values assigned to κ in Figure 4, with the bits
  unrestricted as specified on p. 12. At prefix depth i out of N,
  `printedCoverage` uses the displayed interval [−N+i, N−i].
  `printed_iff` proves it covers every prefix exactly when 2i ≤ N.
  `coverage_fails` refutes universal coverage. At N = 3, i = 2,
  `two_misses` exhibits sums 2 and −2 outside [−1, 1] even though both
  continuations of each are safe. Separately, `safe_iff` proves that
  [−i, i] characterizes safety for every remaining suffix, and
  `prefix_safe` proves that all reachable prefixes satisfy it. This does
  not establish which predicate DSEI generates, its tree size or runtime.

These checks do not prove a general fixed-point theorem for separation or
end-to-end correctness of a repaired traversal. Example 5.5 starts at the
two visits to point 2. It checks the assignment preimages separately and
omits the prefix and final assignment edges from the traversal. The general symbolic
front end, §5.2 implementation, heap, search heuristics and experiments
remain outside these results.

## Reproduce

From repository root: `lake build TracerX2020` and
`lake env lean checks/TracerX2020.lean`. From this package: `lake build`.
Lean 4.36.0. The proofs depend only on Std; standalone metadata uses the repository’s PaperLib pin for its shared checking workflow.

The source PDF and its license evidence are archived in the shared provenance
snapshot documented in [the root reuse record](../../PROVENANCE.md#tracerx-fase-2020-worked-example-adaptation).
