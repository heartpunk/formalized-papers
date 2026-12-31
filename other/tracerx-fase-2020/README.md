# TracerX: FASE 2020 worked example

This independent Lean development, for the edition recorded in [formalization.yaml](formalization.yaml), covers only §1 Example 1 and Figures 2–3
of [TracerX: Dynamic Symbolic Execution with Interpolation (Competition
Contribution)](https://doi.org/10.1007/978-3-030-45234-6_28), pp. 530–534.
The paper gives a pruning principle in prose and a worked example, not
numbered mathematical theorems. All Lean theorems are independent derived
claims, not translations of paper theorem statements.

## Source and attribution

Joxan Jaffar, Rasool Maghareh, Sangharatna Godboley and Xuan-Linh Ha,
FASE 2020, LNCS 12076, DOI 10.1007/978-3-030-45234-6_28.
Paper © 2020 The Authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Author-hosted publisher PDF](https://rasoolmaghareh.github.io/papers/Jaffar2020_Chapter_TracerXDynamicSymbolicExecutio.pdf)
SHA-256: `0886fc2787be17796382a9eb73a8739511da4f8d255645e3c4bd361c3926ba99`.
The Lean program and proofs independently express its mathematical content,
using the source's arithmetic example and predicates. No source manuscript,
figures, tool code, or Isabelle proofs are copied. No author endorsement
is implied. Original Lean code is MIT OR Apache-2.0 under the repository license; its standalone package selects the Apache-2.0 option for the PaperLib metadata.

## Scope and map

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

## Reproduce

From repository root: `lake build TracerX2020` and
`lake env lean checks/TracerX2020.lean`. From this package: `lake build`.
Lean 4.36.0. The proof imports only Std; standalone metadata uses the repository’s PaperLib pin for its shared checking workflow.

The source PDF and its license evidence are archived in the shared provenance
snapshot documented in [the root reuse record](../../PROVENANCE.md#tracerx-fase-2020-worked-example-adaptation).
