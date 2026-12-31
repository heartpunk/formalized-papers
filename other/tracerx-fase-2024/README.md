# TracerX at FASE 2024

This independent Lean development covers §1 of the six-page competition
contribution. The chapter gives examples and an informal procedure.
It states no numbered theorem. The theorems below are our derived results.

## Source & Attribution

Arpita Dutta, Rasool Maghareh, Joxan Jaffar, Sangharatna Godboley and
Xiao Liang Yu, [TracerX: Pruning Dynamic Symbolic Execution with Deletion and
Weakest Precondition Interpolation (Competition Contribution)](https://doi.org/10.1007/978-3-031-57259-3_19),
FASE 2024, LNCS 14573, pp. 320–325. The [publisher PDF](https://link.springer.com/content/pdf/10.1007/978-3-031-57259-3_19.pdf)
has SHA-256 `180becd08452239fd6ba12da931baf567c4175e04d1ce2c4bbd0422097c17e4a`.
Page 325 identifies the chapter as © The Authors 2024,
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

We adapted the mathematical examples and turned the informal rules into
executable definitions. Counterexamples, disambiguations, repairs and proofs
are ours. No author endorsement is implied. No text, figures, implementation,
other proof development or later version was imported. Original Lean code
is MIT OR Apache-2.0. The standalone package selects Apache-2.0.

## Formalization Notes

### Weakest preconditions and examples

[Paths.lean](Papers/tracerx_fase_2024/Paths.lean) models finite trees of
total assignments and blocking assumptions over any state type. A weakest
precondition (WP) requires every feasible final state to meet the target.
A blocked path is therefore safe. This is a liberal precondition.
The satisfiability claim on pp. 321–322 needs a feasible witness. An
assumption that always blocks gives a true precondition even for a false
target (`blocked_target`). A state satisfying the precondition and actually
reaching a final state yields a target witness (`feasible_target`).

`path_exact` compares backward computation
with forward execution. `paths_complete` accounts for all feasible leaves.
`tree_exact` and `most_general` prove that the conjunction of all computed
path WPs is necessary and sufficient, and every sufficient predicate implies it.

[Examples.lean](Papers/tracerx_fase_2024/Examples.lean) uses unbounded
integers. We take the two displayed implications on p. 321 as cases
distinguished by the first guard, with the whole disjunction under its
positive case. This combines the implications by conjunction. Reading the
prose as a literal disjunction of implications instead gives a tautology
(`literal_disjunction`), because one antecedent is always false.

- The printed WP admits x = 4 and choices true, true, false. The result is
  26, exceeding 24. It excludes x = 5 and false, true, true, which yield 21.
  Both pass the opening assumption (`printed_fails`). `exact_bound` subtracts
  the three chosen increments from 24. `with_assumption` handles the earlier
  program point. Even after quantifying over admissible later choices the
  bounds for true and false are respectively 2 and 1 (`uniform_bound`).
- For the p. 322 assignment of z + 2 to x with target x ≤ 15,
  `assignment_exact` gives z ≤ 13. The printed x ≤ 13 permits x = 0, z = 14.
- For the guard x > z − 2 and target x > 0, the exact WP is the implication
  (`guarded_exact`). Forgetting x universally gives z ≥ 2 (`guard_uniform`).
  The printed z > 2 suffices but excludes z = 2. Retaining z = 5 is safe.

### Equation (1) and the pruning decision

[Interpolation.lean](Papers/tracerx_fase_2024/Interpolation.lean) computes two
readings of p. 322. `minimum` uses the literal minimum block count (one for a
nonempty conjunction). `connected` merges blocks when a new conjunct links
their variable lists. `blocks_members` proves preservation of conjunct
membership and `blocks_disjoint` proves pairwise disjoint variable lists
across blocks. The lists are supplied syntax annotations. We do not certify
them as semantic supports of arbitrary executable predicates.

`replace` retains the blocks touching the guard and discards blocks disjoint
from both guard and target. It replaces all remaining blocks collectively
with the target blocks disjoint from the guard. An absent group introduces
nothing. An empty replacement means true. These choices make the three cases
exclusive and resolve an unspecified correspondence between groups.

`learn` carries incoming contexts forward. It conjoins assumptions and
represents each assignment image as a single atom, a choice that can affect
grouping. `image_exact` and `substitute_exact` check the forward image and
backward substitution. `one_per_path` checks the number of summaries against
the paths generated from the whole tree. `candidate` conjoins those summaries.

[Comparisons.lean](Papers/tracerx_fase_2024/Comparisons.lean) tests the
result on the full three-bit state space.

- `connected_failure` starts with y and z true, assumes x and requires
  x = y together with z. Replacing both incoming blocks by z loses y.
  The new summary admits x true, y false, z true, violating the target.
  This refutes safety of this reading even with a nonempty replacement.
  On the same input `minimum_failure` groups the target as a single block
  touching x. No independent target block remains. Under the empty
  replacement convention the candidate is true and admits the same unsafe
  state. The checked method rejects pruning in both cases. These results
  establish no defect in either competition binary.
- `grouping_matters` witnesses different pruning decisions for the two
  grouping rules. `beyond_deletion` checks a genuine two-branch tree in
  which the computed method succeeds where **every** subset of the incoming
  conjuncts fails to combine safety and reuse. This demonstrates a possible
  advantage. The chapter characterizes deletion by subset selection without
  specifying a selection algorithm or promising universal dominance.

- Conversely, `deletion_can_win` starts from x and z, assumes x and requires
  z. Dropping x gives a sufficient subset. Both grouping rules retain x.
  Their candidates are safe but cannot subsume the fresh context z alone.
  Thus neither approximation universally dominates safe deletion summaries.
  The exact WP still dominates every sufficient summary by `most_general`.

`checked` is an independent finite-state repair. It checks that the candidate
covers the incoming context and suffices for the exact tree WP. Otherwise it
uses the original context if safe and reports failure if unsafe.
`checked_sound`, `checked_complete` and `prune_safe` justify returning and
reusing summaries for the same continuation. Each state space must enumerate
every value of its type. The exact WP checks do not depend on variable lists.

### Size of the path expansion

For the discussion on pp. 320–321, `tests n` unrolls n sequential tests of
independent input bits. Each arm advances to the next bit. `expansion_size`
counts exactly 2^n guarded disjuncts generated from the paths.
`all_tests_feasible` constructs a starting input for every path and desired
suffix. `single_result` and `expansion_exact` prove that this disjunction
agrees both with the tree WP and with testing the target on the remaining
input directly. Exponential expansion therefore supplies no intrinsic lower
bound on WP computation or minimal formula size. General computational
intractability remains open here.

The finite-state checker uses exhaustive
enumeration. The development does not model LLVM, the SMT backend,
competition scores, test generation or binary behavior. It uses only the
2024 chapter, independently of other TracerX publications.

## Reproduction

From the repository root run `lake build --wfail TracerX2024` and
`lake env lean checks/TracerX2024.lean`. In this directory use
`lake build --wfail`, `lake exe runLinter --no-build Papers.tracerx_fase_2024`
and `lake exe axioms --root Papers`. The package uses Lean 4.36.0.
