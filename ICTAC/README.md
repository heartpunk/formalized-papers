# ICTAC 2023

This package formalizes the WHILE fragment of the [conference paper](https://ebjohnsen.org/publication/23-ictac/23-ictac.pdf)
using the [authors’ Rocq submission](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136).
Expressions use natural numbers. Procedure calls and the results of §5, including Lemma 4, remain outside this package.

## Results for WHILE

| Paper | Port of the submission | Additional proofs in [Paper.lean](Paper.lean) |
| --- | --- | --- |
| Lemma 1 and Definition 1 | [`big_step_is_partial_function`](BigStep.lean) assumes pairwise disjointness | `lemma_one` proves that overlapping pieces are equal. `partial_function_unconditional` discharges the premise. |
| Theorem 1 | [`concrete_symbolic_correspondence`](BigStep.lean) proves graph equality without Lemma 1 | — |
| Lemma 2 | [`acc_subst_concat_comp`](Correspondence.lean) composes substitutions across trace concatenation | — |
| Lemma 3 | [`pc_concat_intersect`](Correspondence.lean) pulls the second condition back through the first substitution | — |
| Theorem 2 (§4.2) | [`small_to_big` and `big_to_small`](Correspondence.lean) give the forward map and existence of preimages | `theorem_two_injective` proves injectivity. `theorem_two` gives each nonempty piece a unique feasible canonical trace. |
| Proposition 1 | [`direct_if_trace` and `trace_if_direct`](Direct.lean) relate trace and direct execution | — |
| Corollary 1 | [`correctness`](Direct.lean) gives the concrete result of a satisfying direct execution | — |
| Corollary 2 (§4.3) | [`completeness`](Direct.lean) gives existence for each terminating input | `corollary_two` gives uniqueness of the substitution and path condition. |

For a fixed program, the bijection uses [`PHI`](Correspondence.lean) on traces
that reach `SSkip` from the empty trace and have a satisfiable path condition.
The target consists of pairs in `denot__S` with a nonempty precondition.
Empty pieces still belong to the underlying semantics when generated.

In Corollary 2 a fixed input selects one final pair among executions whose
path conditions it satisfies. Equality compares the substitutions as maps to
expression trees and the path conditions as Boolean syntax. The proof uses
direct execution because Proposition 1 compares path conditions by denotation.

## Provenance and checks

`import ICTAC` exposes the additional results under `ICTAC.Paper`.
The proofs adapt `IctacCheck.lean` by Claude (Opus 5.6) via @jtheory in
[issue #20](https://github.com/heartpunk/formalized-papers/issues/20).
The [Rocq comparisons](../checks/README.md#ictac-2023) cover the original
submission. The additional results are Lean proofs outside that inventory.
