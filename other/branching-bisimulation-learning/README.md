# Branching Bisimulation Learning

The development constructs an infinite matching path from local rank
conditions. It checks a learner on the integer program in Figure 4a,
derives all nine entries of Figure 4b and characterizes precisely the inputs
with both terminating and divergent executions. **The general CTL* transfer
theorem and the experimental solver implementation remain open.**

## Source & Attribution

Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
[Branching Bisimulation Learning](https://doi.org/10.1007/978-3-031-98685-7_8),
CAV 2025, LNCS 15934, pp. 161–184. The [Springer chapter](https://link.springer.com/content/pdf/10.1007/978-3-031-98685-7_8.pdf)
has SHA-256 `85553ecd2404a544f4b76912a1a0247364550b39398abe13fc6708634353c727`.
© The Authors 2025. See p. 184 for [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
This independent, AI-assisted adaptation translates mathematical facts and
the integer example into Lean. It adds proofs, a rank witness and an independent
learner replay. No endorsement is implied. Original code is MIT OR Apache-2.0.
The standalone package selects Apache-2.0.

Yannik Schnitzer's [CAV artifact v4](https://doi.org/10.5281/zenodo.15222266)
is a separate software and benchmark release. We neither import that software
nor claim correspondence to its implementation. The chapter license applies
to the chapter. No software license is inferred from it.

## Source obligations

Names below are in `Papers.branching_bisimulation_learning`.
In the last three rows, names are in the `Example` namespace.

| Printed locus | Lean declarations and scope |
| --- | --- |
| Definition 1, pp. 163–164 | `Path` uses all natural indices. `edgeOf` presents transitions by finite indices with duplicates. `initial` handles the initial predicate separately. The matching proofs work even without nonblocking, as they consume a given infinite path. No conversion from a cardinality proof to a chosen enumeration. |
| Definitions 2–4, pp. 165–166 | `Bisim` uses Lean's `Equivalence` and a supplied observation equality. `Cuts`, `Matches`, `covered` give two infinite splits into nonempty finite blocks and require every cross pair to be related. `ClassOf` names inhabited classifier fibers. Callers must restrict `initial` and `abstractStep` to these names to obtain the quotient. |
| §2 and Theorem 1, p. 167, cited [23] | Open. No general temporal syntax, satisfaction or transfer proof. |
| Theorem 2, p. 168, cited [65], equations 1–3 | `LocalRule`, `Move`, `block`, `flatten`, `assemble`, `selected`, `theoremTwo`. Full path result for natural ranks. Extension to arbitrary well-founded ranks remains open. |
| Theorem 3, p. 169, equations 4–7 | `psi`, `unfold_rule` prove finite substitution in both directions. `theoremThree` takes the equation 4 presentation. `selectFinite` executes the choice of move for decidable equivalence. |
| Definition 5 and Corollary 1, p. 170, equations 8–11 | `corollaryOne` proves the conclusion for each satisfying parameter pair of a label-preserving template. This pins the classifier to the witness of equation 11. Classes use `Fin m`. |
| Figure 3 and equations 12–15, pp. 171–172 | `accepts_iff`, `loop`, `checked`, `sound`, `search`, `challenge`, `fresh`, `piecewise`. Solver-independent success theorem plus executable list search. Class-specific ranks dispatch on the second argument of `combine`. In equation 10 the first argument may have left the class. No equivalence claim between fixed template families. |
| Equations 16–18, pp. 172–173 | `query`, `extraction`, `initial`. The absence of a state with all successors outside the class is equivalent to Definition 3's universal self-loop criterion. `query`, `abstractStep` and `extraction` accept raw names. An unused name has a vacuous self-loop. In Figure 4, `inhabited` proves that every name occurs. |
| Definition 6 and equation 19, pp. 173–174 | `Tree`, `Tree.run` implement general parametric binary decision trees. Fixed observations and a linear split are checked below. No automated layer growth, real coefficient synthesis or general affine lower-bound inference. |
| Figure 4a and Figure 5c, p. 175 | `next`, `tree`, `labels`, `rank`, `valid`, `figureFour` cover the two guarded updates, deterministic fallback, fixed observation, final classifier and path theorem over all integer pairs. |
| Figures 3 and 5, pp. 171, 175 | `learner`, `verifier`, `separates`, `complete`, `replay`, `learned` give an independent two-round run. Intermediate plots and solver traces are not reproduced. |
| Figure 4b and §6.1, pp. 175–176 | `inhabited`, `quotient`, `both_behaviors` show all three names occur, prove the exact edge relation, and prove the stated branching-time property directly on concrete infinite paths. |

Section 7's comparative experiments, benchmark results and model-checker
integration are outside the proof. The roster distinguishes prior results,
partial implementations and derived checks. No percentage is inferred from
declaration counts.

## Reading the construction

[Paths.lean](Papers/branching_bisimulation_learning/Paths.lean) uses the
lexicographic measure consisting of the diagonal rank at the left cursor
and the rank of the pending left successor against the right cursor. Left
stutters decrease the former, right stutters the latter. A simultaneous
step finishes a block. Both cuts advance, and successive endpoints agree.
[Learning.lean](Papers/branching_bisimulation_learning/Learning.lean)
uses classical choice only in `theoremTwo` to select one local witness for
an arbitrary relation. The unrestricted `theoremThree` inherits that
dependency. The finite classifier proof searches successor indices.

[Loop.lean](Papers/branching_bisimulation_learning/Loop.lean) needs only
the verifier's no-counterexample guarantee for soundness. Fuel exhaustion
and learner failure both return `none`. Neither proves infeasibility.
[Quotient.lean](Papers/branching_bisimulation_learning/Quotient.lean)
gives the query semantics without assuming an SMT encoding.

[Example.lean](Papers/branching_bisimulation_learning/Example.lean)
adds a self-loop after termination to respect nonblocking. Classes 0, 1, 2
name a, b, c. The learner first tries the threshold y ≥ x. Inputs (1,2)
and (1,1) disprove that split. Adding the pair selects y ≥ 2x on the
positive branch. The rank sums the nonnegative parts of the two y
coordinates. Its needed decreases occur in b. The verifier's one-pair
test is proved complete for these two candidates using a global proof
for the second. A sample alone could not certify that result.

## Reproduction

From the root use `lake build --wfail BranchingLearning` and
`lake env lean checks/BranchingLearning.lean`. From this directory use
`lake build --wfail`, `lake exe runLinter --no-build Papers.branching_bisimulation_learning`
and `lake exe axioms --root Papers`. Lean 4.36.0.
