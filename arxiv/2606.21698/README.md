# Correct and Complete Symbolic Execution for Free

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This Lean 4 package derives concrete and symbolic transitions from the same structural operational semantics (SOS) rules. It proves that identity is a syncrete bisimulation and that the two models correspond along finite paths. The [formalization notes](#formalization-notes) explain the scope of one-step coverage at termination.

## Source & Attribution

- Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva, [*Correct and Complete Symbolic Execution for Free*](https://arxiv.org/abs/2606.21698v1), arXiv:2606.21698v1, 19 June 2026. The conference version appeared at [iFM 2024](https://doi.org/10.1007/978-3-031-76554-4_13).
- Copyright © the authors. The arXiv version is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- Sophie Smithburg’s AI-assisted Lean adaptation translates the definitions, supplies proofs and checks examples. No endorsement by the original authors is implied. This package is released under [Apache 2.0](LICENSE).

## Main Results

All declarations live in [`Papers.arxiv_2606_21698`](Papers/arxiv_2606_21698/).

| Source | Module | Lean declarations |
| --- | --- | --- |
| §3 expressions, predicates and Boolean formulas | `Substitution` | `Expr`, `Algebra`, `Formula`, `Predicates`, `Expr.eval`, `Formula.eval` |
| Definitions 1–2, rule format and specification | `Rules` | `Language`, `Program`, `Ref`, `Rule`, `Specification`, `targetOf` |
| Definitions 3 and 6, Lemma 2 | `MetaSubstitution` | `concreteOutput`, `symbolicOutput`, `OccursIn`, `meta_substitution` |
| Definition 4, concrete semantics | `Semantics` | `concrete`, `CStep`, `concrete_rule`, `deterministic` |
| Definition 5, Lemma 1(i–ii) | `Substitution` | `after`, `eval_after`, `formula_eval_after`, `satisfies_after` |
| Definition 7, symbolic semantics | `Semantics` | `symbolic`, `SStep`, `feasible_rule`, `realize_rule` |
| Proposition 1, one-step coverage | `Products`, `Coverage` | `finite_product`, `finite_successors`, `feasible_unique`, `coverage`, `coverage_enabled`, `terminal_boundary`, `nested_boundary` |
| Definition 8, Theorem 1 | `Bisimulation` | `Syncrete`, `step_correct`, `step_complete`, `identity_bisimulation` |
| §2 and Corollary 1 | `Paths` | `Path`, `concrete_path_unique`, `path_correct`, `path_complete`, `correctness`, `completeness` |
| Examples 1–3 and Figure 1 | `While` | `While.lang`, `While.rule`, `While.spec` |
| Examples 4 and 7 | `WhileExamples` | `While.abs_negative`, `While.abs_positive`, `While.abs_symbolic`, `While.abs_branch_step`, `While.abs_branch_feasible`, `While.abs_final` |
| Examples 5 and 6 | `Example` | `Example.transform_initial`, `Example.eval_negation`, `Example.assignment_outputs` |
| §7 displayed array and sampling rules | `Arrays`, `Sampling` | `Arrays.assignment`, `Arrays.ifRules`, `Arrays.sifRules`, `Sampling.rule`, `Sampling.sample_agreement`, `Sampling.sample_index` |

## Formalization Notes

### Terms and transitions

Arguments of an n-ary operator are indexed by `Fin n`. A rule may refer to any source program and to the targets of exactly those premises that progress. The input store and each premise output have separate names. Lemma 2 requires agreement only on names actually read by the conclusion. For example, simultaneously doubling x and copying its old value into y sends (21, 0) to (42, 21). Assigning 0 − x then yields (−42, 21).

The specification supplies both trigger polarities for every set of progressive premises. Definition 7 takes the full product of child outcomes, including infeasible ones. The conjunction retains every child's condition in index order. Conditions are syntax trees. We compare their truth at each valuation without assuming that differently grouped trees are equal.

### One-step coverage and termination

Proposition 1 states that distinct outgoing conditions are disjoint and that their disjunction is equivalent to the incoming condition. The second clause needs a convention about which sources count. The appendix treats constants as having two rules, while Definition 2 exempts the termination symbol ✓. As in the discussion following Definition 4, ✓ has no outgoing step. At (✓, id, ⊤) the outgoing disjunction is empty and hence false. `terminal_boundary` checks this case.

We allow ✓ anywhere in a closed term, following the inclusion of ✓ in Σ. If it occurs below a constructor, one of the required premise sets is empty. For instance, `While.seq_boundary` checks the raw term `seq skip ✓`. The second premise is required even though the conclusion ignores its result. This term is outside the ordinary While source grammar. As `nested_boundary` shows, neither transition system can step from it. The observation after Definition 4 that every program except ✓ has exactly one concrete successor therefore also depends on reserving ✓ for whole results. Under that convention, only the top-level case arises.

`Enabled p` means that p contains no ✓. The equivalence `concrete_rule` checks this domain against the concrete premise rule. For every source, `coverage` proves finiteness and pairwise disjointness. A valuation satisfies some outgoing condition exactly when it satisfies the incoming condition and the source is enabled. `coverage_enabled` gives the stated disjunction on this domain. No transition is added to a stopped program.

### Bisimulation and paths

Theorem 1 and Corollary 1 apply to all terms, including stopped ones. Each direction of the bisimulation matches an existing step. For correctness, satisfaction of the last condition suffices to recover every intermediate store and the unique concrete path from the same start of the same length. For completeness, every concrete path lifts to a symbolic path whose conditions all hold at the initial valuation. Paths include zero steps and finite prefixes of nonterminating executions. The paper leaves the choice of a search strategy open.

### Examples and extensions

The While instance uses integers and numbers its variables by natural numbers. Where Figure 1 omits a rule with trigger ¬⊤, we use the same conclusion as for ⊤. Example 7 shows the simplified conditional branches. Under the full premise product, choosing ¬⊤ for either the assignment or the skip makes the whole branch infeasible. `While.abs_branch_feasible` and `While.abs_final` check all trigger choices, recovering the two feasible transformations. `While.loop_once` also exercises both sequencing rules and both loop guards.

Section 7 sketches extensions. `Arrays` parameterizes the displayed rules by the operations for access, update, definedness, error and safe branching. `Arrays.assignment_guard` checks that the displayed test concerns the left-hand access alone. The model leaves array interpretations and error handling to the language designer. `Sampling` checks the simultaneous update and shift for a given stream and proves the single-rule index calculation under an explicit naming invariant. A probability law and preservation of that invariant across an extended language are outside these results.

## Verification

Run `lake build`, `lake exe runLinter --no-build Papers.arxiv_2606_21698` and `lake exe axioms --root Papers` here. The proof modules import only Lean core and each other. The pinned PaperLib dependency provides the standalone audit tools.
