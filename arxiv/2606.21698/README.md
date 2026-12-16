# Correct and Complete Symbolic Execution for Free

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package starts with the two substitution lemmas behind symbolic SOS. Both lemmas are proved. The rule format, transition systems, one-step coverage, syncrete bisimulation and the main correctness and completeness result remain to be formalized.

## Source & Attribution

- Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva, [*Correct and Complete Symbolic Execution for Free*](https://arxiv.org/abs/2606.21698v1), arXiv:2606.21698v1, 19 June 2026. The conference version appeared at [iFM 2024](https://doi.org/10.1007/978-3-031-76554-4_13).
- Copyright © the authors. The arXiv version is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- Sophie Smithburg’s AI-assisted Lean adaptation translates the definitions below, proves the lemmas by structural induction and checks the examples. No endorsement by the original authors is implied. This package is released under [Apache 2.0](LICENSE).

## Main Results

The declarations below live in [`Papers.arxiv_2606_21698`](Papers/arxiv_2606_21698/).

| Source | Module | Lean declarations |
| --- | --- | --- |
| §3 expressions, predicates, Boolean formulas and interpretations | `Substitution` | `Expr`, `Algebra`, `Formula`, `Predicates`, `Expr.eval`, `Formula.eval` |
| Definition 5, Lemma 1(i–ii) | `Substitution` | `after`, `eval_after`, `satisfies_after` |
| Definitions 3 and 6, Lemma 2 | `MetaSubstitution` | `concreteOutput`, `symbolicOutput`, `OccursIn`, `meta_substitution` |
| Examples 5 and 6 | `Example` | `Example.transform_initial`, `Example.eval_negation`, `Example.assignment_outputs` |

## Formalization Notes

Expression operators, predicates and logical connectives each have their own arity function. The terms use `Fin n` to index the arguments of an n-ary operator, including nullary constants. The substitution proofs work for arbitrary truth tables. The particular logical operators required for the full SOS rules can therefore be supplied later. The expression lemma permits different source and target variable sets so it applies to terms over pairs of state meta-variables and program variables.

For Lemma 2, the input substitutions need agree only on the state meta-variables that occur in the output. The proof tracks occurrences at expression leaves and uses `eval_congr` to justify that restriction directly. In Example 6 the output actually reads the input state, as shown by `Example.assignment_occurs`. The examples check that simultaneously doubling x and copying its old value to y sends (21, 0) to (42, 21), then assigning 0 − x gives (−42, 21). The additional test `Example.guard_changes` checks a formula whose truth value changes after substitution.

## Verification

From this directory, run `lake build`, `lake exe runLinter --no-build Papers.arxiv_2606_21698` and `lake exe axioms --root Papers`. The Lean modules here import only Lean core and each other.
