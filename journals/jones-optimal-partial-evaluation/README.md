# Jones-Optimal Partial Evaluation by Specialization-Safe Normalization

**Partial formalization.** No implementation of the paper’s mix or proof of Jones-optimality yet.

## Source & Attribution

Matt Brown and Jens Palsberg, [PACMPL 2, POPL, Article 14 (2018)](https://doi.org/10.1145/3158102).
Copyright © 2018 the authors. [Crossref](https://api.crossref.org/works/10.1145/3158102)
records [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the version of record.
Provided without warranties. No endorsement implied. The Lean proofs and indexed syntax are
new adaptations. The [53-page author copy](https://web.cs.ucla.edu/~palsberg/paper/popl18-full.pdf)
includes appendices A–E and a personal/classroom copying notice on page 1. Its SHA-256
bda8e41344405db77a015166dcb122cf621ac77f9b357af624487ab96c315115
also matches the full PDF linked by the [artifact site](http://compilers.cs.ucla.edu/popl18/).
No independent CC grant for the appendices was established. No manuscript is included.

## Main Results

Names are relative to Papers.jones_optimal_partial_evaluation.

| Pages | Paper | Lean coverage |
| --- | --- | --- |
| 3 | Definition 2.1 | PartialEvaluator in Projections |
| 4 | Figure 1 | compile, compiler, generator, fourth, mixpoint |
| 4 | Figure 2, Definition 2.2 | MogensenSpec (specification only), SelfInterpreter |
| 5 | Figure 3, Definition 2.4 | Calculus defines CBV, Run, TimeCBV and proves cbv_unique, run_unique |
| 5 | Figure 4 | Church.pre, rep, u, pre_normal, rep_normal, u_normal, decode, interprets, selfInterpreter |
| 6 | Figure 5 | Numerals.original, not_printed, specialized, example_slowdown |
| 7 | Definitions 3.1–2, Theorem 3.3 | Safe, Strong, normalization_bound, cbv_bound |
| 8 | Figures 6–7 and Definition 4.1 | Affine.A, Eval, Cost |
| 9 | Figures 8–9 | Affine.Split, WF, SSR, Red |
| 10–11 | Corollary 4.6 | Affine.Printed46 refuted by speed_loss and refute46 |
| 11 | Figure 11 | Affine.uses, mark, annotate, erase, Specializes, erase_annotate |
| 11, 41 | Lemma 5.1 | Affine.cost_iff by erase_eval and reflect_eval |
| 30–31 | NP-1–6, A.1–A.3 | Affine.Par, SSR.parallel, Par.serial, Par.invert |
| 31–32 | A.4–A.6 | Par.subst, Par.replace, plug_plug |
| 32–33 | A.7 | diamond |
| 10, 33 | Theorem 4.3, Corollary 4.4 | confluent, unique |
| 10, 35 | Theorem 4.2 | preservation |
| 34–35 | B.1–B.6 | decompose, WF.mono, spare, sub, ordinary_beta, affine_beta, value |
| 36–37 | B.7–B.10 | delay, SSR.subst_value, SSR.subst_arg |
| 33, 39 | Figure 22, B.14–B.16 | Weak, Prefix, Weak.cbv, Prefix.cbv, Prefix.bound |

## Formalization Notes

Definition 2.1 supplies selected witnesses. The first three rows retain the conditional
normalization clause and the double quotations. The fourth follows directly from the two
third-row equations. An arbitrary output satisfying only a conversion equation need not
identify the selected witness without information about the representation.
Theorem 3.3 compares a given reachable normal form using confluence. No totality is inferred.
TimeCBV is a graph of finite runs. NoSlowerCBV requires a matching run only when the
original terminates. Variable indices count intervening lambdas. Modes annotate occurrences
and binders. Substitution acts on the index. On well-formed syntax the binder determines
the mode. The annotation pass counts nested references twice to reject them for affine use.
The round trip does not prove well-formedness or maximality.

The indexed syntax Affine.Expr carries Agrees, which enforces binder modes and permits
arbitrary usage counts. Raw trees A support structural recursion. Agrees.substitute,
SSR.agrees and Red.agrees prove that reduction stays within the syntax. The counterexample
still inhabits this syntax (scoped_loss). Figure 8 adds the separate affine-use restriction.

Appendix A.6 prints a on both sides, while its proof uses a′ on the right.
Par.replace proves the former without using a parallel step of a. Par.subst proves
the stronger conclusion using a parallel step for a and the allowed argument cases
of A.4–A.6. At an unlimited variable redex, substitution of a value turns NP-5
into NP-4. For A.7 the proof joins both reducts at a common parallel development,
factoring the application cases by whether the original root can contract.

- Page 6. The printed costs are 82 and 89. With the literal Figure 5 terms and Figure 3
  rules the original program takes 91 steps. A computed common beta normal form of g
  and u applied to the representation of g takes 99 steps on the same input. The kernel
  checks both runs and rules out the printed costs for these terms by determinism.
  The search limit of 100 is only for constructing the concrete normal form witness.
  No general uniqueness of beta normal forms is claimed here.
- Page 8, eta discussion. For I the identity, applying λy.λx.(I I) x to I takes one step.
  Applying λy.I I to I takes two (eta_cost). This concerns unrestricted contextual eta,
  leaving the paper’s value example intact.
- Pages 10–11. Corollary 4.6 checks p while reducing e. Take p to be identity and e to
  apply an affine duplicator to I (I I). SSR-4 duplicates two steps of work, saving one.
  With argument I the cost increases from five to six. The proof invokes Theorem 4.5
  on e x, which requires well-formedness of that application. A repaired theorem is open.
- Page 11. With δ = λx.x x, δ δ is closed after annotation (omega_closed). Its only SSR
  successor is itself (omega_only), so no_specialization rules out a total NF operator.

## Empirical coverage

The [author ZIP](http://compilers.cs.ucla.edu/popl18/popl18-artifact.zip) has SHA-256
4a7d05225aa9bc247067425fa20b194cf183687157f344941585abb9d0392e6a.
LICENSE and FOmegaMuI.cabal identify MIT, copyright 2014, 2015 Matt Brown.
No code was imported or executed. Tables 2–7 (pages 22–24) remain empirical.
The authors describe the Stack setup and resource requirements (up to 80 GB) on their site.
JonesOptimality.sh selects bb, ms and db under CBV, NormalOrder and MemoNormalOrder.
Futamura.sh 2 uses Ackermann, cube and factorial for each interpreter and strategy.
Argument 3 selects the three interpreters and 4 selects the self-generation fixture.
The reporters in JonesOptimality.sh and Futamura.sh count the first observation twice when computing the mean
(initialization and the unconditional action both include it). This warrants checking the
raw measurements before using those summaries. No benchmark numbers have been reproduced.

## Open work

Pages 1–7 still lack Table 1, Definition 2.3, some motivating examples.
Pages 8–13 lack safety, annotation correctness, the specializer,
the remaining interpreters and all Jones-optimality proofs. Pages 14–21 lack the typed
calculus, encodings, implementation and projections. Pages 22–29 have no mechanized
experiments or related-work results. Appendices A–E (pages 30–53) remain open apart
from A.1–A.7, B.1–B.10 and the cost correspondence above. This inventory covers implemented declarations only.
