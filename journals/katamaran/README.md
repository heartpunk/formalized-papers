# Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)

This Lean 4 formalization follows the published ICFP 2022 article. It proves the four numbered results for the paper’s typed core language. The [entry point](Papers/katamaran/Main.lean) combines the symbolic verification conditions, postprocessing, solver obligations, and finite-run partial correctness.

## Source & Attribution

- Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese, [*Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)*](https://doi.org/10.1145/3547628), *Proceedings of the ACM on Programming Languages* **6**, ICFP, Article 97, August 2022, pp. 1–31. The [project’s published PDF](https://katamaran-project.github.io/articles/2022-08-symbolic-execution-vcgen.pdf) has SHA-256 `6d75fb7fd1e3410c7ac881d934efa3b2fa6e98cec4e40d0ba7edf075561aad8d`.
- Copyright © 2022 the authors. The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and supplied [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5). Sophie Smithburg’s AI-assisted adaptation introduces typed Lean definitions, proofs, and examples under [Apache 2.0](LICENSE). No endorsement by the authors is implied.
- The authors’ [ICFP artifact, Zenodo v3](https://zenodo.org/records/6865817), July 20, 2022, contains Katamaran 0.2.0 under BSD-2-Clause. The source archive `icfp22-aec-paper-13-katamaran-sources.tar.zst` has SHA-256 `4b62e4d81236c67893560285c86081baad0a559470f842035675b473fbd00a09`. We consulted the source and `ARTIFACT.md` for comparison. The package contains independent Lean proofs and requires no Rocq build.

## Main Results

Names are relative to [`Papers.katamaran`](Papers/katamaran/).

| Article | Module | Checked statements |
| --- | --- | --- |
| Figs. 1–4, 7–8 | `Shallow`, `Surface`, `Assignment` | `exec`, `invoke`, `bool_variants`, `Triple`, `Surface.widen_exec`, `Surface.branch_triple`, `Triple.assignUnit`, `Triple.assignValue` |
| Lemma 2.1 | `Shallow` | `exec_mono` and `shallow_sound` derive the triple with the calculated weakest precondition. |
| Corollary 2.2 | `Shallow` | `vc_sound` derives the specified triple at each instantiation of a function’s argument patterns. |
| Figs. 5, 9–12, 19 | `World`, `Constraints`, `SolverBridge`, `Monads` | `Term.eval_sub`, `Arrow.compat`, `Tri.retract`, `Artifact.spec_iff`, `refine_bind`, `refine_choose`, `refine_guard` |
| §§3.5–3.6 | `Constraints`, `Postprocess` | `forall_unify`, `exists_unify`, `exists_distribute`, `exists_top`, `Tree.debug_transport`, `Tree.postprocess_sat`, `Tree.empty_polarities` |
| Figs. 6, 13 and §3.7 | `Defer`, `SumMaxLen` | `SumMaxLen.arithmetic`, `printed_of_reduced`, `symbolic_of_reduced`, `nil_reduces`, `summaxlen_adequacy` in the same namespace |
| Figs. 14–15 | `Heap`, `Symbolic` | `mem_picks`, `consume_frame`, `refine_consume`, `refine_check`, `refine_invoke` |
| Figs. 16–18 | `LinkedLists` | All five primitive contracts, four folding and unfolding lemmas, `appendloop_contract`, `append_contract`, `missing_open_cons_symbolic` |
| Lemma 5.1 | `Symbolic`, `SolverBridge` | `refine_exec` relates the interpreters with arbitrary compatible continuations. `symbolic_sound` and `Artifact.vc_sound` imply shallow validity. |
| Lemma 6.1 | `Machine`, `Main` | `triple_steps`, `adequacy_pure`, `adequacy_closed`, `postprocessed_adequacy` cover arbitrary finite runs to a value. |
| Fig. 21 and §6.3 | `MinimalCaps` | `move_cursor`, `write_preserves`, `store_ok`, `store_safe`, `alias_example` and the three failure cases |

## Formalization Notes

**Syntax and contracts.** Contexts and stores are typed products. A projection selects a variable. Pure symbols have total interpretations and substitution traverses their syntax. Administratively named subexpressions use `letE` with push and pop. `Surface` proves the weakest-precondition equations for sequencing, unary and binary operations, application, conditionals and sum cases, including effectful operands in left-to-right order. Products use projections and lists use the sum of nil and a head-tail pair. Repeated variables in argument patterns are allowed. A contract has a conjunction of pure constraints and a list of spatial chunks on each side. Extra logical parameters and output witnesses encode existentials. The final true continuation permits discarding unused chunks.

**Assignment result.** Fig. 4 returns unit. Fig. 8 passes the assigned value to the postcondition, as does the enclosing expression in the artifact’s `theories/Shallow/Executor.v`. Both rules are derived separately. `assign_discard` proves agreement when the continuation ignores the result.

**Solver interface.** `Printed.Spec` retains the outer biconditionals of Fig. 10. Read literally, an inconsistent query forces both failure and success with the original residual (`Printed.impossible`). Also, two non-entailed predicates need not agree pointwise (`Printed.entailment_insufficient`). The soundness proofs use the separate, inhabited result-indexed reading from `theories/Symbolic/Worlds.v`. `Artifact.spec_iff` proves equivalence with `Pointwise.Spec` in Lean. A failure certifies inconsistency. A successful answer must preserve satisfaction at each valuation satisfying the current path. An identity solver and a variable-eliminating answer illustrate this interface.

**Examples and simplification.** Instrumentation and pruning preserve satisfaction. Quantifier elimination and distribution are checked as individual rewrites. For `summaxlen`, the displayed arithmetic obligations discharge both Fig. 13 and the generated symbolic tree with the identity solver. `Deferred.defer_valid` proves the latter lifting step for calls requiring no spatial inputs and an enclosing contract promising no spatial outputs. No general completeness of verification is claimed.

The linked-list contracts are proved directly on a finite heap with disjoint footprints and an explicit frame. Ghost operations are spatial lemmas. We make the injection `inl p` explicit in the helper’s postcondition, as in its precondition and the v3 `test/LinkedList.v`. Omitting `open_cons` fails both the shallow and symbolic chunk search. The Fig. 21 model uses four general registers, integer addresses, inclusive bounds, a read-write permission check, and a PC increment. Safety holds at every finite dereference depth. The proofs allow the source and base registers to coincide.

**Adequacy and scope.** Section 6.1 specifies the shape of a step and states a pure-contract consequence. The Lean proof gives the printed language an explicit stack machine. Local stores, registers, memory and frames are distinct. An internal call takes a step to its body. Induction on the remaining trace length justifies recursive calls without assuming their contracts valid. Every internal function must pass its symbolic condition. Closed programs need no further semantic hypothesis. For open programs, `ForeignValid` requires a proof for every external operation, including any ghost primitive, in a model admitting exchange, empty ownership and discard. These are the external obligations described in §6. The result concerns executions that return a value. It gives no termination guarantee.

The treatment of §6 is an independent model for the article’s mathematics. The full µSail frontend, Iris machinery, optimized solver, ISA functions beyond the displayed store example, and empirical timings and path counts are implementation or evaluation material. This package makes no equivalence claim about the entire artifact.

## Checks

Use the pinned Lean 4.36.0 toolchain and PaperLib revision in this directory.

```sh
lake build
lake exe runLinter --no-build Papers.katamaran
lake exe axioms --root Papers
```

The proof files import only Lean core and sibling modules. PaperLib supplies the audits. The checked declarations use `propext` and `Quot.sound`, with no admissions or custom axioms.
