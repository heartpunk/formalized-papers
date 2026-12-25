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
| Lemma 2.1 | `Shallow` | `shallow_sound` derives the triple with the calculated weakest precondition. We prove `exec_mono` independently. The induction for Lemma 2.1 avoids the prerequisite mentioned in §2.5. |
| Corollary 2.2 | `Shallow` | `vc_sound` derives the specified triple at each instantiation of a function’s argument patterns. |
| Figs. 5, 9–12, 19 | `World`, `Constraints`, `SolverBridge`, `Monads` | `Term.eval_sub`, `Arrow.compat`, `Tri.retract`, `Artifact.spec_iff`, `refine_bind`, `refine_choose`, `refine_guard` |
| §§3.5–3.6 | `Constraints`, `Postprocess` | `forall_unify`, `exists_unify`, `exists_distribute`, `exists_top`, `Tree.debug_transport`, `Tree.postprocess_sat`, `Tree.empty_polarities` |
| Figs. 6, 13 and §3.7 | `Defer`, `SumMaxLen` | `SumMaxLen.arithmetic`, `printed_of_reduced`, `symbolic_of_reduced`, `nil_reduces`, `summaxlen_adequacy` in the same namespace |
| Figs. 14–15 | `Heap`, `Symbolic` | `mem_picks`, `consume_frame`, `refine_consume`, `refine_check`, `refine_invoke` |
| Figs. 16–18 | `LinkedLists` | Finite-heap proofs of all five primitive contracts, four folding and unfolding lemmas, `appendloop_contract`, `append_contract`, `missing_open_cons_symbolic` |
| §4.1, Fig. 18 | `Append`, `ListModel`, `Spatial` | `AppendVC.loop_symbolic`, `append_symbolic`, `broken_symbolic`, `foreign_valid`, `append_return`, `append_total` |
| §3.7, §6.2 | `Defer`, `BooleanSolver` | `Deferred.defer_iff`, `BooleanSolver.artifact`, `pruned`, `fork` |
| Lemma 5.1 | `Symbolic`, `SolverBridge` | `refine_exec` relates the interpreters with arbitrary compatible continuations. `symbolic_sound` and `Artifact.vc_sound` imply shallow validity. |
| Lemma 6.1 | `Machine`, `Main` | `triple_steps`, `adequacy_pure`, `adequacy_closed`, `postprocessed_adequacy` cover arbitrary finite runs to a value. |
| Fig. 21 and §6.3 | `MinimalCaps` | `move_cursor`, `write_preserves`, `store_ok`, `store_safe`, `alias_example` and the three failure cases |
| Fig. 21 through the generator | `Store` | `MinimalCaps.StoreVC.symbolic`, `foreign_valid`, `returns`, `simulate`, `via_generator` |

## Formalization Notes

**Syntax and contracts.** Contexts and stores are typed products. A projection selects a variable. Pure symbols have total interpretations and substitution traverses their syntax. Administratively named subexpressions use `letE` with push and pop. `Surface` proves the weakest-precondition equations for sequencing, unary and binary operations, application, conditionals and sum cases, including effectful operands in left-to-right order. Products use projections and lists use the sum of nil and a head-tail pair. Repeated variables in argument patterns are allowed. A contract has a conjunction of pure constraints and a list of spatial chunks on each side. Extra logical parameters and output witnesses encode existentials. The final true continuation permits discarding unused chunks.

**Assignment result.** Fig. 4 returns unit. Fig. 8 passes the assigned value to the postcondition, as does the enclosing expression in the artifact’s `theories/Shallow/Executor.v`. Both rules are derived separately. `assign_discard` proves agreement when the continuation ignores the result.

**Solver interface.** `Printed.Spec` retains the outer biconditionals of Fig. 10. Read literally, an inconsistent query forces both failure and success with the original residual (`Printed.impossible`). Also, two non-entailed predicates need not agree pointwise (`Printed.entailment_insufficient`). The soundness proofs use the separate, inhabited result-indexed reading from `theories/Symbolic/Worlds.v`. `Artifact.spec_iff` proves equivalence with `Pointwise.Spec` in Lean. A failure certifies inconsistency. A successful answer must preserve satisfaction at each valuation satisfying the current path. The result-indexed contract is at `theories/Symbolic/Worlds.v:430–447`.

The authors later [reformulated `SolverSpec` in unification logic](https://github.com/katamaran-project/katamaran/commit/1cb36400d40dacc8f7634e77c090f9521d0c25db). In `theories/Symbolic/Worlds.v`, success requires logical equivalence after the triangular substitution and failure requires inconsistency. This supports the pointwise reading. The Lean comparison above still targets the pinned v3 artifact.

**What the solver can inspect.** Fig. 5 and `theories/Syntax/Terms.v:56` motivate explicit syntax. `Term.last` exposes the newest typed variable. `Atom.flag` expresses the same equality as a Boolean test against a literal. In the spirit of `theories/Symbolic/Solver.v:98–107,493–498`, `BooleanSolver.solve` evaluates singleton literal tests and eliminates a newest Boolean via a triangular substitution. The executor tests `pruned` and `fork` quantify over arbitrary branch bodies. Identity substitution preserves the newest variable through `Term.projectLast`. For a complete Boolean copy contract, `generated` checks the actual `VC` tree contains both eliminating substitutions with both residual trees in the empty context. `generated_valid` discharges the input-dependent postcondition. Other queries are deferred. Arbitrary Lean functions in `Term.app` remain opaque, including projections produced by substitution. The solver does not recognize general variable occurrences or implement the product and list unification of §3.7.

**Multiple constraints.** [Rounds](Papers/katamaran/Rounds.lean) follows v3 `theories/Symbolic/Solver.v:582–592,778–829`. A pass processes the tail first, transports the head through the resulting substitution and carries residual constraints through subsequent eliminations. The next pass receives the substituted world and the residual query separately. `generic_spec` proves the artifact contract for two passes, a user solver and two more passes. The concrete instance uses Boolean tests and a deferring user solver. `rejects` and `generated` exercise that schedule on a conflict and a contract with a residual predicate. For a single list pass, `valid_iff` proves exactly which constant body satisfies the generated VC and `shallow` applies soundness. These results leave the printed Fig. 10 discrepancy intact. The artifact's simplification and assumption passes remain outside this instance.

**Examples and simplification.** Instrumentation and pruning preserve satisfaction. Quantifier elimination and distribution are checked as individual rewrites. For `summaxlen`, the displayed arithmetic obligations discharge both Fig. 13 and the generated symbolic tree with the identity solver. `Deferred.defer_iff` proves equivalence of the generators with this solver for all contracts and expressions, including arbitrary spatial inputs and outputs. Its reverse search selects the witness to shallow consumption in the symbolic heap and passes the remaining frame to the continuation. This implies neither general completeness of verification nor triviality of postprocessed VCs.

**Linked lists.** Fig. 16 includes setfst. Its constructor is commented out in `test/LinkedList.v:110`. Lean retains the printed operation. For snd and setsnd, `pointer_cases` classifies all addresses. An invalid pointer gives `none` and no successful transition. The artifact gives an explicit error result and proves foreign progress (`test/LinkedList.v:282–307`). The Lean machine models successful steps only. The finite-heap allocator relation permits any fresh address, while the artifact picks one.

The two Fig. 18 bodies are expressions in the core language. As in v3 `test/LinkedList.v:425–448`, use `inl p` in the helper’s postcondition. The display prints a pointer where a nullable link is required. The v3 existential output lists are eliminated in the Lean contracts. `append_output` and `helper_output` check the corresponding final consumption for every heap. `open_nil_impossible` checks the unsatisfiable nil case of the open lemma (v3 lines 535–546). The helper opens the list, reads the tail, recurses or writes, then folds the list. Omitting `open_cons` invalidates the whole generated VC for every solver satisfying `Artifact.Spec`. `broken_input` realizes the counterexample's non-null singleton and empty second list on a finite heap.

`ListModel` interprets disjoint footprints using `PairAt` and `ListAt`. It proves `ForeignValid` for every external step of these bodies (snd, setsnd and three ghost calls), including arbitrary frames. Ghost operations leave memory unchanged. `spatial_return` applies the generator proof to any returning call with a frame. `append_runs` lifts the finite-heap append relation to actual machine steps. Thus `append_total` constructs a terminating execution on every pair of separated lists and obtains the concatenation from the VC. The remaining Fig. 16–17 operations retain their direct proofs.

In §4 the symbolic executor can avoid backtracking. Our `searchS` exhausts the choices. The artifact distinguishes exact and precise consumption from angelic search in `theories/Symbolic/Executor.v:1193–1291,1386–1387`. We do not reproduce those optimizations, the reflection results at `test/LinkedList.v:744–771`, or Table 1's other list programs (copy, length, reverse and reverseloop).

**MinimalCaps.** The Fig. 21 model uses four general registers, inclusive integer bounds, read-write permission and PC increment. `StoreVC.body` follows `case_study/MinimalCaps/Machine.v:286–299` with the pure cursor calculation inlined. Calls are verified at the primitive boundary. The PC and the general register file have separate exclusive chunks. `StoreVC.invariant` proves their conjunction equivalent to the displayed invariant. Reads require only the general registers. Updating the PC requires only the PC resource (`Contracts.v:241–255,290–300`). The PC value is existentially hidden inside its resource. The cursor lemma retains both safety facts and the write returns the destination's safety as in `Contracts.v:320–327,745–756`. This is a specialization of the resource interface. It allows the two registers to coincide. The proof derives preservation for all finite returns of this body, and simulates every successful `store` result with the same output and state. `alias_run` checks a concrete cyclic result with equal registers. As a negative control, `missing_move` proves that replacing the cursor lemma with a pure unit expression invalidates the VC for every pointwise-correct solver. Faults remain explicit in `store`. They have no successful primitive step here. We do not prove a converse simulation for faults.

The spatial deferral proof and Fig. 18 generator examples adapt the [PR9Check contribution in the review](https://github.com/heartpunk/formalized-papers/pull/9#issuecomment-7824050819). The memory interpretation and machine simulations are additional proofs.

**Adequacy and scope.** Section 6.1 specifies the shape of a step and states a pure-contract consequence. The Lean proof gives the printed language an explicit stack machine. Local stores, registers, memory and frames are distinct. An internal call takes a step to its body. Induction on the remaining trace length justifies recursive calls without assuming their contracts valid. Every internal function must pass its symbolic condition. Closed programs need no further semantic hypothesis. For open programs, `ForeignValid` requires a proof for every external operation, including any ghost primitive, in a model admitting exchange, empty ownership and discard. These are the external obligations described in §6. The result concerns executions that return a value. It gives no termination guarantee.

The treatment of §6 is an independent model for the article’s mathematics. The full µSail frontend, Iris machinery, optimized solver, ISA functions beyond the displayed store example, and empirical timings and path counts are implementation or evaluation material. This package makes no equivalence claim about the entire artifact.

## Checks

Use the pinned Lean 4.36.0 toolchain and PaperLib revision in this directory.

```sh
lake build
lake exe runLinter --no-build Papers.katamaran
lake exe axioms --root Papers
```

The proof files import only Lean core and sibling modules. PaperLib supplies the audits. The namespace audit in `checks/Katamaran.lean` enforces the package’s subset of the standard Lean axioms.
