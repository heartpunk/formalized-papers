# Formalization of `compositional-symbolic-por`

> This formalization is of the specific version of the work recorded in [`formalization.yaml`](formalization.yaml). The author(s) may have revised or updated the work since then or published a newer version elsewhere. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen, [*Compositional Correctness and Completeness for Symbolic Partial Order Reduction*](https://doi.org/10.4230/LIPIcs.CONCUR.2023.9), CONCUR 2023, LIPIcs 279, article 9, pp. 9:1–9:16, published 7 September 2023. The [proceedings PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.9/LIPIcs.CONCUR.2023.9.pdf) has SHA-256 `1142b7aa849139e0ee392bfa1aada6972b10c55a41164b092632ff745a1aa6ab`.

© the paper's authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean adaptation by Sophie Smithburg (heartpunk) with OpenAI Codex changes the notation, supplies independent proofs and checks the examples against the printed rules. It is released under [Apache 2.0](LICENSE), without warranty or author endorsement. Review is by agents. This is a paper-first development. We compared the authors' [CONCUR23 Coq source](https://github.com/Aqissiaq/symex-formally-formalized/tree/4027320f2f8b9ee23e76fe6bca7642b194e0cde9) by inspection. The Lean proofs are independent. We did not build or import Coq or verify the tree against the [Zenodo archive](https://doi.org/10.5281/zenodo.8070170). Coq file references below use that pinned tree.

## Main Results

Import [Main.lean](Papers/compositional_symbolic_por/Main.lean). All declarations below are relative to `Papers.compositional_symbolic_por`. The central result `total_bisim` relates symbolic partial order reduction (POR) to direct concrete execution. A feasible symbolic execution has a matching concrete run. Every concrete execution has a feasible symbolic counterpart. Both end with the same residual statement and the stores agree under the initial valuation.

| Source | Lean declarations | Coverage |
| --- | --- | --- |
| Definitions 2.1–2.10 and Figures 2–3 | `Stmt`, `Trace`, `finalSub`, `finalVal`, `Context`, `SHead`, `CHead`, `Under`, `pc` | Arithmetic and Boolean expressions, traces, two transition systems and path conditions. |
| Lemma 2.11, Definition 2.12, Theorem 2.13 | `feasible_prefix`, `Abstracts`, `direct_bisim` | Feasibility propagates backwards. The abstraction is preserved in both directions. |
| Corollaries 2.14–2.15 | `Printed.corollary_2_14`, `Printed.direct_empty`, `direct_correct`, `direct_complete` | Literal equality checked separately from the Definition 2.12 result. |
| Definitions 3.1–3.2, Lemma 3.4, Theorem 3.5 | `symbolic_equivalence`, `concrete_equivalence`, `sym_transport`, `con_transport`, `abstraction_congruence` | Permutations, extensional store equality, logical path equivalence and transport of abstraction. |
| Definition 3.7 and Theorem 3.8 | `Free`, `FreeWrites`, `Reorder.least`, `reorder_sym`, `reorder_con` | Adjacent interference-free swaps generate a subrelation of the corresponding semantic equivalence. |
| Definition 4.1, Theorem 4.3 and Corollary 4.4 | `por_iff`, `symbolic_por_bisim`, `concrete_por_bisim`, `symbolic_por_runs`, `concrete_por_runs` | Both directions for one step and for finite runs of either system. |
| Theorem 5.1, Corollaries 5.2–5.3 | `por_bisim`, `Printed.corollary_5_2`, `Printed.por_empty`, `por_correct`, `por_complete` | Symbolic and concrete POR compose. The same prefix qualification applies to 5.2. |
| Theorem 5.4, Corollaries 5.5–5.6, Figure 4 | `total_bisim`, `total_correct`, `total_complete`, `diagram` | Symbolic POR versus direct concrete execution. All four runs in the diagram can be chosen together. |
| Sections 5.1–5.2 | `Bisim.reduce_symbolic`, `Bisim.reduce_concrete`, `por_of_subrelations`, `total_of_subrelation`, `if_bisim_runs` | Composition under transport assumptions and specialization to independent swaps. |

## Formalization Notes

### The initial valuation in Corollaries 2.14 and 5.2

[Printed.lean](Papers/compositional_symbolic_por/Printed.lean) keeps the literal equalities. Definition 2.12 evaluates the entire final symbolic substitution in the **original** valuation. Both corollaries evaluate it in the valuation **after the incoming concrete trace**. These can differ.

The discrepancy is in the printed corollaries. The authors already use the original valuation in [TraceSemantics.v, correctness](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/TraceSemantics.v#L204-L208) and [PartialOrderReduction.v, POR_correctness](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/PartialOrderReduction.v#L335-L340). See `direct_correct` and `Artifact.both_runs` for those semantics.

Take an all-zero store and execute the assignment in `(x := x + 1) ; skip`. This reaches `skip ; skip` with an increment in both prefixes. There is a further, positive-length reduction to `skip`. It records no new write. The concrete value is 1, but substituting the whole increment into that already updated store yields 2. `Printed.reachable`, `Printed.por_reachable`, `Printed.double_count` and `Printed.admin_por` rule out a different successful witness, including a POR representative.

- The printed formulas hold when the incoming concrete trace leaves the starting store unchanged, in particular for Figure 4's empty traces. See `Printed.direct_fixed` and `Printed.por_fixed`.
- The finite-run results `direct_correct` and `por_correct` use Definition 2.12 for arbitrary abstracted prefixes. Theorems 5.1 and 5.4 and Corollaries 5.5–5.6 keep their stated conclusions.
- [Continuation.lean](Papers/compositional_symbolic_por/Continuation.lean) is a separate interpretation. `Continuation.direct` applies only the new symbolic suffix to the incoming concrete store. `Continuation.reduced` first recovers an equivalent trace with the required prefix. No printed transition rule is changed.

### Worked examples and notation

- **Example 2.9.** With the variable names consistently lowercased, `Examples.example_2_9` checks the opening trace, including the implicit parallel cleanups. The final display instead writes to z, which this program cannot do. `Examples.last_display_impossible` checks that separate display. `Search.terminals_sound`, `Search.terminals_complete` and `Examples.bound` make the search exhaustive for this program. The bound includes silent steps. After removing duplicate traces, Figure 3 admits 24 terminal symbolic traces, including both guard polarities. The all-3 valuation makes 12 feasible. The separate `adjacent_count` calculation gives six only after filtering for the negative test immediately followed by its assignment. Figure 3 allows interleaving there.
- **The display and “five other” traces.** As suggested in [the review of PR 15](https://github.com/heartpunk/formalized-papers/pull/15#issuecomment-7807020343), both may belong to another program. [PORExamples.v:150–275](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/PORExamples.v#L150-L275) lists six executions of `y := x || z := x || x := 2`. Its fifth is exactly the final display. `Artifact.count`, `Artifact.all_orders` and `Artifact.last_display` prove distinctness, exhaustiveness and reachability under both groupings. This explains the numerical match. How the display came to appear in Example 2.9 remains conjectural.
- **Examples 3.3 and 3.6.** Both copy orders are equivalent. At y and z, Definition 2.6 gives the incoming substitution's image of x. Reading the displayed x as a literal variable is valid exactly when the substitution fixes x (`Printed.example_3_3_iff`, `Printed.example_3_3_literal`). The concrete formula uses the incoming value of x. `writes_abstract` proves the assignment-only statement. For a trace with guards, `assignments_iff` shows that erasing the tests gives abstraction exactly when the path is feasible.
- **Example 4.2.** `Examples.orders`, `Examples.example_4_2` and `Examples.concrete_choice` show how the next step can use the other representative after the two independent writes. `Examples.dependent_but_commuting` checks the direction of the inclusion in §3.1. An identity write and a test reading that variable commute even though they fail the syntactic independence criterion.
- In Theorem 2.13 the initial trace subscripts in the lead-in appear reversed relative to the step clauses. The Lean statement follows the typed clauses. In `TraceSemantics.v:192–198`, Coq takes the concrete trace first in `is_abstraction`. Lean takes the symbolic trace first. On p. 9:10, correctness goes from reduced to direct (`Reduction.toDirect`) and completeness goes from direct to reduced (`Reduction.toReduced`). Corollary 4.4 on p. 9:11 reverses these labels for both systems.

### Comparison with the authors' Coq development

[PartialOrderReduction.v](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/PartialOrderReduction.v#L21-L22) (lines 21–22 and 153) omits the permutation condition of Definitions 3.1 and 3.2. `Artifact.SameS` retains equality for every incoming substitution and Boolean path agreement at every valuation (`sameS_iff`). `Artifact.SameC` retains equality for every initial valuation. [Artifact.lean](Papers/compositional_symbolic_por/Artifact.lean) proves strict inclusion even for steps. Both systems can clean up `skip ; skip`, but only the artifact can drop the incoming event `x := x` in that step (`includes_symbolic`, `includes_concrete`, `extra_symbolic`, `extra_concrete`).

- `Artifact.sym_reduction` and `Artifact.con_reduction` recover both directions of the artifact's one-step comparisons. Applying `Reduction.run` permits equivalent initial traces, including the identical prefixes used in its run corollaries.
- `Artifact.both_runs` compares the two artifact POR systems. `Artifact.total_runs` compares symbolic artifact POR with direct concrete runs. Both retain the feasibility premise in the symbolic-to-concrete direction.
- For `InterferenceFreedom.v` (135, 247, 433–end), `Reorder` implements the adjacent exchanges of `Traces.v:73–80`. See `symbolic_if_runs`, `concrete_if_runs`, `if_bisim_runs` and `Artifact.if_total_runs`.
- [ArtifactExamples.lean](Papers/compositional_symbolic_por/ArtifactExamples.lean) follows `Expr.v:37–39` (X, Y, Z denote lowercase strings) and `Parallel.v:52–54` (right nesting). `branch_orders` and `branch_switch` check both schedules and the switch at the guard in `PORExamples.v:18–114`. `par_simple_steps` and `par_simple` check the four writes and the precise order of silent cleanups (116–147). `first_if` checks independence and the first trace under the interference-free POR imported at line 276.

Definition 2.10 conjoins the previous path condition with the new substituted guard. [Traces.v:127–132](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/Traces.v#L127-L132) reverses these operands. `Artifact.rocqPC` preserves this order. `pc_syntax` separates the trees on a single false test. `rocqPC_eval` proves Boolean equality for every valuation and trace, and `sameS_rocq` recovers the artifact's path equivalence using that tree.

#### Contexts and independence parameters

The §5.2 snippet on p. 9:13 binds `is_cont` but tests `is_context C` in the premise. The authors' [TraceSemantics.v:26–29](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/TraceSemantics.v#L26-L29) tests the supplied predicate. [Direct.lean](Papers/compositional_symbolic_por/Direct.lean) implements that reading as `ContextRed`, currying the configuration pairs and keeping both types, the head relation and the predicate arbitrary. The same function surrounds both endpoints. `Matches.liftContext` transports head simulations for any shared predicate. `under_iff` proves that the function grammar `IsContext` gives exactly the existing Figure 3 relation `Under`. The direct and reduced simulations use this bridge.

The distinction is observable. In [ArtifactSupport.lean](Papers/compositional_symbolic_por/ArtifactSupport.lean), `rejects_all` rules out every step for an empty predicate. With the constant function returning skip, `predicate_matters` turns parallel cleanup into a skip self-loop and rules that step out for Figure 3. Composition and injectivity are proved for the grammar alone.

[Independence.lean](Papers/compositional_symbolic_por/Independence.lean) separates the local laws of [Traces.v:160–225](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/Traces.v#L160-L225). Commuting writes suffice for accumulated substitutions. The path proof additionally uses symmetry and stability of a test under a permitted write. Concrete writes must commute under evaluation. `Artifact.generic_runs` derives both directions for finite runs from these local conditions, allowing distinct symbolic and concrete generators. The paper's read/write test discharges the laws in `reorder_sym` and `reorder_con`.

**Extension beyond Definition 3.7.** [Exchange](Papers/compositional_symbolic_por/Exchange.lean) tests the local laws on both orientations of a single pair. `criterion` and `laws` characterize the greatest symmetric generator satisfying those laws. It includes every syntactically free pair and also permits, for example, swapping `x := x` with `x := 0`. The latter pair fails the paper's write/write test. `runs` uses the maximal symbolic and concrete generators together. These results give no decision procedure. They concern the local laws, without claiming maximality among every possible semantics-preserving reduction.

The direction of the guard law matters. Without symmetry, permitting a test before a write evades that law. In `orientation`, testing 1 ≤ x before setting x to zero succeeds from x = 1, while the reversed order is infeasible.

#### Source inventory

The eight files listed in the [pinned _CoqProject](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/_CoqProject) contain 128 declarations beginning with Lemma, Theorem, Corollary, Fact, Example or Global Instance, ignoring indentation. This counts source entries, including repeated statements and example data. Definitions and notation are outside the count. The table groups corresponding results by source order. Several are projections, specializations or applications of one Lean theorem. It records a manual comparison, without a machine-checked translation between proof assistants.

| Source and entry count | Lean evidence |
| --- | --- |
| Expr.v (0) | `Expr`, `Guard`, lowercase variables in `ArtifactExamples`. |
| Maps.v (12) | Lines 27–55 use `Artifact.apply_empty`, `update_eq`, `update_neq`, `congrFun`, `update_shadow` and `set_comm`. Lines 81–156 use `expr_id`, `guard_id`, both `eval_sub` proofs, `realize_set` and `comp_id`. |
| Traces.v (16) | Lines 21–68 use constructor injectivity and disjointness, the equations of `Trace.cat`, `Artifact.empty_cat`, `cat_assoc`, `last_event` and `grows` in both orientations. Lines 83–92 use `reorder_equivalence` and `Reorder.snoc`. Lines 173–223 use `Reorder.acc_subst`, `Reorder.symbolic` and `Reorder.concrete`. `applyTrace` also covers the event-wise substitution at line 153. |
| Parallel.v (6) | `IsContext.comp` and the five conjuncts of `Artifact.disjoint`. |
| TraceSemantics.v (9) | `ContextRed.under`, `IsContext.injective`, `feasible_prefix`, `direct_prefix`, both projections of `direct_bisim`, that bisimulation itself, `direct_correct` and `direct_complete`. |
| PartialOrderReduction.v (31) | Lines 25–262 use `Artifact.symbolic`, `concrete`, `SameS`, `SameC`, their `snoc` laws, head transport lifted by `Matches.context` and `Matches.run`, `sym_reduction`, `con_reduction` and `Reduction.run`. Lines 284–end use `congr`, `both`, `por_prefix`, `both_runs`, `total` and `total_runs`. Both versions of the final corollaries project the same two directions. |
| InterferenceFreedom.v (33) | Lines 59–144 and 250–270 use `Free.symm`, `Expr.ignore`, `Guard.ignore`, `swap_writes`, `Artifact.eval_ignore`, `reorder_sym` and `reorder_con`. Line 130 equates identical expressions. `Artifact.increment` computes the repeated increment and shows it conflicts with itself. For the step and run results use the two reorder transports, `reduction_of_transport`, `symbolic_if_runs`, `concrete_if_runs`, `abstraction_congruence`, `por_of_subrelations`, `por_prefix_of_subrelation`, `if_bisim_runs`, `total_of_subrelation` and `Artifact.if_total_runs`. |
| PORExamples.v (21) | Lines 18–114 use `branchProgram`, `branch_orders`, string inequality and `branch_switch`. Lines 116–147 use `par_simple_steps` and `par_simple`. Lines 150–275 use `copies`, `six`, `count` and `all_orders`. Lines 278–end use both conjuncts of `first_if`. |

The repository audit also checks the elementary constructor, map and string facts. Separately, [POR_module.v](https://github.com/Aqissiaq/symex-formally-formalized/blob/4027320f2f8b9ee23e76fe6bca7642b194e0cde9/POR_module.v) is absent from the manifest and imports `ContextReduction`, which has no corresponding file in that revision. Its seven result statements are covered by the generic symbolic store and path results, `sym_reorder_transport`, `Matches.run`, `sym_reorder_reduction` and `Reduction.run`. We make no build claim for that module.

### Scope and assumptions

Stores are total functions on strings. Arithmetic uses natural numbers. A symbolic store retains expression syntax. Equality of symbolic stores is pointwise equality of those expressions. A path is tested at the initial valuation. Concrete traces record assignments with their expressions, interpreted by folding over the evolving store. Statements reduce in left sequential contexts and on either side of parallel composition. The finite reflexive transitive closure allows any residual statement. Termination is reduction to `skip`. The paper's “total” result concerns the composed correspondence, with no termination or fair-scheduling premise.

Definition 4.1 can choose any equivalent incoming trace. In particular, `por_includes` shows that the relation permits all direct steps. The formalism alone gives no speedup bound. [Representatives.lean](Papers/compositional_symbolic_por/Representatives.lean) separately restricts continuation to one selected representative per input. Selection must preserve the relevant equivalence, but can discard the identity choice. `Representatives.total` and `Representatives.both` prove coverage in both directions. `Representatives.merge` and `Representatives.covers` show a concrete reuse policy for Example 4.2. No global canonicalizer or search algorithm is assumed.

### Translation scope

`Examples.literalProgram` keeps X and Y in the conditional of Example 2.9.
`literal_no_target` tests the opening lowercase target against that program.
On p. 9:6, `literal_run` gives the corresponding uppercase trace. The guard
depends on the initial X even after x := 3. `literal_no_last` rejects the final
display for this reading as well.
Example 4.2 switches to a lowercase guard and retains uppercase writes.
`Artifact.mixed_choice` checks this spelling. `Examples.example_4_2` uses lowercase throughout.

## Checks

From this standalone package, using Lean 4.36.0 and the pinned PaperLib revision, run

```sh
lake build
lake exe runLinter --no-build Papers.compositional_symbolic_por
lake exe axioms --root Papers
```

At the repository root, `lake build SymbolicPOR` builds the port. `lake env lean checks/SymbolicPOR.lean` checks the theorem map and audits every declaration. The Linux flake includes `checks.x86_64-linux.por`. No other paper package is imported.
