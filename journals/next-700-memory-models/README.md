# Compositional Symbolic Execution for the Next 700 Memory Models

A Lean 4 formalization of the published OOPSLA 2025 paper. The result depends on which memory-action rule you read. The main text can turn a missing resource into a language error. A checked example below distinguishes the main text from the authors’ extended rules and Rocq implementation.

## Source & Attribution

Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Opale Sjöstedt and Philippa Gardner. *Proceedings of the ACM on Programming Languages* 9 (OOPSLA2), article 373, October 2025, pp. 373:1–373:28.

| Source | Role | SHA-256 |
| --- | --- | --- |
| [DOI 10.1145/3763151](https://doi.org/10.1145/3763151) · [Imperial copy](https://spiral.imperial.ac.uk/entities/publication/9107d06d-cc4c-4c32-ab4a-735637fc1323) | Published PDF used for statements and displayed rules | `9ae577c1514b487eeb321614127c34317ff4e9be8c9fa9be2f35f28008ee8d05` |
| [arXiv:2508.15576v2](https://arxiv.org/abs/2508.15576v2), 27 August 2025 | Appendices for omitted rules and comparison | `f192aae91f8187be1756306aade1d9b013d58b5b1d4090dd5a918560a38c8c43` |
| [Rocq artifact](https://doi.org/10.5281/zenodo.16909361) | Source comparison, MIT, `cse_source` archive | `66654d6cd11fb77aedb41e5260142413df90cb4937523c9c2cd732013dcb2eba` |

The article is © 2025 the authors, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5). Sophie Smithburg (heartpunk) adapted the mathematics into Lean, with AI assistance from OpenAI Codex. The new definitions, proofs and examples are licensed under [Apache 2.0](LICENSE). No author endorsement is implied.

## Main Results

All names below are relative to [`Papers.next_700_memory_models`](Papers/next_700_memory_models/). OX denotes over-approximation for verification, UX under-approximation for witnesses, and EX both directions.

| Paper | Lean | What checks |
| --- | --- | --- |
| §§3–4 | `Model`, `Eval`, `SL`, `ISL`, `ESL`, `ValidSpec` | Memory parameters, concrete semantics, command and function specifications |
| §§5.1–5.4, Figure 2 | `Models`, `Execute`, `Consume`, `Produce`, `consume_one_ox`, `consume_one_ux` | Symbolic engine and resource operations with separate required and added constraints |
| Lemma 5.1 | `consume_produce` bundles `consume_ox`, `consume_ux`, `produce_ox`, `produce_ux` | Four implications from the respective resource laws |
| Theorems 5.2 and 5.3 | `EngineOX`, `EngineUX`, `Printed.hypotheses`, `Printed.not_ox`, `Printed.not_ux` | Checked counterexample in both directions, including EX |
| §5.6, verification | `verify_ox`, `extend_verified` | Conditional validity and specification context extension |
| Theorem 5.4 | `Printed.not_bi`, `eval_frame_ux`, `bi_recover`, `bi_of_ux` | Same counterexample, and a separate proof of the reduction to UX engine soundness |
| §5.6, trusted computing base | `Simulation.transport_sl`, `Simulation.transport_isl` | Lift action simulations through finite commands and calls, then transfer quadruples under related preconditions and postconditions |

### What fails in the printed rules

1. Page 373:9 repeats the input vector in the non-success concrete rule, including the field assigned to `err`. `Eval.nonOk` retains this equality.
2. Page 373:12 concludes `err` for every non-success action even when the action itself gives `miss`. `Execute.nonOk` retains this conclusion.
3. In [Countermodel.lean](Papers/next_700_memory_models/Countermodel.lean), the only memory is the unit of the partial commutative monoid. A nullary action reports a missing resource with empty input and output vectors. This makes the first discrepancy immaterial. Both result stores bind `err` to the empty vector, but only the symbolic command reports a language error. There are no predicates to hide the missing resource and the path is satisfiable. Bi-abduction accepts this error as a finished path, so it never retries.
4. `Printed.counterexample` packages the instance laws, valid context and failed conclusions. The extended appendix rules named Memory-Action-Err and the Rocq constructors `CE_CAction_err` and `SE_CAction_err` use the returned vector and propagate the outcome. The counterexample concerns the printed rules. It does not refute the Rocq proofs. This is a source comparison, without replay of the Rocq artifact.

## Formalization Notes

- The concrete carrier represents well-formed memories. `Model` bundles IDefs. 1–7. The laws for frames, actions, consumption and production are explicit hypotheses. Symbolic states separate raw memory from a bag of predicates. First bindings implement finite stores, partial functions implement expression operators, and an oracle supplies choices.
- `Plan` specifies matching order and proposed existential witnesses. `Answer` records learned outputs. OX consumption requires no reachable satisfiable failure. OX production uses the producible fragment. These proofs do not require an algorithm to discover plans. `Valid` specifies predicate and contract interpretations.
- `verify_ox` assumes OX engine soundness and checks a well-scoped, nonrecursive successful contract with a defined return and an empty residual frame. `bi_of_ux` assumes UX engine soundness, concrete UX framing and UX resource production. Neither theorem silently infers the engine premise from the printed rules.
- Section 6 presents designs and selected rules. The table below describes the checked scope. The larger implementation-only rule sets and the complete instance proofs in the Rocq archive are outside this paper translation.

| Section | Checked examples and properties |
| --- | --- |
| 6.1 | `FMap.pcm`, `Linear.frame_ox`, `Linear.frame_ux`, `Linear.lookup_ox`, `Linear.lookup_ux` for linear lookup. `Linear.hidden_predicate` checks the miss restriction. `Linear.branch_coverage` and `Linear.forgetting_guard` check how the choice and retention of guards affect coverage. A successful read alone does not establish coverage of failure branches. |
| 6.2 | `Fractional.permissions`, `residual_value`, `apart_excludes_alias` and `ConsumeShare` for full and partial consumption with positive rational shares. |
| 6.3 | `BlockHeap.join_wf`, `free_after_new`, `empty_block_witness`, `Figure4.compose` and `Figure4.conflict`. Figure 4 uses both 2 and 3 for the value at offset 1. `Figure4.different` distinguishes the readings. |
| 6.4 | `Objects.Lookup` and `Objects.after_delete` distinguish an absent property from an unowned one. |
| 6.5 | Figures 5–7. `CHERI.second` and `CHERI.misplaced` check the fragment examples. `CHERI.full_region` splits an aligned capability. `CHERI.store_layout`, `CHERI.write_tag` and `CHERI.store_wf` cover successful stores, tag fragments and well-formedness. |
| 6.6 | `Fractional.FVF.produce_chunk_ox` and `Fractional.FVF.consume_chunk_ox` for chunk production and successful unique-match consumption. |

### Translation scope

`Valid` now includes `ImplWF` from A.2 and A.4. The implementation context
has finite support, formals are distinct, return variables are in scope and
function code excludes reserved names. Raw `Eval` remains available on arbitrary
stores. A.2 prints dom(s) ⊆ pv(C) while its prose requires no missing variables.
These are opposite inclusions. Neither convention is silently imposed on every
intermediate command.

`Printed.store_conventions` checks both inclusions at entry and the absence of
reserved variables from the command. The only step writes the terminal diagnostic
`err`, as required on pp. 373:9 and 373:12. If A.2's exclusion of reserved names
“during execution” is imposed even on terminal diagnostics, the example is
excluded, as are those rules' diagnostic outputs. The refutations use the
source/entry convention and allow the rules to report their results.

## Checks

From the standalone package with the pinned Lean 4.36.0 toolchain and PaperLib revision, run

```sh
lake build
lake exe runLinter --no-build Papers.next_700_memory_models
lake exe axioms --root Papers
```

The proofs import only Lean and this package. The repository also supplies a declaration-wide axiom check in `checks/Next700.lean`.
