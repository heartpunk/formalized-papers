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
| §§5.5–5.6, artifact action reading | `Supported.direct`, `Supported.call`, `Supported.repaired` | Both directions for direct commands on a lookup model, plus a verified caller and a successful retry under the guard interpretation below. Full engine correspondence remains open. |
| Theorems 5.2 and 5.3 | `EngineOX`, `EngineUX`, `Printed.hypotheses`, `Printed.not_ox`, `Printed.not_ux` | Checked counterexample in both directions, including EX |
| §5.6, verification | `verify_ox`, `extend_verified` | Conditional validity and specification context extension |
| Theorem 5.4 | `Printed.not_bi`, `eval_frame_ux`, `bi_recover`, `bi_of_ux` | Same counterexample, and a separate proof of the reduction to UX engine soundness |
| §5.6, trusted computing base | `Simulation.transport_sl`, `Simulation.transport_isl` | Lift action simulations through finite commands and calls, then transfer quadruples under related preconditions and postconditions |

### What fails in the printed rules

1. Page 373:9 repeats the input vector in the non-success concrete rule, including the field assigned to `err`. `Run.nonOk` retains this equality.
2. Page 373:12 concludes `err` for every non-success action even when the action itself gives `miss`. `Steps.nonOk` retains this conclusion.
3. In [Countermodel.lean](Papers/next_700_memory_models/Countermodel.lean), the only memory is the unit of the partial commutative monoid. A nullary action reports a missing resource with empty input and output vectors. This makes the first discrepancy immaterial. Both result stores bind `err` to the empty vector, but only the symbolic command reports a language error. There are no predicates to hide the missing resource and the path is satisfiable. Bi-abduction accepts this error as a finished path, so it never retries.
4. `Printed.counterexample` packages the instance laws, valid context and failed conclusions. The extended appendix rules named Memory-Action-Err and the Rocq constructors `CE_CAction_err` and `SE_CAction_err` use the returned vector and propagate the outcome. The counterexample concerns the printed rules. It does not refute the Rocq proofs. This is a source comparison, without replay of the Rocq artifact.

## Formalization Notes

### Scope of the new proofs

- **Proved.** With the extended action rules and our lookup model, `Supported.direct` proves both simulation directions for direct commands. Separate examples verify a load contract, use it in a call and retry a missing-cell read. The model excludes aborts with globally unsatisfiable added guards. The guard discrepancy below explains why this choice matters.
- **Refuted.** The unit-memory example refutes Theorems 5.2–5.4 under the printed failure rules. Separately, the unrestricted `EngineOX` in this translation lacks entry coverage and fails for every model. Neither result refutes the Rocq proofs.
- **Open.** General soundness for arbitrary models, calls and predicate commands remains open. The worked call and retry do not supply that general theorem.

The [PR review](https://github.com/heartpunk/formalized-papers/pull/12#issuecomment-7823236506) and the [entry-domain finding](https://github.com/heartpunk/formalized-papers/pull/12#discussion_r4942924182) motivated the checks in Obstructions.lean, adapted here with the lookup target initialized. Names in this section are relative to `Supported` unless qualified. Artifact paths start at `cse_source/theories/` in the archive above.

* **Two separate failures.** `Obstructions.ox_false` refutes the unrestricted Lean `EngineOX` for **every** model. A concrete y can be present when symbolic y is absent. The empty symbolic store cannot cover the assignment x := y. This is an omitted entry condition in our formulation. `Obstructions.linear_not_ux` fails independently, even with x initialized and err absent. A miss becomes err, while `Obstructions.stuck` and `Obstructions.any_post` show the concrete lookup has no run on empty memory, making every postcondition valid there. The original `verify_ox` and `extend_verified` thus have an impossible engine premise. The original `bi_of_ux` cannot apply to `Linear.lookupModel`.
* **Action readings.** `Run`, `Steps`, `SLAt`, `ISLAt`, `ESLAt`, `ValidSpecAt`, `ValidAt`, `VerifyOXAt` and `BiAt` take a reading. The old names specialize to `.printed`. With `.artifact`, failures propagate the action's own outcome and returned vector (extended A.5/C.4, ConcreteLanguage.v:143–148 and CompositionalSymbolicExecution.v:127–153). An overwritten err binding is guarded on evaluation, arity and non-ok action failures. An absent binding adds no obligation. Framing and both simulations use the selected reading throughout sequences and calls.
* **Engine hypotheses.** See §5.5 n.8, CompositionalSymbolicExecutionOX.v:23–46 and CompositionalSymbolicExecutionUX.v:23–39. `OX` and `UX` state the obligations per command, with directional frame support, mode, context validity, coverage of reads **and targets**, err reservation and abort/miss conditions. There are no bound indices in this expression syntax. Concrete outcomes exclude abort and match by equality (SymbolicBasics.v:503–506). The store relation observes only symbolic bindings (SymbolicBasics.v:677–684). Lists can contain shadowed entries, so UX compares concrete results at every key. `same_run` shows this respects execution. `StateWF` expresses path support (SymbolicState.v:181–185). The list representation counts shadowed names too.
* **What is proved.** `direct`, `ox_wf` and `ux` cover skip, assignment, branching, sequences and memory actions for the lookup model, including faulting paths. `forward` keeps the whole valuation unchanged. `General` records an open obligation in our interfaces. It bundles both directions' resource and action laws. The general model interface still lacks the full live-variable input of SymbolicMemoryModel.v:15–25,66–85 for fresh allocation. There is no general proof for arbitrary models, calls, fold or unfold. Section 5.4 n.7 (373:14) reports the counterexample to UX folding even for strictly exact predicates in [32]. See [PR 11](https://github.com/heartpunk/formalized-papers/pull/11), FoldWitness.lean, `printed_ux_fails`. Successful fold and unfold stay OX-only.
* **Two further interface obstructions.** Our initial repair still allowed the EX fold of an empty state to get stuck. `ex_gap` retains the negative control. In the artifact reading `predicate_aborts` proves both mode errors yield satisfiable aborts on satisfiable states (CompositionalSymbolicExecution.v:269–272,359–362), making the OX safety test fail. Also, weakening the verified post to spatial truth passes the semantic test but makes the same call get stuck (`weak_valid`, `call_entry`, `top_stuck`). Section 5 n.6 and FunctionSpecificationContext.v:20–28,46–54,91–105,180–184 require producible posts. `Installed` checks that part at the instantiated interface, `rejected` excludes the weakened contract, and `install` checks it when extending a context. Other syntactic requirements of the first-party external format, including logical-parameter scoping and mode-specific precondition syntax, are not fully represented by our higher-order plans. The general proposition may still need strengthening.
* **Linear model.** `model` handles the four concrete and four symbolic lookup alternatives (Instantiation/LinearMemoryModel.v:63–78,356–369), positive and negative cells and no folded predicates. `total` is for one lookup argument. `miss`, `rejects`, `hit`, `freed` and `type_error` separate MissingCell, successful access, UseAfterFree and Type. The missing action rules for mutation, free and allocation, other matching strategies and full instance correspondence remain open.
* **Resource reads.** `missing_abort` refutes OX consumption for the old success-only reader. `ReadCell` includes wrong-kind, absent and malformed-input aborts (Instantiation/LinearMemoryModel.v:417–445). We split non-natural keys from absent natural addresses and reject unknown string tags beyond the two Rocq constructors. The freed resource has **zero** outputs following LCR_neg_cell, distinct from the output shown in extended D.1.3. `consume` proves feasible abort or a real split for every evaluated request on a represented heap.
* **Guard discrepancy.** LCR_cell_miss can always be generated syntactically. Its absence test is an added guard. CPInstantiation.v:479–485 returns the pre-read state on abort without that guard. The corresponding Lean `unfiltered` model therefore admits a satisfiable abort even at an allocated literal key. `discarded` and `guarded_difference` check this in Lean. The separate `model` filters only aborts with an independently unsatisfiable added path. This semantic test need not decide feasibility in the caller's path. It is our interpretation. The first-party source has not been run here.
* **Consumers.** `initialized` derives entry coverage and reservation through production. `verify` uses the proved OX simulation. `certificate` checks a load from address 0 containing 7 and consumes its actual return against the preserved cell. `valid` installs it into a finite context. `call` uses this validity and the concrete body to realize a symbolic call with a fresh result. This is a worked call on one heap. `bi_sound` handles direct commands including sequencing and retries. `repaired` uses the MissingCell payload, a nonempty supplied heap, and a feasible success after retry. The particular strategy only handles this diagnostic.
* **Objects.** Section 6.4 n.12 requires the domain to contain every recorded cell. `Objects.broken` refutes the previous unchecked update even on a fresh object. The paper sketches deletion without a full rule. Our interpretation extends any owned domain to record the negative cell, including after a proof of exclusion. Unknown ownership yields miss. `Objects.new_delete`, `Objects.unknown_delete` and `Objects.after_delete` check the cases. JavaScript is outside the authors' mechanized instances.


### Existing interfaces

- The concrete carrier represents well-formed memories. `Model` bundles IDefs. 1–7. The laws for frames, actions, consumption and production are explicit hypotheses. Symbolic states separate raw memory from a bag of predicates. First bindings implement finite stores, partial functions implement expression operators, and an oracle supplies choices.
- `Plan` specifies matching order and proposed existential witnesses. `Answer` records learned outputs. OX consumption requires no reachable satisfiable failure. OX production uses the producible fragment. These proofs do not require an algorithm to discover plans. `Valid` specifies predicate and contract interpretations.
- `verify_ox` assumes OX engine soundness and checks a well-scoped, nonrecursive successful contract with a defined return and an empty residual frame. `bi_of_ux` assumes UX engine soundness, concrete UX framing and UX resource production. Neither theorem silently infers the engine premise from the printed rules.
- Section 6 presents designs and selected rules. The table below describes the checked scope. The larger implementation-only rule sets and the complete instance proofs in the Rocq archive are outstanding for implementation-level correspondence.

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
