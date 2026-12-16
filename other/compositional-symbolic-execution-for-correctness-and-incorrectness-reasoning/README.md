# Compositional Symbolic Execution for Correctness and Incorrectness Reasoning

The Lean development follows the published ECOOP 2024 paper by Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger, Petar Maksimović and Philippa Gardner. The proceedings are the reference for numbered statements. The authors’ extended version supplies the rules and proofs left to the appendices.

## Source & Attribution

| Edition | Source | PDF SHA-256 |
| --- | --- | --- |
| ECOOP 2024, LIPIcs 313, article 25, pp. 25:1–25:28 | [Proceedings](https://doi.org/10.4230/LIPIcs.ECOOP.2024.25) | `13096494a83b65d3043107e27f5e69cdf1c313d8d2d93f74061b17e82d38dd41` |
| Extended version, 19 September 2024 | [arXiv:2407.10838v2](https://arxiv.org/abs/2407.10838v2) | `c74f1d1f66e2489f48146c01cb48493f725e66d996b1b2fa1ee031b3ddda87e2` |

Both PDFs are © 2024 the authors, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5). Sophie Smithburg (heartpunk) adapted the mathematics into Lean 4 with OpenAI Codex. The new definitions, proofs, and checked examples are distributed under [Apache 2.0](LICENSE). No endorsement by the authors is implied.

## Main Results

Names are relative to [`Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning`](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/).

OX is over-approximate execution for verification. UX is under-approximate execution for finding concrete witnesses. An error, a missing resource, and a symbolic abort are separate outcomes.

| Paper | Principal proof or checked boundary |
| --- | --- |
| §4, Theorem 1 | `Core.theorem1_appendix`, `Core.theorem1_repaired`, `Core.lookup_iff` |
| §5, Theorem 3 | `CSE.Full.theorem3_ox`, `CSE.Full.theorem3_ux`, `CSE.FoldExample.theorem3_fold_gap` |
| §6, Theorem 6 | `CSE.theorem6_consume`, `CSE.theorem6_produce` |
| §7, Theorem 7 | `CSE.theorem7`, `CSE.RepairExample.theorem7_constrained_fix`, `CSE.biab_semantic` |
| §§8.1–8.2 | `Core.testing_repaired`, `CSE.Verify.verifyOX_sound`, `CSE.Verify.extend_context` |
| §8.3, Theorem 8 | `CSE.Synthesis.theorem8`, `CSE.Synthesis.full_synthesis`, `CSE.Synthesis.internalize` |

## Formalization Notes

### Execution and representation

- **§§3–4.** `Core.Run` is a concrete big-step relation. `Core.Trace` represents symbolic paths as partial functions of finite valuations with a support bound. It groups primitive branches with equal outcomes under disjoint guards. `Core.theorem1_repaired` proves both directions by induction on finite derivations, including recursively inlined calls, for the consistent variant described below.
- **Figure 3.** `Core.lookup_ox` and `Core.lookup_ux` separately check the split rules for explicit bindings. `Core.asPath_iff` embeds an explicit state when its terms have bounded support and earlier defined values survive extensions. `Core.lookup_iff` proves the split rules and the extensional path semantics agree on all models of each lookup outcome. `Core.represent` reifies a path whose models have a uniform bound on the number of occupied heap cells. Addresses may vary.
- **§5.** `CSE.Join` is disjoint heap union, including retained freed cells. `CSE.models_perm` proves that enumerating the same resources differently preserves their meaning. Predicates may describe multiple heaps. The logic includes implication and existential quantification. The engine consumes separating conjunctions and produces finite disjunctions of such conjunctions.
- **Theorem 3.** `CSE.Full.Exec` composes inline blocks, exposed lookup, specification calls, ghost commands, sequences and conditionals. Specification validity is checked against the erased concrete calls. The positive results use `Full.Ready` for operation laws, freshness, the explicit heap view, lookup exposure, and OX representability at inline boundaries. UX folding requires an input resource model in addition to strict exactness. Aborts retain reachability and omit diagnostic payloads. UX replay excludes aborts.

### Matching and applications

- **§6.** The matching plan must permute the target assertions, introduce fresh names and cover each successive target. Matching learns outputs and rechecks the instantiated assertion. Theorems for the plan and production establish Properties 1–7. `CSE.Examples.Call.example2` checks a specification call. `CSE.Examples.Plan.two_orders` and `learn` check Example 4.
- **§7.** `CSE.Biab` covers all four inference rules. Exact symbolic replay assumes well-formed inputs, symbolic framing under the stated freshness condition, and neutrality of fix constraints. `CSE.biab_semantic` instead constructs a concrete witness using UX soundness and concrete framing. `CSE.Frame.run_back` proves the disjoint heap frame argument for non-missing executions in the consistent variant, including recursive calls and allocation.
- **§§8.1–8.2.** With exact satisfiability and exhaustive exploration, modeled assertion reports correspond to finite concrete violations. OX verification uses Figure 4 and simulation of the body followed by the return assignment. Context extension uses a fixed implementation context and defined returns.
- **§8.3.** Each bi-abductive trace produces a candidate. `CSE.Synthesis.toAsrt_iff` accounts for hiding local variables. `full_synthesis` combines the concrete production rules, the composed UX engine and the proved frame property. It requires a valid specification context, erasure to the source program with its return assignment, and explicit support for the anti-frame variables. Transfer to the body alone uses Appendix D.1’s defined-return condition. `coalesce` covers Remark 11.

### Printed rules and qualifications

- **Core.** In the extended version, A.2 and B.2 disagree on the free-miss payload. B.2 also permits a failed mutation RHS at an absent address, and B.6 labels a failed assertion successful. See `Core.theorem1_appendix`, `mutation_appendix` and `testing_appendix`. The separate repaired policy uses concrete guards and diagnostics, includes NoFunc and retains the callee’s resulting heap on failure. Inline errors use the final callee error variable under the argument-evaluation guard.
- **Folding.** In `CSE.FoldExample.theorem3_fold_gap`, q(x) requires x = 0 and p(x) allows q(x) or x = 1. Both are exact. At x = 1 the folded result has a model while the input has none. Separately, `Core.theorem3_hidden` illustrates Remark 12 when a folded predicate owns the requested cell.
- **Matching.** `CSE.Examples.pure_thresholds` checks both thresholds printed in Example 5. `empty_candidates` checks extended Figure 10’s negated conjunction on an empty predicate family. The main proof uses the proceedings’ no-match test.
- **Repair.** If a fix constrains a fresh value to zero, retaining only its spatial cell also allows one. `CSE.RepairExample.theorem7_constrained_fix` checks the distinction. The illustrated true fix replays.
- **Return.** `CSE.Verify.ReturnExample.return_gap` checks that verifying an error postcondition for `skip; return 1/0` does not establish the defined-return clause of D.1.

### Translation scope

The proceedings’ Theorem 3 (§5, p. 25:17) is represented by two propositions.
`Full.Printed.Theorem3OX` uses all derivable branches as the outcome set and excludes
every reachable abort. It allows an extending valuation. `Theorem3UX` keeps the
same valuation and requires strict exactness at every syntactic fold, even in
untaken branches. An abort has no ordinary result to replay. The call contracts
in `Full.Printed.Valid` are mode-specific framed conditions. They are not proved
equivalent to Appendix D.1's finite, mixed-mode environment with internalizations.

* `FoldExample.printed_ox_fails` lifts the A.2/B.2 free-miss discrepancy to an
  inline block, including a proof that no abort is possible. This depends on
  completing the proceedings with those extended rules.
* `FoldExample.printed_ux_fails` lifts the strictly exact fold above to the full
  formula. Neither example uses a call. Both have empty specification contexts.

Proceedings §8.3, pp. 25:22–23, Theorem 8 is **Theorem 9** in the extended
version. `Synthesis.PrintedSynthesis` checks one implementation at a time.
`Verify.ReturnExample.synthesis_gap` refutes it using the well-scoped
`skip; return 1/0` from `well_formed`. Production of emp succeeds and step 3
executes the return assignment, giving a modeled error post. D.1 requires
an error execution of the body itself, but skip succeeds. No repair, fold,
calls, or extra free variables are used. This concerns languages permitting
undefined return expressions. `full_synthesis` retains the separate defined-return
premise for internalization and uses repaired semantics and readiness.

In general `Candidate.post` projects ret or err and hides all names except
`Verify.names q ++ xs`. `Supported` only says xs suffices for the anti-frame.
Extra names could suppress existential hiding. Denotational chunks do not
supply their exact syntactic free variables. Also, the generation engine can
inspect its implementation context. A single generated specification valid
across *all* implementations satisfying Γ (D.1, p. 25:44) does not follow
from a pointwise proof for that engine. The example needs only the empty
context and exact empty support.

## Checks

From this package directory use the pinned Lean 4.36.0 toolchain and PaperLib revision.

```sh
lake build
lake exe runLinter --no-build Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning
lake exe axioms --root Papers
```

The package imports only core Lean and its own modules. It uses propositional extensionality, quotient soundness, and classical choice. There are no admitted proofs or project-specific axioms. The published Gillian implementation, its C frontend, and the experimental benchmark measurements are outside this mathematical development.
