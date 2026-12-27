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
| §5, Theorem 3 | `CSE.Full.theorem3_ox`, `CSE.Full.theorem3_ux`, `CSE.FoldExample.printed_ux_fails`, `printed_ox_fails`, `CSE.Boundaries.mutation_ux` |
| §6, Theorem 6 | `CSE.theorem6_consume`, `CSE.theorem6_produce`, `CSE.PlanSearch.contract` (finite path extension) |
| §7, Theorem 7 | `CSE.theorem7`, `CSE.RepairExample.full_gap`, `CSE.biab_semantic` |
| §§8.1–8.2 | `Core.testing_repaired`, `CSE.Verify.verifyOX_sound`, `CSE.Verify.extend_context` |
| §8.3, Theorem 8 | `CSE.Synthesis.theorem8`, `CSE.Synthesis.full_synthesis`, `CSE.Synthesis.internalize`, `CSE.Verify.ReturnExample.synthesis_gap` |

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
- **Repair.** Proceedings §7, pp. 25:20–21 (extended Theorem 8). Biab-Miss takes both space and a path condition from fix. Theorem 7 replays with true. In `RepairExample.full_gap`, retrying a missing lookup constrains a fresh cell to zero. Every successful replay from the spatial cell alone still admits one, so cannot yield the same symbolic state. The corresponding true fix works (`full_plain`). `retry_wf` checks both paths and definedness of the result store. `erase_iff` characterizes equality of the retry inputs precisely by entailment of the constraint on the framed path. This is the neutrality step of the conditional proof. The examples in Appendix F do not establish it for arbitrary fixes.
- **Return.** `CSE.Verify.ReturnExample.return_gap` checks that verifying an error postcondition for `skip; return 1/0` does not establish the defined-return clause of D.1.

### Which evaluation rules are used?

Extended A.1 makes division by zero fail. B.1 displays Eval-Div only for
successful division. For the two examples using 1/0 we complete symbolic
evaluation with the corresponding failure, following proceedings §4.2 and
extended Lemma C.5 (which includes evaluation errors). The examples test
that completion of B.1. Neither claims to derive the failure from Eval-Div
alone. In particular the B.2 mutation rule consumes a failed evaluation.
The fold and deallocation examples do not use this completion.

### Translation scope

The proceedings’ Theorem 3 (§5, p. 25:17) is represented by two propositions.
`Full.Printed.Theorem3OX` uses all derivable branches as the outcome set and excludes
every reachable abort. It allows an extending valuation. `Theorem3UX` keeps the
same valuation and requires strict exactness at every syntactic fold, even in
untaken branches. An abort has no ordinary result to replay. The call contracts
in `Full.Printed.Valid` are mode-specific framed conditions. The mixed-mode
counterexample below rules out deriving these conditions from D.1 under
A.2's printed failure heap convention.

* **UX folding is a substantive gap.** The authors of [The Next 700 Memory
  Models, v2](https://arxiv.org/abs/2508.15576v2), §5.4 footnote 7, already
  report finding a counterexample during mechanization. They give no details
  there, so we cannot identify it with this one. They treat fold and unfold
  for OX. Here `FoldExample.printed_ux_fails` uses the q/p example above.
  The fold argument is computed by evaluating the program variable x
  in the input store (`actual_arg`). The command interface more generally
  accepts supplied substitutions. Even the two alternatives of p are disjoint for a fixed input
  (`disjoint_cases`). Uniqueness of a satisfying heap cannot ensure that the
  branch consumed during folding is satisfiable at every output valuation.
* **OX diagnostic discrepancy.** `FoldExample.printed_ox_fails` depends on
  completing the proceedings with extended A.2 and B.2. On free(0) with an
  absent cell, both report miss. A.2 puts MissingCell in err and B.2
  Free-Err-Missing puts MissingNegCell there. Whole-state comparison sees
  this apparent typo even with no abort. It gives no evidence of general
  OX unsoundness. The repaired policy uses one spelling.
* **UX outcome discrepancy.** For [0] := 1/0 on the empty heap,
  `Boundaries.mutation_outcomes` checks that A.2 can only miss, while B.2
  admits both miss and err under the §4.2 completion (Mutate-Err-Val-2). `mutation_ux` lifts the
  latter to the printed engine. No free variables or folds are needed.
  All three examples use empty specification contexts and make no calls.

Proceedings §8.3, pp. 25:22–23, Theorem 8 is **Theorem 9** in the extended
version. `Synthesis.PrintedSynthesis` checks one implementation at a time.
`Verify.ReturnExample.synthesis_gap` refutes it using the well-scoped
`skip; return 1/0` from `well_formed`. Production of emp succeeds and step 3
executes the return assignment, giving a modeled error post. D.1 requires
an error execution of the body itself, but skip succeeds. No repair, fold,
calls, or extra free variables are used. This concerns languages permitting
undefined return expressions. `full_synthesis` retains the separate defined-return
premise for internalization and uses repaired semantics and readiness.

Both synthesis examples split the source program with `tree` and annotate
the leaves with `blocks` (`blocks_plain` checks erasure). Each uses Biab-Seq
with a separate return assignment. The only name information needed is
that the empty anti-frame has empty domain (`Names.apart_empty`).
The generic `Biab` relation relies on callers to keep sequences out of leaves.

In general `Candidate.post` projects ret or err and hides all names except
`Verify.names q ++ xs`. `Supported` only says xs suffices for the anti-frame.
In `Boundaries.generated` and `support_gap`, x := nondet followed by
return x generates an empty anti-frame. Both [] and [0] support it.
At valuation [0], hiding the fresh choice allows ret = 1, whereas retaining
index zero excludes it. This concerns the precision of step 4d, independently
of the undefined return above. Denotational chunks do not
supply their exact syntactic free variables. Also, the generation engine can
inspect its implementation context. A single generated specification valid
across *all* implementations satisfying Γ (D.1, p. 25:44) does not follow
from a pointwise proof for that engine. The modular result below handles
the case in which dependencies are accessed through specifications.
The undefined-return example needs only the empty context and exact empty support.

### Constructing matching plans

[Planner.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/Planner.lean)
starts from logical syntax. It computes keys and output expressions, orders
the star conjuncts, and feeds the result to the consumer. The Glorious
reference points are MP.hs:26–94 (knowledge, learning and search),
96–135 (preprocessing and selection), 138–166 (specifications and cases)
and Memory/Linear/Data.hs (linear cell inputs and outputs). The Lean code
is an independent implementation. MP.hs uses sets where Lean uses list
membership. The matcher uses the paper's natural numbers, with undefined
subtraction below zero. Glorious also permits negative integers.

* `plans_iff` proves that enumeration on the original occurrence list finds
  exactly the schedules admitted by the chosen inversion rules.
  `first_eq` verifies short-circuit selection against the full search.
  `compiled` proves the permutation and planning invariants.
  `execute_contract` derives the Figure 4 contract without a supplied plan.
  `prepared` accounts for every case, in order. `folded` derives the Fold
  judgment for each returned packed state, given the input cursor and
  token constructor. Preparation is eager across cases. In Haskell an
  unused erroneous case may remain unevaluated.
* [PlannedCases.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/PlannedCases.lean)
  handles top-level equalities of explicit lists and the parameter and
  precondition knowledge bases for planning postconditions. `spec_plans`
  covers arbitrary ordered lists of post matrices at the planning boundary,
  before linking them to program stores and status maps. The fragment covers
  literals, logical slots, negation, addition, subtraction, equality and ≤,
  with emp, tests, live and freed cells and predicate tuples.
* In §6.1 Example 4 the planner must learn z from y = z − 10.
  MP.hs:31–46 has no subtraction inversion. `Demo.example4` checks that
  this blocks the prototype rule set. A separate rule obtains both printed
  orders plus one testing x ≤ 10 last. Its actual run at x = 1, y = 17
  learns z = 27. `Demo.lists` checks reordering after preprocessing,
  `Demo.postKB` checks the pre/post dependency and `Demo.replay` checks
  OX retry and UX cuts on two matching predicate occurrences.
* `Demo.duplicate` checks the two attempted bindings from a predicate with
  the same unknown in two output positions. MP.hs analyzes both against
  the original known names. MaC.hs:47–61 would reject a second insertion
  if reached. The compiler reports this statically on the first plan,
  without trying another schedule. Thus `conflictingOutputs` describes
  that choice alone. The planning proof concerns the
  implemented rules and the static invariant. It does not guarantee that
  every semantically solvable equality can be inverted.

* `firstFresh` is an optional extension. It searches the enumerated
  schedules in order for the first that passes the output checks.
  `firstFresh_of_compile` preserves every success of `compile` exactly.
  `firstFresh_valid` proves the static invariant and the permutation of
  source occurrences. By `firstFresh_none`, failure rules out every
  statically valid schedule under the chosen inversion rules.
  In `Demo.retry_cell`, matching the cell first binds the repeated
  output before processing the predicate. With the predicate alone,
  no fresh schedule exists. This search can enumerate many more plans.
  The prototype path through `compile` and `execute` stays unchanged.

### Executing a matching plan

[PlanSearch.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/PlanSearch.lean)
executes §6.1 plans in both modes. A cursor carries the substitution, store,
remaining chunks and a list denoting **all** valuations of its path condition.
This is a finite domain for execution. Passing a sample from an infinite path
changes the input and can hide an OX abort. The original `Consume` relation
and Theorem 6 still quantify over arbitrary path conditions.

* `choices` visits the virtual unit and every spatial occurrence. `advance`
  evaluates the ins, learns the outs and rechecks the instantiated target.
  A successful `run` lists actual `Consume` results (`sound`). Every derivation
  on that input has a listed representative (`complete`) when the batch
  succeeds. Its substitution, store and path agree exactly. Only the order
  of the remaining chunks can vary, as allowed by `Pick`.
* `abort_iff` identifies OX batch rejection with the existing reachable
  `Abort`, including failures after a successful prefix. `contract` proves
  Figure 4's consumption properties for the returned results under the
  planning, permutation and well-formedness premises of `theorem6_consume`.
  UX cuts failing branches. `run` uses no SMT calls or search fuel.
* [PlanCases.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/PlanCases.lean)
  checks the pp. 25:6–7 diagram on five valuations. `Cases.Diagram.diagram`
  isolates the missing address 4 and the failed threshold at address 1
  with value 6. UX retains three branches with learned values 10, 10 and 100.
  The diagram also shows the missing-cell diagnostic in UX. This consumer
  takes the cut alternative discussed on p. 25:7, so it cannot supply that
  diagnostic to bi-abduction.

### Case selection and folding

`selectPlan` computes the first accepted batch in case order. In OX,
`exhausted` proves that the search runs out of cases exactly when every plan
can abort. Exhaustion encodes the prototype's fatal empty-case outcome.
`selected` accounts for all preceding failures. In UX, `ux_first` proves
that even a cut returning no branches commits the first case.
`Cases.cut_or_retry` compares both modes on that input. `Cases.mixed` and
`mixed_outcomes` check that a successful first match and a failing sibling
reject the entire OX batch and restore the original bindings and resources.

`foldCases` packs the token using the returned bindings. `fold_sound`
derives the existing `Fold` judgment from any actual result of this search
when each supplied plan is valid for a listed case. This direction makes
no coverage claim for an omitted case. `Cases.fold_gap` runs the two-case
q/p plan list in definition order, stopping at the first success.
The q case succeeds on the path containing x = 0 and x = 1. After packing,
the result has a model at 1 while the input has none there. The earlier
`FoldExample.theorem3_fold_gap` treats the unrestricted natural-valued path.

### Comparison with the first-party prototype

The [ECOOP artifact](https://doi.org/10.5281/zenodo.12675498), Gillian CSE.ova,
includes Glorious under ~/glorious (§9.1). These observations come from
reading selected source files, without executing the VM or proving Haskell
equivalence. They do not extend to Gillian-C or the later Rocq development.

* Semantics.hs:142–160 evaluates both mutation operands before rSet.
  Eval.hs:115–120 checks the denominator. Thus an evaluation failure can
  precede a missing-cell check. The linear rDealloc in
  Memory/Linear/Resource.hs:76–116 produces a negative cell, even for a
  previously absent integer key when its constraints are satisfiable
  (Memory/Linear/Produce.hs:45–53). This settles neither spelling of the miss.
* Semantics.hs:188–211 assumes disjoint fold cases and invokes tryAllMaC
  (SymbEx.hs:180–200) on matching plans (MaC.hs:146–189). The prototype
  collects results, retries on any Left and commits Right [], even though
  this leaves no branches. `PlanSearch.collect_eq` proves that collecting
  the Lean instruction outcomes at the end agrees with the incremental
  batch test. This models the retry decision, projecting away error
  payloads, global counters, IO and intermediate failed states.
  The generic matcher accepts supplied plans with executable instruction
  functions. The syntax fragment above constructs them.
  Matching uses the paper's chunk semantics. Glorious uses typed
  expressions, Z3 and operations such as deleting the first equal predicate
  (MaC.hs:81–107). We do not establish the order or multiplicity of Haskell
  results or that the VM runs this q/p example. UX function calls separately
  branch over all compatible specifications (Semantics.hs:181–186).
* Semantics.hs:63–79 and Memory/Linear/Resource.hs:103–116 cut UX aborts
  and repair missing cells in the heap and antiheap. A fresh value for a
  positive cell has no extra equality to zero. Theorem 7's constrained
  counterexample concerns the broader rule.
* Main.hs:98–144, Semantics.hs:247–254 and Summarise.hs:55–113 append the
  return assignment, combine the initial heap with the antiheap and
  project ret or err. These operations do not establish D.1 validity.
  Glorious uses integer addresses and concrete positive allocation sizes.
  Lean follows the paper’s natural addresses and mathematical rules.

### Computing the anti-frame support

[Recorded.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/Recorded.lean)
retains the syntax returned by a fix on the actual §7 derivation. For such
fixes, `trace_iff` proves erasure onto exactly the original bi-abductive
traces. `names_iff` characterizes the retained names by occurrences in
the parameter equations, original precondition and all added assertions.
`synthesis` computes these names from the recorded anti-frame and derives
support, eliminating the caller's choice of extra names in §8.3. The usual
repaired-engine, production and erasure hypotheses remain. Internalization
still requires defined returns. This concerns syntactic free variables.
An arbitrary function from valuations to pieces cannot recover the syntax
that produced it. The separate Biab-Seq apartness test still uses `Names`.

`lookup_retry` carries the syntax through the existing retry example.
`distinction` checks why retaining just addresses and predicate inputs
would fail. The address zero is closed, but the content depends on slot
zero. The empty list fails even the semantic support condition.

### Mixed specifications and the call frame

[Mixed.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/Mixed.lean)
gives a denotational reading of extended Appendix D.1 (pp. 25:43–44).
An internal post describes the complete private state. `Projects` requires
defined returns and reverses both implications between OX and UX. `hide`
existentially hides the callee store while exporting the return value or
diagnostic on the same heap. `ox_iff` and `ux_iff` construct internal posts
in one direction and extract the required body behavior in the other.
`Environment` uses finite implementation support, scope and arity checks and
a valid internalization per entry. Each mode has a list of alternatives.
Implementation membership bounds the support of both lists of specifications.
`InContext` quantifies over compatible implementation contexts.

`enter_eq` proves agreement on parameter passing and null initialization.
[FrameOX.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/FrameOX.lean)
proves the heap-only OX projection of Lemma A.1, including allocation and
recursive calls. Removing a frame can cause a miss. Internal OX validity
excludes that outcome. Together with `Frame.run_back` in UX, this derives
both framed premises of `Full.Valid` for the **repaired** semantics
(`Mixed.engine`). Theorem 3's remaining readiness conditions still apply.
This bridge uses heap frames and does not prove syntactic substitution
equivalence for the private store. As elsewhere, the Lean
representation uses partial functions on natural slots, the existing
well-scoped external matrices and a logical slot for ret or err.

[MixedExample.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/MixedExample.lean)
checks one concrete environment with a specification in both modes.
`destroy` takes no arguments, frees address zero and then reports an error.
The post describes a freed cell and the exact diagnostic. In extended A.2,
p. 25:31, bottom left, the premise returns h′ but the conclusion of the
failed call uses h. B.3's Fcall-Inline-Err instead uses h′. Under A.2
the live cell reappears and no execution returns the required freed cell.
`Mixed.Example.gap` refutes both framed premises for this D.1 environment
and proves both under the other convention. This tests the call bridge,
independently of the symbolic execution rules and without any nonempty frame.

### Variable stores in the frame lemma

[StoreFrame.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/StoreFrame.lean)
formalizes state composition from extended §3, p. 25:10. Stores can overlap
where their values agree. Heaps must be disjoint. We explicitly reserve
the implicit error slot in addition to excluding caller writes.

Extended A.5, Lemma A.1 (p. 25:33), requires initial variable coverage
for OX only. **The displayed UX implication fails.** In `StoreFrame.gap`,
`x := y` reports an evaluation error on the empty state. A frame supplying
only `y = null` composes with both the initial and final states. It leaves
the destination and diagnostic slots alone, yet the assignment now succeeds.
The refutation works with either convention for failed calls.

`StoreFrame.ox` proves the OX projection, including its missing-resource
alternative. `StoreFrame.ux` derives the input composition and replays the
specified final state under a separate sufficient condition. Every frame
variable mentioned by the command must already be bound in the input.
Other variables can be absent. A simpler sufficient repair is to repeat
the OX premise in UX. `StoreFrame.Covered.safe` shows that initial coverage
of all program variables implies the weaker condition for every frame.
`StoreFrame.ux_of_covered` proves this version of the UX implication.
Both framing directions treat arbitrary commands,
including recursive calls and allocation, with the repaired heap convention
used by the underlying heap lemmas. The store argument uses the actual
command syntax and reuses each callee execution after checking its entry.

### One emitted candidate across implementations

[Uniform.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/Uniform.lean)
treats the specification context Γ, predicate meanings, operations,
repairs and target function as fixed. `modularTree` checks that dependencies
are called through their UX specifications. Inline blocks can contain
arbitrary control flow without opening a callee. `exec` and `ready`
transport execution and readiness across compatible implementations.
`recorded` transports the entire bi-abductive derivation with exactly the
same result, including failures during setup, repair and sequencing.

`synthesis_all` takes one recorded trace and proves validity of its
candidate for the compiled program for every compatible implementation
context. Body internalization still requires defined returns in that
context. This is the repaired reading of §8.3 (proceedings Theorem 8,
extended Theorem 9). It uses the existing operation and readiness
conditions and produces a denotational candidate. It does not export
syntax for arbitrary predicate interpretations, path conditions or
stores, or cover inlining implementation-dependent calls.

[UniformExample.lean](Papers/compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning/UniformExample.lean)
uses a wrapper around `destroy`. `generated` constructs and checks an
actual UX specification call with the generated singleton plan, the
production and consumption rules and an inhabited error post. The same
candidate internalizes for every implementation satisfying the mixed
context. `printed_gap` uses that very symbolic error result to show that
under printed A.2 there is no concrete call preimage, even for a
well-formed input without folds and a valid D.1 environment. The
previous `Full.Printed.Theorem3UX` takes the stronger framed call
premise, which this particular environment fails.

## Checks

From this package directory use the pinned Lean 4.36.0 toolchain and PaperLib revision.

```sh
lake build
lake exe runLinter --no-build Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning
lake exe axioms --root Papers
```

The package imports only core Lean and its own modules. It uses propositional extensionality, quotient soundness, and classical choice. There are no admitted proofs or project-specific axioms. The published Gillian implementation, its C frontend, and the experimental benchmark measurements are outside this mathematical development.
