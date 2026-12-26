# Derivative-Guided Symbolic Execution

For a core program with declared input sorts, `sorted_falsification` proves that a terminating violation in the naïve semantics exists exactly when the scoped derivative semantics finds one. `typed_finite_layers_suffice` gives the same decision criterion using the union of finite layers. All three tests require a witness respecting the declared inputs and the symbols generated on that run. This is an existence result over unbounded search.

## Source & Attribution

Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan. [Derivative-Guided Symbolic Execution](https://doi.org/10.1145/3704886), *Proceedings of the ACM on Programming Languages*, volume 9, POPL, article 50, January 2025, pp. 50:1–50:31.

- The [published PDF hosted at Purdue](https://www.cs.purdue.edu/homes/suresh/papers/popl25.pdf) is authoritative for the formulae, examples and numbering. SHA-256 `5aa4abc5d697507131ea555e797ad0f3ba030964773e58b2992e5a5cf1691b88`.
- The related [full version](https://arxiv.org/abs/2411.02716v2), 25 November 2024, is separately identified by SHA-256 `da8f548f8c0bc29a9290b9567a3e4a50fe4140ac14ec61d2b813ddf049acc274`. The publication defers proofs to this version (p. 50:17 n.3). The comparisons below use its Appendix B–C proofs and complete Figure 10 (p. 34) alongside Figure 6.
- Copyright © 2025 the authors. The publication is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5). Sophie Smithburg (heartpunk) translated the mathematical definitions, developed proofs and checked examples with AI assistance from OpenAI Codex. The Lean adaptation is released under [Apache 2.0](LICENSE). No endorsement by the authors is implied.

## Main Results

All names are relative to [`Papers.derivative_guided_symbolic_execution`](Papers/derivative_guided_symbolic_execution/).

| Paper | Lean declarations | Scope |
| --- | --- | --- |
| §§2–3 | `RE.translate`, `RE.deriv_correct`, `RE.recognition` | Temporal notation, languages, finite traces and concrete derivatives |
| §4, Figures 4–5 | `Program.Step`, `Action.update`, `Naive`, `Program.Sorted` | Core programming language, symbolic execution, satisfiability and terminal violations |
| Definitions 5.1–5.5, Lemma 5.3 | `RE.Incl`, `RE.Equiv`, `RE.nullable`, `Derivative.quotients` | A symbolic derivative denotes the correct left quotient at each valuation and matching word |
| Corollaries 5.6 and 5.8 | `Derivative.residual`, `Derivative.test`, `Derivative.nullable_iff`, `empty_prefix` | Residuality and the role of an inhabited prefix |
| Figure 6, Lemmas 5.14–5.15 | `Program.Scoped.simulate`, `Guided.preserves`, `Search.simulate` | Maintain the derivative and simulate each guided reduction in the naïve semantics |
| Theorem 5.16 | `Program.Scoped.sound`, `Search.sound` | A reachable terminal state with a nonnullable continuation witnesses a violation |
| Lemma 5.18, Theorem 5.19 | `Program.no_uniform_lift`, `Guided.lift_word`, `Naive.lift_word`, `Program.Scoped.complete` | Checked limitation of the one-step statement and a separate proof of the full completeness result |
| Theorem 5.20 | `Program.residual_fails`, `Program.ScopedFrom.possible`, `Program.Scoped.dead` | Early falsification for the **initial** program, assuming a reachable terminating continuation |
| Corollary 6.1, Definition 6.2 | `constr_correct`, `reachable_iff`, `Qual.stratify_correct`, `intersect_correct` | Existential reachability, event algebra and trace conjunction |
| Definition 6.3, Lemma 6.4 | `Table.next_correct`, `Calc.correct`, `mixed_prefix`, `Table.test_correct`, `Table.generated` | Admissible next events and the premises of the singleton rules |
| Figure 7, Lemmas 6.5–6.6 | `Prefix.sound`, `layer_sound`, `layer_covers`, `sample`, `cover_locally`, `target_not_uniform` | Sound enumeration and valuation-local coverage |
| §§5–6 together | `sorted_falsification`, `Program.typed_falsification_iff`, `typed_finite_layers_suffice` | Each finite violation can be found by finite choices of layers, without a global bound |

## Formalization Notes

### Printed claims and checked boundaries

- **Corollary 5.8.** A path containing an impossible event has both inclusions vacuously. Its derivative need not have both nullability bits. The full proof (p. 33) passes from a universal assertion about matching words to a nullability bit. There may be no such word. `Derivative.nullable_iff` uses a realizing valuation and word.
- **Lemma 5.18.** The initial language can be ε or one call to function 0. The appended effect can be ε or one call to another function. Their concatenation covers every one-call trace. No single cut works simultaneously for both kinds of call. The full proof (pp. 35–36, Append) assumes this very factorization of Π′curr. Its Theorem 5.19 proof (p. 36) fixes an assignment and word but then appeals to B.7, which iterates Lemma 5.18. Our proof makes the cut after choosing a witnessing word and still proves inclusion for the whole resulting symbolic path.
- **Theorem 5.20.** Starting the residual expression afresh loses earlier events. An append can already have violated ε while its residual unit value satisfies ε when run alone. The display concludes falsification of e. `Program.residual_fails` refutes even a specialization with an empty supply. The proof (full version pp. 36–37) instead composes the two runs from e₀. `Program.Scoped.dead` proves this reading. The suffix starts from an arbitrary intermediate state and needs a feasible terminal witness. Deadness quantifies only over assignments sorted at the intermediate control. `Program.generated_dead` applies it to a real suffix with an empty safe language on sorted inputs and a raw model.
- **Pages 22–23.** `empty_union` refutes the displayed ∅ ∨ R ≡ ∅ using ε. This appears to be a typo. `distance_is_not_a_falsification_bound` separates a dead continuation from a live one that rejects the empty word. The search proofs use neither shortcut.
- **Lemmas 6.4 and 6.6.** A label uniform for a union can mix hits and misses for the operands. The next-event tables carry the residuals needed for each branch. The one-inclusion-test calculation is proved for every generated label and its refinements, given exact inclusion answers. Moreover, a prefix can constrain a valuation so its derivative is unconstrained elsewhere. Requiring a single globally equivalent target for the enumeration is then too strong. The full proof of 6.6 (p. 38) uses coverage from C.2 and the derivative of each enumerated prefix separately. This does not yield the fixed target in the statement. The finite cover agrees for every suffix at the witnessing valuation, which suffices for completeness.

### Constraint collection and inclusion

Corollary 6.1 asks whether **some** function, argument and result witness a feasible event. The prose following Lemma 6.4 (p. 50:25) proposes checking the validity of `constr(∽ℓ′ ⊔ ℓ)` for inclusion. Under the disjunctive collection rule on p. 50:23 this can lose the function identifier.

In `Table.validity_gap`, ℓ accepts precisely calls of function 1. Figure 7 supplies its complement ℓ′. For every argument and result the projected implication succeeds via function 1, while function 0 witnesses non-inclusion. The example needs only these two functions, which can share the same unit signature. Using that validity answer computes ε where the derivative must reject the empty suffix. This concerns the displayed reduction, independently of what a particular solver implements.

`Table.counterexample_iff` separately proves the reduction to **unsatisfiability** of `constr(ℓ′ ⊓ ∽ℓ)`. The conjunction keeps the same event on both sides before projection. `Table.checked_delta` proves the derivative law for generated labels given exact answers to those queries. `Table.includes` is a noncomputable mathematical test. No decision procedure is assumed to exist for arbitrary predicates.

### The linked-list example

The trace starts with links 1 → 2 and 3 → 1. Omitting the shaded line 18 of Figure 1 as in §2 leaves 1 → 2 intact when the final write adds 3 → 2. Two independent choices determine whether this trace shows a violation.

| Effect checked | Free split in context · effect (Example 4.4) | Split at the call (four initial writes) |
|---|---|---|
| §3 W and Example 4.3 | accepts | accepts |
| Figure 2b | accepts | rejects |

* **Formula.** §3 (p. 50:11) admits a trace with no unlink, even if a different predecessor links to b. `Linked.printed_W` proves equivalence to Example 4.3 with unlink interpreted as a test at the current position. Figure 2b and §2.1 instead forbid the conflicting write until unlink, including when unlink never happens. `Linked.diagram_derivatives` proves the three transitions of Example 5.7 for this second formula. `Linked.bad_not_dead` refutes 5.7(2) for the first.
* **Boundary.** With a free split, the prehistory can absorb a conflicting write to a key other than a. The empty suffix satisfies either effect. `Linked.history_in_post` and `Linked.movable` prove inclusion for the entire Example 4.6 history. `Linked.relink` refutes the displayed derivative in Example 5.9 with a get before unlink and relink. `Linked.split_later` refutes Example 5.12's claim that every admissible prehistory has the effect itself as derivative. Its final display also resets the path to ε, unlike Figure 6, full Figure 10 and Example 5.11. `Harness.initial_nonempty` checks that a realized refinement of the initial append must retain at least one write position.
* **Last read.** Example 5.17 prints u₂ ← Nxt.get n₂ where Example 4.6 uses n₂ ← Nxt.get n₁. `Linked.display_mismatch` rules out the former for every u₂ at the witness. The execution follows 4.6.

`Linked.Harness.execute` runs the faulty branch from empty control supply through `Program.Step`. It generates four parameters, executes the recursive loop's fixpoint application, admits and records each of four reads, performs the write and returns the head. The get bodies are inlined and node and element IDs have separate sorts. `assigned` checks the supply and guard. `history_iff` compares the resulting language with the handwritten history for **all** assignments of these eight symbols and all encoded call lists. That comparison is restricted to the encoded alphabet. Separately, `engine_accepts` proves both free-cut inclusions for **every** word admitted by the computed branch, even with arbitrary prehistory events.

`Linked.Harness.comparison` checks the table on that same run. As in Definition 4.7, the terminal query is external. Search starts at `prepared` after the parameters are generated, before appending the prehistory. `pinned_support` proves that the diagnostic query depends only on the allocated ghosts. `pinned 4` restricts the context to the observed length at this call. This is a separate experiment, not the published concatenation or a general boundary inference method. The rejecting cell has a sorted finite-layer search witness for the same word. The proofs concern this branch and do not rule out violations on other branches.

The [review and linked proof sketches](https://github.com/heartpunk/formalized-papers/pull/13#issuecomment-7824001255) motivated separating the two formulas and cuts, the sorted composition and the deadness tests.

### Modeling choices

- A literal denotes a predicate on a valuation and event. The concrete language uses method identifiers, arguments and results. Formula interpretation and the Boolean algebra of qualifiers are explicit. Operators are parameters. Satisfiability and inclusion are mathematical predicates.
- Program steps share the expression rules. The two semantics update the trace independently. Closed-value substitution respects shadowing. Generated symbols have their own supply. The first-order projection presupposes well-sorted uses of binders.
- `Mode.free` admits semantic witnesses. `Mode.search` chooses from layers indexed by length. The theorem concerns existence over all finite executions. It gives no universal depth bound or termination guarantee for an implementation.
- The source-language front end, solver, scheduling heuristics, timings and benchmark measurements of §7 are outside this formalization.

### Translation scope

For Definitions 4.1, 5.1–5.2 and 5.5, use `Program.Scoped` for Figure 6.
Each sample, conjunction and continuation is chosen once for the whole
current scope. Its laws quantify over all assignments sorted at that step,
independently of the path condition. `Scoped.boolean_append` takes a sample
excluded by the raw inclusion test.

`Scoped.simulate` proves Lemmas 5.14–5.15 for these transitions. `Scoped.sound`
and `Scoped.complete` give Theorems 5.16 and 5.19 for a given word and
assignment. `typed_finite_layers_suffice` connects this larger declarative
relation to the finite-layer generator by falsification equivalence. It does
not require every sorted choice to be enumerated. The raw-assignment results `Program.falsification_iff` and
`finite_layers_suffice` differ from the sorted statements. `Program.probes`
checks both gen unit followed by a non-unit test and gen int followed by a
unit test. Each raw witness falsifies ∅. Neither survives either typed mode,
for any declared inputs.

`Program.sorted_before` propagates sortedness backwards through every step,
including nested lets. GenSym indexes by the number of prior generations.
Input and generated constructors are disjoint. Sortedness constrains symbols.
Events still range over arbitrary function IDs, arguments and results.
There is no global check against a typed API signature. The semantic expression interface
still permits undeclared inputs or references to future serials. Closure, complete
declarations, operator typing and theory axioms are not checked by this interface.

## Comparison with the authors’ implementation

Paths below are relative to HATch-artifact/HATch in [Zenodo 13800040](https://doi.org/10.5281/zenodo.13800040), archive MD5 `9a83528a58fb66a31d709a92a98f0310`. Yuan, Zhou, Belyakova and Jagannathan released this artifact under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We compared source and wrote independent Lean code. We did not run the OCaml binary.

- In `data/ri/LinkedList_KVStore/`, `ri.ml:1–5` uses globally no conflict or no conflict until unlink. The current-position event translation in `syntax/ltlf.ml:119–154` gives the Figure 2b reading. `automata_preds.ml:1–7` supplies the last-write tests. `remove_buggy.ml:7–21` omits the shaded update and adds a non-null second ghost to the contract. The witness has b = 2.
- `srlexec/engine.ml:187` calls the initializer. In `srlexec/config.ml:305–317`, a syntactically matching precondition at the front of the postcondition triggers separate bounded prefix enumeration, a nullable endpoint test and a continuation initialized with the effect alone. The fallback appends against the entire postcondition. `Linked.Harness.split_layers` proves that for every admitted encoded prehistory, separate layers can accept that prefix and test the effect on the branch. The effect accepts exactly when the final write is conflict-free. This calculation needs no fixed prefix length. It does not prove that compilation selects the special case or that the configured bound reaches a witness.
- `srlexec/deriv.ml:80` and `srlexec/literal.ml:191–211` retain operation identity when checking effect entailment. The §6 counterexample concerns existential projection in the paper. Neither discrepancy establishes a failing HATch run.
- `formalization/README.md:5–25` inventories Coq developments on Hoare automata types and λE. We found no derivative search proof there. We make no equivalence claim for the Coq development or OCaml code.

### How much prehistory does the faulty branch need?

With the separate initialization above, **four prior events are necessary and sufficient** for a violation on the Example 4.6 branch when we may choose the inputs. The checker uses the non-null second ghost from `remove_buggy.ml` and the Figure 2b continuation. This is a result about the following Lean model of the split case. It is independent of any benchmark result.

1. [Bounded.lean](Papers/derivative_guided_symbolic_execution/Bounded.lean) implements breadth-first enumeration on any finitely branching labeled graph supplied as lists. As in `srlexec/deriv.ml:285–299`, each advance appends one atom, both limits are inclusive and the initial path has length zero. Lean stores the labels in chronological order. HATch stores them reversed (`srlexec/trace.ml:13–24`). Continuing after an empty frontier still produces no paths. `Bounded.mem_iff` proves exact membership for signed limits.
2. [BoundedLinked.lean](Papers/derivative_guided_symbolic_execution/BoundedLinked.lean) partitions calls into matching writes, overwrites and other calls. Its two-state automaton records whether the last write established the requested value. `Linked.Bounded.seen_iff` relates both fields to the regular expressions. Filtering the enumerated graph by the accepting bit implements the nullable test for this partition. For every assignment and call list, `prefixes_iff` proves that the list's labels occur in the filtered result exactly when the precondition holds and its length fits.
3. [BoundedRemove.lean](Papers/derivative_guided_symbolic_execution/BoundedRemove.lean) checks the branch, the four reads and the final effect. `check_iff` uses the generated terminal expression, guard and sorted assignment. `search` constructs a shortest prehistory from the eight assigned values and checks it against the enumerated prefixes. `shortest` proves that it succeeds whenever any history passes these checks. `found` takes a returned history through the core execution and produces a typed derivative search witness for the same word at its pinned cut. Both original whole-word checks still accept that word.
4. `threshold` characterizes success separately for each assignment. A violation requires the ghost link, two different element writes and the first node’s pointer to the second. The last read needs a fifth write unless the second node is the ghost predecessor, in which case its pointer is already supplied by the ghost link. `necessary` counts these distinct writes in arbitrary histories. `produces` checks that the proposed order satisfies all reads. `cutoff` quantifies over all assignments. `run` computes failure at three and success at four for the existing witness by kernel reduction.

The CLI defaults to `-eff-append-bound 1` (`bin/commands/caux.ml:61–66`, `cri.ml:249–260`). This limits **one append**, separately from `-exec-bound`. The split initializer applies it to the prehistory. The five emitted calls here are individual singleton effects, not one five-event append. The invocation with bound 5 at `README.md:66` illustrates a stack example. The benchmark table at line 173 reports `remove_aux`, whose specification also uses `notvalP` (`data/ri/LinkedList_KVStore/remove_aux_buggy.ml:8–13`). Neither establishes a run of this branch of `remove`.

We do not derive the syntactic equality test on compiled SFAs, verify the fallback initializer, reproduce HATch’s internal graph or choice order, or solve for arbitrary assignments. The assigned values include the return values of the four gets. The graph is specific to the last-write predicate. The proofs do not cover execution budgets, SMT pruning, other branches or compiled HATch behavior.

## Checks

From the standalone package with the pinned Lean 4.36.0 toolchain and PaperLib revision, run

```sh
lake build
lake exe runLinter --no-build Papers.derivative_guided_symbolic_execution
lake exe axioms --root Papers
```

The repository also checks every declaration in this namespace with `checks/DerivativeGuided.lean`. No other paper package is imported.
