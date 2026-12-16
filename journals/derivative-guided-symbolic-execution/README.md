# Derivative-Guided Symbolic Execution

For a core program and a postcondition, `Program.falsification_iff` proves that the original and derivative-guided semantics agree on whether some feasible terminating execution violates the postcondition. The equivalence holds with semantic prefix choices and with enumeration by finite layers. The proof of completeness tracks one concrete violating word through a run.

## Source & Attribution

Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan. [Derivative-Guided Symbolic Execution](https://doi.org/10.1145/3704886), *Proceedings of the ACM on Programming Languages*, volume 9, POPL, article 50, January 2025, pp. 50:1–50:31.

- The [published PDF hosted at Purdue](https://www.cs.purdue.edu/homes/suresh/papers/popl25.pdf) is authoritative for the formulae, examples and numbering. SHA-256 `5aa4abc5d697507131ea555e797ad0f3ba030964773e58b2992e5a5cf1691b88`.
- The related [full version](https://arxiv.org/abs/2411.02716v2), 25 November 2024, is separately identified by SHA-256 `da8f548f8c0bc29a9290b9567a3e4a50fe4140ac14ec61d2b813ddf049acc274`. The observations here concern the published version.
- Copyright © 2025 the authors. The publication is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5). Sophie Smithburg (heartpunk) translated the mathematical definitions, developed proofs and checked examples with AI assistance from OpenAI Codex. The Lean adaptation is released under [Apache 2.0](LICENSE). No endorsement by the authors is implied.

## Main Results

All names are relative to [`Papers.derivative_guided_symbolic_execution`](Papers/derivative_guided_symbolic_execution/).

| Paper | Lean declarations | Scope |
| --- | --- | --- |
| §§2–3 | `RE.translate`, `RE.deriv_correct`, `RE.recognition` | Temporal notation, languages, finite traces and concrete derivatives |
| §4, Figures 4–5 | `Program.Step`, `Action.update`, `Naive`, `Falsified` | Core programming language, symbolic execution, satisfiability and terminal violations |
| Definitions 5.1–5.5, Lemma 5.3 | `RE.Incl`, `RE.Equiv`, `RE.nullable`, `Derivative.quotients` | A symbolic derivative denotes the correct left quotient at each valuation and matching word |
| Corollaries 5.6 and 5.8 | `Derivative.residual`, `Derivative.test`, `Derivative.nullable_iff`, `empty_prefix` | Residuality and the role of an inhabited prefix |
| Figure 6, Lemmas 5.14–5.15 | `Guided.preserves`, `Guided.simulates`, `Search.simulate` | Maintain the derivative and simulate each guided reduction in the naïve semantics |
| Theorem 5.16 | `Search.sound`, `Program.sound` | A reachable terminal state with a nonnullable continuation witnesses a violation |
| Lemma 5.18, Theorem 5.19 | `Program.no_uniform_lift`, `Guided.lift_word`, `Naive.lift_word`, `Naive.complete` | Checked limitation of the one-step statement and a separate proof of the full completeness result |
| Theorem 5.20 | `Program.residual_program`, `Search.possible`, `Search.dead` | Early falsification for the **initial** program, assuming a reachable terminating continuation |
| Corollary 6.1, Definition 6.2 | `constr_correct`, `reachable_iff`, `Qual.stratify_correct`, `intersect_correct` | Existential reachability, event algebra and trace conjunction |
| Definition 6.3, Lemma 6.4 | `Table.next_correct`, `Calc.correct`, `mixed_prefix`, `Table.test_correct`, `Table.generated` | Admissible next events and the premises of the singleton rules |
| Figure 7, Lemmas 6.5–6.6 | `Prefix.sound`, `layer_sound`, `layer_covers`, `sample`, `cover_locally`, `target_not_uniform` | Sound enumeration and valuation-local coverage |
| §§5–6 together | `Program.falsification_iff`, `finite_layers_suffice` | Each finite violation can be found by finite choices of layers, without a global bound |

## Formalization Notes

### Printed claims and checked boundaries

- **Corollary 5.8.** A path containing an impossible event has both inclusions vacuously. Its derivative need not have both nullability bits. The equivalence in `Derivative.nullable_iff` uses a realizing valuation and word.
- **Lemma 5.18.** The initial language can be ε or one call to function 0. The appended effect can be ε or one call to another function. Their concatenation covers every one-call trace. No single cut works simultaneously for both kinds of call. The proof of Theorem 5.19 makes the cut after choosing a witnessing word and still proves inclusion for the whole resulting symbolic path.
- **Theorem 5.20.** Starting the residual expression afresh loses earlier events. An append can already have violated ε while its residual unit value satisfies ε when run alone. `Search.dead` follows the paper’s proof from the original expression and retains the feasible-completion hypothesis.
- **Pages 22–23.** `empty_union` tests the displayed simplification using ε. `distance_is_not_a_falsification_bound` separates a dead continuation from a live one that rejects the empty word. The search proofs use neither shortcut.
- **Lemmas 6.4 and 6.6.** A label uniform for a union can mix hits and misses for the operands. The next-event tables carry the residuals needed for each branch. The one-inclusion-test calculation is proved for every generated label and its refinements, given exact inclusion answers. Moreover, a prefix can constrain a valuation so its derivative is unconstrained elsewhere. Requiring a single globally equivalent target for the enumeration is then too strong. The finite cover agrees for every suffix at the witnessing valuation, which suffices for completeness.

### The linked-list example

`Linked.history` applies each admission before its corresponding get, following the execution in Example 4.6. `Linked.effect` keeps Example 4.3’s second disjunct, which allows any sequence without an unlink. The four gets followed by one put always satisfy one of the disjuncts. Consequently `Linked.history_in_post` and `Linked.history_not_falsifying` exclude the proposed falsification via this history.

This is substantive even on a reachable path. In `Linked.reachable_history`, the initial links are 1 → 2 and 3 → 1. All four reads succeed and the final update leaves both 1 and 3 pointing to 2. The printed postcondition still accepts the resulting trace. `Linked.bad_not_dead`, `Linked.relink` and `Linked.split_later` check the associated derivative claims separately. No modified specification is substituted for the displayed one.

### Modeling choices

- A literal denotes a predicate on a valuation and event. The concrete language uses method identifiers, arguments and results. Formula interpretation and the Boolean algebra of qualifiers are explicit. Operators are parameters. Satisfiability and inclusion are mathematical predicates.
- Program steps share the expression rules. The two semantics update the trace independently. Closed-value substitution respects shadowing. Generated symbols have their own supply. The first-order projection presupposes well-sorted uses of binders.
- `Mode.free` admits semantic witnesses. `Mode.search` chooses from layers indexed by length. The theorem concerns existence over all finite executions. It gives no universal depth bound or termination guarantee for an implementation.
- The source-language front end, solver, scheduling heuristics, timings and benchmark measurements of §7 are outside this formalization.

### Translation scope

For Definition 4.1 use `Program.typed_falsification_iff` and
`typed_finite_layers_suffice`. Supply all declared symbolic inputs. The witness
must respect those declarations and each type issued by GenSym on its path.
Unused sorts need no inhabitants. The unrestricted results are generic lemmas
over raw assignments. Intermediate inclusions still quantify over raw worlds.
Definitions 5.1–5.2 quantify over every interpretation. Under a sorted reading,
raw inclusion is strictly stronger (`Program.inclusion_gap` uses a Boolean input).
Thus an inclusion premise can exclude a typed-only transition. Theorem 5.16 here
covers the encoded transitions. For Theorem 5.19, `Program.typed_complete`
constructs a path even with raw inclusion, keeping the given naïve result,
assignment and word. This does not require equality of the two transition sets.

`Program.sorted_before` propagates sortedness backwards through every step,
including nested lets. GenSym indexes by the number of prior generations.
Input and generated constructors are disjoint. The semantic expression interface
still permits undeclared inputs or references to future serials. Closure, complete
declarations, operator typing and theory axioms are not checked by this interface.

## Checks

From the standalone package with the pinned Lean 4.36.0 toolchain and PaperLib revision, run

```sh
lake build
lake exe runLinter --no-build Papers.derivative_guided_symbolic_execution
lake exe axioms --root Papers
```

The repository also checks every declaration in this namespace with `checks/DerivativeGuided.lean`. No other paper package is imported.
