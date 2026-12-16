# Agreement of King, iFM and de Boer–Bonsangue

This is an independent comparison of the Lean packages in this repository.
The three ports have their own programs, interpreters, symbolic stores and path
conditions. Nothing in a paper package imports this comparison.

| Port | Native finite execution | Terminal observation |
| --- | --- | --- |
| [King 1976](../King1976/Basic.lean) | `concreteStep` and membership in `symbolicStep` | `Run` and a feasible `Leaf` at an explicit halt label |
| [iFM While](../arxiv/2606.21698/) | `Path` over `CStep` and `SStep` of `While.spec` | The residual program is ✓ |
| [FAC 2021 §2](../journals/symbolic-execution-formally-explained/) | `Basic.CStep` and `Basic.SStep` | `Star` to an empty list of commands |

## Scope and proof

The input is an arbitrary total map from numbered variables to integers.
[Syntax](Syntax.lean) uses King's expressions and conditions as source syntax.
These include multiplication, equality, order, conjunction and negation. The
structured fragment has assignments, sequencing, two-armed branches and while
loops with arbitrary nesting. Each arm and body contains a command. Termination
is a control point and takes no extra step. No heap, allocation, external
input instruction, arbitrary jump or partial arithmetic occurs in this fragment.

1. `evalI`, `evalF`, `guardI` and `guardF` prove preservation for the two
   expression translations. `Layout` checks only instructions and jump targets.
   [Layout](Layout.lean) proves `compiled` for every source, with entry 1 and
   halt 0. The comparison also accepts any other layout with a halt continuation.
2. [While](While.lean) derives the structured rules from the iFM interpreter.
   [Steps](Steps.lean) proves `advance` by induction on the layout. The three
   configurations remain linked after each native step. Determinism makes the
   correspondence work in either direction.
3. [Paths](Paths.lean) proves `finite_agreement` for all finite prefixes, including
   length zero. The observation keeps every post-store in order, including repeats.
   The final status is running if another step exists or halted at a native terminal.
   A stuck nonterminal satisfies neither. The initial store is fixed separately.
4. [Symbolic](Symbolic.lean) proves `symbolic_agreement` at any fixed input.
   Each port supplies its own step projection and lifting theorems. Feasibility of
   the last symbolic state implies feasibility throughout. This compares instantiated
   runs, without identifying formula syntax or the branching of raw symbolic trees.
   FAC's step lemmas support this stronger finite-prefix comparison.
5. [Outcomes](Outcomes.lean) proves `terminal_agreement` separately for the native
   results, existentially forgetting intermediate stores. It uses King's commutativity,
   iFM Corollary 1 and FAC Theorems 2.3 and 2.4. It asserts no termination guarantee.

## Boundaries

[Boundaries](Boundaries.lean) includes the following checked cases.

- `spin` gives running symbolic prefixes of every length for an infinite loop.
- `missing_label` rules out both a King step and a halt at a missing label.
- `terminal_coverage` reaches ✓ after an assignment. The incoming iFM condition
  is feasible and there is no outgoing disjunct. This is successful termination.
  `stuck_sequence` separately checks the nonterminal with ✓ as a child. Such a
  source falls outside the fragment by `enabled`.
- `Fault.reaches_fault` executes allocation and assignment for every fresh index in
  the FAC §4 example. A remaining test reads a field of nil. The receiver denotes
  nil, the field read and the negated test evaluate to ⊥, and the trace cannot step.
  `Fault.printed_boundary` connects the printed precondition to the failed execution
  and the separate checked policy. The heap example lies outside §2. The paper
  represents this failure by undefined evaluation and a blocked test.

## Check

Run `lake build Comparison` and `lake env lean checks/Comparison.lean` at the
repository root, or use `nix flake check -L` on Linux. The check scans every
comparison declaration and allows only propositional extensionality and quotient
soundness. Lean 4.36.0. AI-assisted work by Sophie Smithburg with OpenAI Codex.
