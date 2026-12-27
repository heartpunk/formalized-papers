# Agreement of realized runs in the King, iFM and FAC ports

This is an independent comparison of the Lean packages in this repository.
The three ports have their own programs, interpreters, symbolic stores and path
conditions. Nothing in a paper package imports this comparison.

| Port | Native finite execution | Terminal observation |
| --- | --- | --- |
| [King label machine](../King1976/Basic.lean) | `concreteStep` and membership in `symbolicStep` | `Run` and a feasible `Leaf` at an explicit halt label |
| [iFM While](../arxiv/2606.21698/) | `Path` over `CStep` and `SStep` of `While.spec` | The residual program is ✓ |
| [FAC 2021 §2](../journals/symbolic-execution-formally-explained/) | `Basic.CStep` and `Basic.SStep` | `Star` to an empty list of commands |

## Scope and proof

The input is an arbitrary total map from numbered variables to integers.
[Syntax](Syntax.lean) uses the King port’s expressions and conditions as source syntax.
These include multiplication, equality, order, conjunction and negation. The
structured fragment has assignments, sequencing, two-armed branches and while
loops with arbitrary nesting. Each arm and body contains a command. Termination
is a control point and takes no extra step. No heap, allocation, external
input instruction, arbitrary jump or partial arithmetic occurs in this fragment.

### Which programs and steps count?

- [King §§2–4](https://madhu.cs.illinois.edu/cs598-fall10/king76symbolicexecution.pdf#page=2) · [DOI 10.1145/360248.360252](https://doi.org/10.1145/360248.360252)
  includes subtraction, a nonnegative test for IF and explicit jumps. The port
  expresses subtraction using addition and multiplication by −1 and permits richer
  guards. Assignments carry the next label and branches carry both targets.
  A loop back edge costs no separate step. Counting an explicit GO TO would repeat a store in the trace.
  The port also keeps both raw branch successors even when the path condition
  already determines the test.
- iFM Examples 1 and 4 use syntax outside this common fragment. `no_sub` and
  `no_skip` exclude primitive subtraction and Skip from the respective translation
  images. `abs_outside` rules out the literal absolute-value example by its Skip arm.
  An equivalent arithmetic encoding would still leave that arm to translate.
- FAC §2 (pp. 619–622) uses Boolean-valued expressions. This instance separates
  tests from integer expressions. On p. 619 the paper gives self-assignment as
  an example of ε, yet the assignment rule on p. 620 consumes a step.
  The port represents the empty continuation ε by the empty list.
  An identity assignment would consume a step. `skip_vs_empty` shows that iFM Skip
  records one unchanged store while empty FAC code halts immediately.

### Starting from literal iFM While

[Lowering](Lowering.lean) takes the opposite direction from `iCode`.
For any iFM While program with no termination marker (`Enabled`), `lower`
constructs shared code. Subtraction becomes addition with a factor of −1.
Disjunction uses De Morgan’s law. Skip becomes the assignment of variable
zero to itself, preserving one unchanged-store step on every input.

`Lowering.advance` steps the actual source and its re-encoding in lockstep.
`Lowering.observed` compares arbitrary finite post-store sequences and their
status. `Lowering.agreement` then connects the original iFM symbolic runs
to the compiled King program and the FAC translation at every input.
This includes nested loops, all arithmetic and guard syntax in the While
port, and the original `absProgram` by `abs_enabled` and `abs_lower`.
The old syntactic non-image results still hold. The translation preserves
observations and need not reconstruct the source syntax or raw branches.

Each entry in [Observed](Paths.lean) records a post-store, even when the
step leaves it unchanged. This preserves step counts but forgets actions.
For example, two consecutive skips and a true test with a skip in each arm
both record the initial store twice and halt. Their lowered code differs.
Conversely, Skip and the literal assignment `x₀ := x₀` share one lowering.

An endpoint counts as running only if it can step. A stuck nonterminal
has neither status, so no observation ends there. The separate FAC heap
fault example lies outside the shared language.

### Proof map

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
   FAC step lemmas preserve the intermediate stores. FAC p. 622 also
   discusses generalizing its endpoint results.
5. [Outcomes](Outcomes.lean) proves `terminal_agreement` separately for the native
   results, existentially forgetting intermediate stores. It uses the King port’s commutativity,
   iFM Corollary 1 and FAC Theorems 2.3 and 2.4. It asserts no termination guarantee.

## Boundaries

[Boundaries](Boundaries.lean) checks why the observation matters.
For every translated assignment from the initial configuration,
`assignment_fanout` proves that iFM has exactly two distinct symbolic successors.
Only the positive polarity is feasible at any input. The King and FAC ports each
have one successor. Thus even this shared source does not give equal raw trees.

The following cases use each port’s own semantics. Only the loop illustrates
a shared run. The missing label, malformed sequence and heap fault are outside
the common domain.

- `spin` gives running symbolic prefixes of every length for an infinite loop.
- `missing_label` rules out both a King step and a halt at a missing label.
- `terminal_coverage` reaches ✓ after an assignment. The incoming iFM condition
  is feasible and there is no outgoing disjunct. This is successful termination.
  `stuck_sequence` separately checks the nonterminal with ✓ as a child. Such a
  source falls outside the fragment by `enabled`.
- `Fault.reaches_fault` executes allocation and assignment for every fresh index in
  the FAC package’s §4 counterexample. A remaining test reads a field of nil.
  The receiver denotes
  nil, the field read and the negated test evaluate to ⊥, and the trace cannot step.
  `Fault.printed_boundary` connects the printed precondition to the failed execution
  and the separate checked policy. The heap example lies outside §2. The paper
  represents this failure by undefined evaluation and a blocked test.

## Check

Run `lake build Comparison` and `lake env lean checks/Comparison.lean` at the
repository root, or use `nix flake check -L` on Linux. The check scans every
comparison declaration and allows only propositional extensionality and quotient
soundness. Lean 4.36.0. AI-assisted work by Sophie Smithburg with OpenAI Codex.
