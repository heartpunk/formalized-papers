# Symbolic Execution and Program Testing

James C. King, *Communications of the ACM* 19(7), July 1976.
[DOI](https://doi.org/10.1145/360248.360252) · [Paper](https://madhu.cs.illinois.edu/cs598-fall10/king76symbolicexecution.pdf)

## Scope

[Basic.lean](Basic.lean) models an integer fragment of §§2–5. Every variable
starts as a symbolic input. Multiplication by −1 and addition express
subtraction. Guards extend King's nonnegativity test with equality, strict
order, conjunction and negation. Labels on assignments and branches absorb
GO TO, so there is no separate jump step. Halt returns the store. Missing
labels are stuck. The model omits dynamic reads, uninitialized values,
EFFIGY and the later discussion of program proofs.

## Tree properties and commutativity

- **§4, first property.** [Tree.lean](Tree.lean) defines King's IF rule as
  a relation. A forced branch keeps its path condition. A fork requires
  evidence of inputs giving both answers under the current condition.
  A terminal node requires only a halt instruction. From the initial state,
  `Tree.property_one` derives a satisfying input and `Tree.witness` proves
  concrete replay of the whole path.
- **§4, exclusion.** `Leaf.unique` gives equality of feasible raw paths
  sharing a satisfying input from the same start. This is a statement
  about the raw representation.
- **§5.** `commutativity` relates halting concrete runs and feasible raw
  paths in both directions, including intermediate states.
  [Comparison](../Comparison/README.md) separately treats finite prefixes
  on a shared fragment. Neither result establishes termination.
- **POWER (Fig. 4).** `Tree.power_one` exhibits the one-iteration tree
  path, characterizes its condition by Y = 1 and proves Z = X for every X.

## Why there are two representations

`symbolicStep` always emits both branch successors. `Leaf.halt` requires a
satisfying input and `Leaf.realize` carries that input back through earlier
steps. `Tree.leaf_to` maps King's paths from satisfiable starts to these
feasible raw paths. It preserves each symbolic store and label, and each
condition's truth value at every input, including on forced branches.

The converse `Tree.leaf_of` has the same observations and an explicit
`Tree.DecidesPC` parameter. One input taking a raw branch cannot tell us
whether any other input can take the opposite branch. The proof asks the
parameter about that opposite condition. This package supplies no general
decision procedure. Only `Tree.leaf_of_classical` instantiates this parameter
by classical reasoning to give the unconditional reverse theorem. The first
property and POWER need neither a solver nor classical reasoning.

The tree development adapts the review and `KingCheck.lean` in
[issue #18](https://github.com/heartpunk/formalized-papers/issues/18)
(Claude Opus 5.6 via @jtheory).

## Paper and republication

The notice on p. 385 of the [paper](https://doi.org/10.1145/360248.360252)
reads “Copyright © 1976, Association for Computing Machinery, Inc.”
It permits republication of all or part of the paper without profit,
provided the republication includes that copyright notice, identifies
the publication and issue date (*Communications of the ACM* 19(7),
July 1976), and credits the Association for Computing Machinery for
granting reprinting permission.

This notice concerns the paper. It does not establish eligibility for
submission to Google DeepMind Formal Papers.
