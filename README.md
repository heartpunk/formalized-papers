# Formalized Papers

Formalizations of papers in Lean 4.

These formalizations are intended to be correct, and we think they are probably
mostly right. They are not presented as perfect: they may be a bit off or wrong.

In some cases, they have been cross-checked against existing peer-reviewed
formalizations. Where that is the case, we have stated as much.

## Reading a formalization

The published paper and the authors’ proof development can differ. Check
the package README for the edition, the artifact revision and the Lean
declarations that address each claim. A proof about the artifact leaves
the corresponding paper claim open until someone checks that the statements
and assumptions agree. The same applies in the other direction.

For example, [Katamaran’s solver contracts](journals/katamaran/README.md#formalization-notes)
give different answers to a concrete question. Can any solver satisfy the
contract? For the literal reading of Figure 10,
[`Printed.impossible`](journals/katamaran/Papers/katamaran/Constraints.lean#L101)
proves that none can. For the result-indexed contract in the authors’
v3 artifact,
[`BooleanSolver.artifact`](journals/katamaran/Papers/katamaran/BooleanSolver.lean#L66)
exhibits a solver that meets the Lean model of that contract.

In `formalization.yaml`, use `relationship: formalizes` for a source the
package actually translates. This can describe a partial translation.
If you worked from the artifact alone, identify its exact revision and
use `relationship: background` for a paper cited only for context.
In the package README, distinguish checked proofs and counterexamples
from conditional results, proposed repairs and statements still awaiting
proof. Flag any source you could not check.

## Contributions and licenses

Formalized Papers is dual-licensed under [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE), at your choice (`MIT OR Apache-2.0`).
We intend to submit every eligible contribution to Google DeepMind Formal Papers.

See [how to contribute](CONTRIBUTING.md), the [license scope](LICENSE),
the [reuse record](PROVENANCE.md) and the [review checklist](PR_CHECKLIST.md).
