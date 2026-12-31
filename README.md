# Formalized Papers

We formalize papers in Lean 4. We aim to cover each paper’s definitions,
algorithms, results and worked examples as fully as we can. When the authors
also published a formalization, we try to cover what it adds, too.

## How much is covered?

We’ve started tracking coverage claim by claim. The best place to look is
the individual paper’s README. Some packages map source passages to Lean
declarations and list specific gaps. Others give only a broad account of
what’s covered. There’s no uniform public index or comparable completion
percentage across papers yet. Silence about a claim leaves its status open.

* [Symbolic partial order reduction](other/compositional-symbolic-por/README.md#source-inventory)
  lists the authors’ Coq results by file and points to the corresponding
  Lean work. The counts describe what’s in the Coq sources.
* [Katamaran](journals/katamaran/README.md#coverage-against-the-v3-artifact)
  separates two questions. We’ve verified counterparts of 7 of the 64
  internal function bodies. We haven’t yet reproduced any of the 55
  verifications that the authors ran by computation.

## What does a checked proof tell me?

Lean checks the statement we wrote. We can still misread the source or
miss a hypothesis. The paper and the authors’ formalization can also
disagree. For example, can a solver satisfy
[Katamaran’s contract](journals/katamaran/README.md#formalization-notes)?
For Figure 10 read literally,
[`Printed.impossible`](journals/katamaran/Papers/katamaran/Constraints.lean#L101)
proves that no solver can. For the contract in the authors’ v3 development,
[`BooleanSolver.artifact`](journals/katamaran/Papers/katamaran/BooleanSolver.lean#L66)
proves that a concrete solver meets our Lean translation.

## Contributions and licenses

Formalized Papers is dual-licensed under [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE), at your choice (`MIT OR Apache-2.0`).
We intend to submit every eligible contribution to Google DeepMind Formal Papers.

See [how to contribute](CONTRIBUTING.md), the [license scope](LICENSE),
the [reuse record](PROVENANCE.md) and the [review checklist](PR_CHECKLIST.md).
