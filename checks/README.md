# LF Lean checks

Run from the repository root with Lean 4.36.0, Bash 4+, Docker, Git and tar.
The first argument is a clone of [the authors' development](https://github.com/Aqissiaq/ICTAC-DenotSymbEx).
The second is [lean4export](https://github.com/leanprover/lean4export).
The scripts read pinned Git objects, independent of either checkout's working tree.

```sh
nix develop -c lake build
nix develop -c bash checks/ICTAC/run.sh ../ICTAC-DenotSymbEx ../lean4export
```

Set `USE_SUDO=1` for passwordless sudo Docker and `CGROUP_PARENT` for a Docker cgroup parent if needed.
The isolated container has two CPUs, 3 GiB of memory, no swap and no network.
To recreate the local image from [LF Lean](https://github.com/theorem-labs/lf-lean/tree/2c0d52ee93e808c9e09fb6852b43fe080adef8bb) when it is absent, use a fresh directory.

```sh
context=$(mktemp -d)
git -C ../lf-lean archive 2c0d52ee93e808c9e09fb6852b43fe080adef8bb | tar -C "$context" -xf -
patch -d "$context" -p1 < checks/image.patch
docker build -t lf-lean:papers-2c0d52e "$context"
```

The patch pins rocq-lean-import 0.0.1, a compatible Dune range and the image's bootstrap Lean version.
The host runs lean4export at `c9f8373f8a37a65c0ed9bfd20480a3d7481a163e` on Lean 4.36.0.
The script retains the raw export, the input with the two primitive names `Eq` and `Quot` spelled as required by this importer, and the Rocq log in the printed receipt directory.
It rejects missing requested declarations and skipped imports. The image build depends on external package repositories.

`Port.v` imports proof terms in fail mode. `Compare.v` and `Auxiliary.v` prove transport of definitions and statements between the authors' code and those imports.
`Holds` exposes imported strict propositions to Rocq. Conversions use classical logic, functional and ensemble extensionality and the importer's treatment of proof irrelevance.
Inspect `Print Assumptions` in the log for each comparison. The import environment reports definitional UIP and unsafe hierarchy for some generated declarations. Lean dependencies include propositional extensionality, quotient soundness and classical choice.
The comparison proofs relate the source statements to the imported statements under the data conversions. They compare logical content, including premises, without requiring the two proof scripts to take identical steps. For a witness in a subtype, the check compares its value and the defining property.

`inventory.sh` matches the pinned source declarations to `checked_` names, accounting for module prefixes and spelling differences. This is a coverage check. Rocq separately compiles the proofs and the generated `Audit.v`, which prints each comparison and its assumptions. The receipt includes `expected`, `comparisons`, `Audit.v` and `rocq.log`.

## ICTAC 2023

[Submission](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136) · [archived artifact](https://doi.org/10.5281/zenodo.8096802)

The Lean files mirror the names of the nine source files. Names use lists of bytes with round trips for Rocq strings. `Compat.v` supplies the two old arithmetic lemma names used in SmallStep. The upstream files are unchanged.
The inventory contains 124 results and five example proofs. The two examples defining programs are checked by `send_example` and `send_loop_example`.

- `send_denot_fun` covers termination and divergence. `all_branches` relates each function and domain pair, including empty domains, by structural induction and finite loop unfolding.
- `step_correspondence`, `star_correspondence`, `send_acc`, `send_pc` and `feasible_correspondence` cover trace execution. `Sstep_correspondence` and `multi_correspondence` cover direct execution.
- The type comparisons include both main theorems, both directions of Proposition 1, the direct corollaries and the explicit disjointness premise of partial functionality. The limit construction extracts a value after proving unique existence.

## TCS 2025

[Journal revision](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/dc73cccea813a53b40717a48d5f77c72298d87e2) · [archived artifact](https://doi.org/10.5281/zenodo.14698419)

```sh
nix develop -c bash checks/TCS/run.sh ../ICTAC-DenotSymbEx ../lean4export
```

The journal revision has different syntax. Its ten Lean modules and Rocq build are isolated from the conference revision.
The inventory contains 162 completed results and two axiom statements. The audit rejects dependencies of the comparison proofs on either source associativity axiom.

- `trace_concrete`, `trace_symbolic`, `program_traces`, `program_concrete` and `program_symbolic` relate results for all traces and programs. The operational checks distinguish literal configurations from agreement of path conditions by denotation.
- `tdl_eval` and `pdl_eval` relate both logics on all formulas. Type comparisons include the weakest preconditions, determinism, loop histories under the original deterministic-body premise, symbolic execution and operational results.
- [Operational.v](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L223-L238) aborts `SE_canonical_step`. Only the proved direction `canonical_SE_step` is ported.

### Associativity in the journal artifact

Sequencing and conjunction are associative under evaluation. The authors instead
postulate equality of raw syntax trees. Either axiom alone implies a contradiction
by constructor injectivity and disjointness.

- [`Prg_assoc`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Syntax.v#L28-L38) with three `PSkip` arguments forces
  `PSkip = PSeq PSkip PSkip` by comparing the left children.
  [`while_T`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L109-L124) uses it to reassociate the residual program.
- [`BAnd_assoc`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Expr.v#L35-L36) with three `BTrue` arguments similarly forces
  `BTrue = BAnd BTrue BTrue`. The assertion case of
  [`compose_step`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L435-L449) uses it to reassociate a path condition.
  The dependency reaches [`SE_canonical`, `seq_canonical`, `loop_complete` and operational `completeness`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L491-L647).
  [Operational `soundness`](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L380-L395) uses neither axiom.

The Lean port keeps these propositions as explicit premises. The comparison proofs
check the premises and conclusions separately. Agreement with the source therefore
leaves the affected operational results conditional.

A downstream adaptor could compare residual programs modulo reassociation and
path conditions by equality of their satisfying valuations. It would need to prove
that stepping respects those relations and reprove the affected results without
the axioms. This port preserves the published statements.
