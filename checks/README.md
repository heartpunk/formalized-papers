# Reproducing the Lean and Rocq checks

Run from the repository root on Linux with Nix flakes enabled. The Docker commands
build the Lean exports in Nix, load the checker image from the Nix store, then run
Rocq without network access. No separate Git clones or prebuilt image are needed.

```sh
nix run .#check-ictac
nix run .#check-tcs
```

Set `USE_SUDO=1` for passwordless sudo Docker and `CGROUP_PARENT` for a Docker
cgroup parent if needed. Use a local daemon that can mount the Nix store. Each
container has two CPUs, 3 GiB of memory and no swap. The existing `run.sh`
entry points call the same flake commands and ignore legacy checkout arguments.

To build the image archive alone, use `nix build .#checker-image`. For a
Docker-free run, `nix flake check -L` on Linux builds each Lean target listed below, prints its
axiom report and runs the ICTAC and TCS Rocq comparisons in Nix. To keep a native receipt,
use e.g. `nix build .#checks.x86_64-linux.tcs` and inspect `result/`.
On Apple Silicon macOS the Lean development shell still supports
`nix develop -c lake build`. Run the comparison targets on Linux.

## Lean checks

Run `lake build` and then `lake env lean checks/<file>.lean` for a specific report.
The corresponding flake checks build their own prerequisites.

| Target | Report | Scope |
| --- | --- | --- |
| King1976 | [King](King.lean) | [Tree feasibility, path correspondence and commutativity](../King1976/README.md) |
| IFM | [IFM](IFM.lean) | Symbolic SOS, bisimulation and finite paths |
| FAC2021 | [FAC2021](FAC2021.lean) | Basic programs, recursion, arrays and heaps |
| Comparison | [Comparison](Comparison.lean) | [Three-way agreement](../Comparison/README.md) |
| Katamaran | [Katamaran](Katamaran.lean) | [Verification conditions, refinement and adequacy](../journals/katamaran/README.md) |
| CSE2024 | [CSE2024](CSE2024.lean) | [Compositional correctness and incorrectness](../other/compositional-symbolic-execution-for-correctness-and-incorrectness-reasoning/README.md) |
| Next700 | [Next700](Next700.lean) | [Parametric symbolic execution and memory models](../journals/next-700-memory-models/README.md) |
| DerivativeGuided | [DerivativeGuided](DerivativeGuided.lean) | [Trace semantics, symbolic derivatives and falsification](../journals/derivative-guided-symbolic-execution/README.md) |
| CSEtoSMT | [CSEtoSMT](CSEtoSMT.lean) | [Recursive contracts, logical functions and SMT queries](../arxiv/2611.28916/README.md) |
| SymbolicPOR | [SymbolicPOR](SymbolicPOR.lean) | [Symbolic partial order reduction and trace equivalence](../other/compositional-symbolic-por/README.md) |

## What runs

- The locked Lean 4.36.0 toolchain compiles both the paper and the pinned
  [lean4export sources](https://github.com/leanprover/lean4export/tree/c9f8373f8a37a65c0ed9bfd20480a3d7481a163e).
  The exporter reads the resulting modules under the same Lean version.
- [The image](checker.nix) uses stock Rocq 9.1.1, its standard library and
  [rocq-lean-import 0.0.1](https://github.com/rocq-community/rocq-lean-import/tree/d8017d9b67051c0cd6a98c785e2abe08d801c042).
  Nix pins the sources and builds the image with `dockerTools`. It contains no
  Lean toolchain. Both runners execute [the same verification script](verify.sh).
- The printed Docker receipt directory contains the Nix paths and resolved image
  ID in `provenance`. Both forms of receipt contain the Lean version, the raw
  export `Lean4.out`, the normalized `Port.out`, their SHA-256 hashes, upstream
  sources, comparison files and `rocq.log`. The importer expects the primitive
  names `Eq` and `Quot` as `eq` and `quot`. Missing requests, skipped imports and
  incomplete comparison inventories fail the run.

## What is checked

`Port.v` imports proof terms in fail mode. `Compare.v` and `Auxiliary.v` prove transport of definitions and statements between the authors' code and those imports.
`Holds` exposes imported strict propositions to Rocq. Conversions use classical logic, functional and ensemble extensionality and the importer's treatment of proof irrelevance.
Inspect `Print Assumptions` in the log for each comparison. The import environment reports definitional UIP and unsafe hierarchy for some generated declarations. Lean dependencies include propositional extensionality, quotient soundness and classical choice.
The comparison proofs relate the source statements to the imported statements under the data conversions. They compare logical content, including premises, without requiring the two proof scripts to take identical steps. For a witness in a subtype, the check compares its value and the defining property.

`inventory.sh` matches the pinned source declarations to `checked_` names, accounting for module prefixes and spelling differences. This is a coverage check. Rocq separately compiles the proofs and the generated `Audit.v`, which prints each comparison and its assumptions. The receipt includes `expected`, `comparisons`, `Audit.v` and `rocq.log`.

## Formal Aspects of Computing 2021

[Symbolic execution formally explained](../journals/symbolic-execution-formally-explained/)
is an independent translation of the [published paper](https://doi.org/10.1007/s00165-020-00527-y).
Run `lake build FAC2021` and `lake env lean checks/FAC2021.lean` from this
repository. The Linux flake runs the same check. It audits the Lean axioms and
includes the counterexamples alongside the positive results. The independent Coq development
linked in the package README is separate from these checks.

The [notes](../journals/symbolic-execution-formally-explained/README.md#formalization-notes)
explain the total local map in Proposition 3.1, the partial domain of allocation
substitution and the distinct failures of Theorem 4.5 with printed allocation
and with strict read distribution.

## iFM 2024

The [standalone package](../arxiv/2606.21698/) derives concrete and symbolic
semantics from the rule format in [arXiv:2606.21698v1](https://arxiv.org/abs/2606.21698v1).
It proves the substitution lemmas, identity bisimulation and finite-path
correctness and completeness. For Proposition 1 it checks pairwise disjointness,
the exact condition for coverage and counterexamples at termination. The
[formalization notes](../arxiv/2606.21698/README.md#formalization-notes) explain
the role of the termination symbol and the scope of the examples.

Run `lake build IFM TCS.Maps` and `lake env lean checks/IFM.lean` from this
repository, or use the Linux flake check. The latter also runs the Rocq
comparisons. The standalone iFM modules import no earlier paper.

[IFM.lean](IFM.lean) specializes Lemma 1 to the TCS expression language and
proves that evaluation and evaluation after substitution agree with the TCS
definitions. It derives the types of `TCS.comp_sub` and `TCS.comp_subB`
without using their proofs. The TCS Rocq comparison checks those types against
the journal artifact in [Auxiliary.v](TCS/Auxiliary.v). This indirect check
covers one instance of Lemma 1. It provides no Rocq comparison for Lemma 2
or the general SOS semantics.

## ICTAC 2023

Run `lake build ICTAC` and `lake env lean checks/ICTAC.lean` to audit the full
Lean namespace, including the additional paper results. The Linux flake runs
this check separately from the original Rocq comparison.


[Submission](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136) · [archived artifact](https://doi.org/10.5281/zenodo.8096802)

Nine Lean files mirror the names of the nine source files. Names use lists of bytes with round trips for Rocq strings. `Compat.v` supplies the two old arithmetic lemma names used in SmallStep. The upstream files are unchanged.
The inventory contains 124 results and five example proofs. The two examples defining programs are checked by `send_example` and `send_loop_example`.

- `send_denot_fun` covers termination and divergence. `all_branches` relates each function and domain pair, including empty domains, by structural induction and finite loop unfolding.
- `step_correspondence`, `star_correspondence`, `send_acc`, `send_pc` and `feasible_correspondence` cover trace execution. `Sstep_correspondence` and `multi_correspondence` cover direct execution.
- The type comparisons cover the artifact's versions of the main results, both directions of Proposition 1, the direct corollaries and the explicit disjointness premise of partial functionality. The limit construction extracts a value after proving unique existence.

### Scope relative to the ICTAC paper

The [ICTAC inventory](../ICTAC/README.md) separates the submission from
[additional Lean proofs](../ICTAC/Paper.lean). The Rocq comparisons preserve
the disjointness premise of `big_step_is_partial_function`, the two directions
of trace correspondence and the existence statement of direct `completeness`.
The additional proofs discharge the premise (Lemma 1), establish injectivity
on feasible canonical traces (Theorem 2) and prove uniqueness of the final
symbolic configuration for each terminating input (Corollary 2). They are
outside the Rocq inventory. Theorem 1 already holds independently of Lemma 1.

The submission and the additional proofs use WHILE with arithmetic over
natural numbers. The procedure extension in §5 remains outside this port.

## TCS 2025

Run `lake build TCS` and `lake env lean checks/TCS.lean` to audit the full
Lean namespace, including the additional paper results. The Linux flake runs
this check separately from the original Rocq comparison.


[Journal revision](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/dc73cccea813a53b40717a48d5f77c72298d87e2) · [archived artifact](https://doi.org/10.5281/zenodo.14698419)

The journal revision has different syntax. Its ten artifact translation modules and Rocq build are isolated from the conference revision.
The source inventory contains 162 completed results and two axiom statements. The audit rejects dependencies of the comparison proofs on either source associativity axiom.

- `trace_concrete`, `trace_symbolic`, `program_traces`, `program_concrete` and `program_symbolic` relate results for all traces and programs. The operational checks distinguish literal configurations from agreement of path conditions by denotation.
- `tdl_eval` and `pdl_eval` relate both logics on all formulas. Type comparisons include the weakest preconditions, determinism, loop histories under the original deterministic-body premise, symbolic execution and operational results.
- [Operational.v](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/blob/dc73cccea813a53b40717a48d5f77c72298d87e2/Operational.v#L223-L238) aborts `SE_canonical_step`. Only the proved direction `canonical_SE_step` is ported.

### Scope relative to the journal article

The [article](https://doi.org/10.1016/j.tcs.2025.115263) works with general
signatures. The artifact and this port use natural numbers, addition and order.
In §7, p. 12, Proposition 2 states a multi-step result with `σ′ = σ₁ ⋆ σ`.
Its proof uses `σ′ = σ ⋆ σ₁`. The order matters. With `σ(x) = 0`, executing
`x := 1` yields `x ↦ 1`, whereas `σ₁ ⋆ σ` still maps `x` to 0.
`canonical_SE_step` follows the proof order for one step. The multi-step
`SE_canonical` transports in the reverse direction under the premise below.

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
leaves the affected operational results conditional on unsatisfiable premises.
In particular, this does not establish the unconditional Theorem 4 or
Proposition 3(iii). The inconsistency of the syntax axioms alone does not
refute completeness up to semantic equivalence of path conditions.

### Additional Lean results

[Paper.lean](../TCS/Paper.lean) adds independent results in `TCS.Paper` without
changing the conditional declarations compared with Rocq. These proofs adapt
[Claude’s contribution via @jtheory in issue #19](https://github.com/heartpunk/formalized-papers/issues/19).

- `theorem_four` proves operational completeness without either associativity
  premise. The final substitution is exact and the final path condition agrees
  by denotation.
- `proposition_two` proves the multi-step result in the proof’s order.
  `proposition_two_printed_counterexample` checks the reversed-order failure above.
- `while_T_literal_false` rules out the literal target of Proposition 3(iii)
  in the port’s syntax. `while_T'` reaches the left-associated residual instead.

See the [TCS scope and inventory](../TCS/README.md) for the precise claims.

## Bazel migration

The extracted IFRL Lean/Bazel replay package is required at an explicit
checkout path, pinned in the hosted workflow to
[`1b748e6c`](https://github.com/heartpunk/lean-bazel-paranoid/tree/1b748e6c6a8d36b4f84b3637ae4856f2c0998dde).
From a clean checkout, using Lean 4.36.0 and Bazel 9.2:

```sh
export LEAN_BAZEL_PARANOID_ROOT=/absolute/path/to/lean-bazel-paranoid
LEAN_BAZEL_MODE=direct checks/bazel.sh fast
# Ubuntu with Bubblewrap and the workflow-pinned Nanoda patch installed:
checks/bazel.sh paranoid
```

### Adding a paper

Add the package's default library to the root `lakefile.toml`. Use its
directory as `srcDir`, empty `roots` and the same `Papers.<slug>.+` glob as
the standalone library. Each tracked `formalization.yaml` must correspond
to one root library. The shared validator accepts new packages using the
existing PaperLib pin and either supported compiler profile. Only changes
to the supported layout, settings or dependencies need infrastructure
review. CI exercises growth and rejection tests before the fast build.

### Validation

The fast Lean path builds the complete root proof and check inventory, runs
the existing lint and allowed-axiom checks as bounded Bazel tests, and captures
the elaboration-time reports as declared `//:reports` artifacts. Each
standalone paper builds in its own Bazel workspace with that package's own
compiler options. The first-party PaperLib validation helper is a Bazel
executable (`//:paperlib`) operating on those artifacts. Lake still provisions
upstream PaperLib dependencies and runs the pinned upstream tools; it no
longer builds the standalone first-party paper in this path. The existing
Lake commands remain independently useful.

The paranoid path exports Bazel-built proof roots and replays them through all
six original IFRL kernels. The upstream workflow comparison can check receipts
against the independent Lake path.

Both hosted gates use the immutable worker/checker extension
[`1b748e6c`](https://github.com/heartpunk/lean-bazel-paranoid/tree/1b748e6c6a8d36b4f84b3637ae4856f2c0998dde).
The `paranoid` gate preserves the patched Nanoda source and independent Lake
comparison. It sends the seven separate checker targets that depend on one
portable export to BuildBuddy on trusted repository builds; the patched
portable Nanoda is a declared action input. Ordinary CI accepts legitimate
remote action-cache hits, verifies each expected runner and input digest,
and still requires independent Lake replay agreement. Use the Lean workflow's
manual `validate_uncached_remote` input to require actual uncached remote
execution of each checker, native patched Nanoda parity on the exact same
downloaded export, and the fast worker's uncached smoke. This validation
already passed on [run 107](https://github.com/heartpunk/formalized-papers/actions/runs/52685717802).
For trusted repository builds the worker requires the `BUILDBUDDY_API_KEY`
secret and the pinned public IFRL image, with no local fallback.
The root and standalone compilation actions then use BuildBuddy; local
audit tests and PaperLib tools consume the resulting artifacts with the same
Lean release. Fork pull requests use the explicitly local fast path without
credentials. Hosted validation of these gates, including the complete
standalone PaperLib check and independent replay agreement, passed in
run 107. The separate hosted Rocq job also builds its Lean prerequisites in Bazel.
The old Nix derivations remain available as independent reference checks
while the Bazel migration is validated. They are not the new CI build path.

### Bazel Rocq checks

On Linux with Nix available (for dependencies only):

```sh
LEAN_BAZEL_MODE=direct checks/bazel.sh rocq
```

The pinned Nix outputs supply Lean's exporter sources, upstream ICTAC/TCS
sources, and the Rocq 9.1.1 compiler/importer plus utilities. The two selected
exports consume actual Bazel-built Lean artifacts. `//:ICTAC_comparison` and
`//:TCS_comparison` run the existing source inventory, primitive normalization,
SHA-256 checks, proof-term import, first-party Rocq compilation, and comparison
assumption audits as declared Bazel actions. `//:rocq` aggregates their receipt
directories; each contains the .vo proof artifacts and the generated Audit.vo
in addition to the original receipts. These local Rocq actions use the pinned
Nix compiler closure, not a path assumed to exist on the remote Lean worker.
With worker mode, the Lean prerequisite compilation is remote and cached.

Targeted local validation compiled both comparison proof sets, verified
197 ICTAC and 245 TCS requested imports, and matched all 129 ICTAC and 164 TCS
comparison names. The raw Lean exports and normalized importer inputs match
existing independent Nix receipts byte-for-byte. The legacy
`nix run .#check-ictac`, `nix run .#check-tcs` and `nix flake check` routes
remain independent reference validation, not substitutes for the Bazel targets.

### BuildBuddy diagnostics

Remote builds enable zstd cache compression, negotiated FastCDC chunking,
and detailed timing profiles with target labels and primary outputs. Local
audit tests use Bazel's standalone test strategy; compiler actions remain
remote. Each invocation uses a private unique diagnostics directory outside
the checkout. Raw gRPC logs are not uploaded. The uncached smoke uses a
JSON execution log for its explicit remote execution verdict; other worker
invocations use compressed compact execution logs, automatically published
by Bazel 9.2 to the private BuildBuddy organization's BES. No raw logs are
uploaded as public GitHub artifacts. CI removes the local copies on exit.

To keep compact execution logs exclusively local, set
`LEAN_BAZEL_PRIVATE_LOGS=true` on a developer invocation. This disables BES
for those diagnostic invocations, but not remote execution or caching.
Local private logs are retained for seven days in the user's cache directory
and pruned on the next invocation. JSON and compact execution logs cannot
be enabled together.
