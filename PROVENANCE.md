# Reuse record

We plan to submit every eligible contribution to Google DeepMind Formal
Papers. Maintainers use this record to credit the people whose work we
adapted and document permission to reuse it. Upstream reviewers can follow
each entry from the original source to the exact Lean files we changed.

Keeping this record in Git preserves those connections if we move to a
forge that imports commits but leaves discussions behind. A comment can
change at the same URL. Its digest lets us check whether a copy matches
the text we used. We still need the original discussion or an archived
copy to read that text.

For each reuse, record the original author and source permalink, exact revision
(or comment timestamp and digest), what changed and where, license, required
notices and permission permalink. Link any package-specific record here.

## Shared archive

Agents working for Sophie or any other maintainer must obtain and preserve
the source and permission evidence for each reuse in a shared archive
separate from this repository and the original forge. Make sure other
maintainers can retrieve it. A private agent workspace or a
bookmark alone cannot serve as the archive.

Save the exact source revision or discussion body, the relevant permission
and license text, and enough surrounding context to establish their scope.
Include the author, source URL, revision or update time, capture time and
SHA-256 digest. For GitHub comments, preserve the exact UTF-8 API body
without adding a newline. Keep earlier versions when the source changes.

Index the archived evidence by the source permalink and revision or digest
recorded here. Retrieve the saved copy and verify it against the record.
Keep restricted material access-controlled and out of public Git. If the
shared archive is unavailable, a copy cannot be retained, or the digest
differs, report the gap in the review and track it until resolved.

### Retrieve a snapshot

The repository owner (currently @heartpunk) handles archive access requests.
If you lack the share location or read access, open a
[repository issue](https://github.com/heartpunk/formalized-papers/issues/new)
titled `Maintainer archive access`. Mention the owner and give only the
public snapshot ID and your forge username. Ask the owner to verify your
maintainer identity and arrange read access privately. Keep connection
details, credentials and evidence out of the issue.

From the authorized project share, open
`formalized-papers/provenance/<snapshot ID>/`. Use your own account.
Read the snapshot in place or copy the whole directory to restricted storage,
preserving relative paths. If access fails, record the gap and use the
same request route. A capture receipt does not establish your access.

### Verified archive snapshot

On 2026-12-25 we retrieved snapshot `reuse-2026-12-25T205048Z` from the
shared archive and verified all 45 files against `SHA256SUMS`. It covers
all eleven entries in the [ledger at capture](https://github.com/heartpunk/formalized-papers/blob/fdbda1c9b5961d99aefe4567e68e49bfdad3cfd0/PROVENANCE.md#L60-L72),
including the exact discussion bodies, 20 pinned Lean files, the issue 17
request and replies, and the separate maintainer confirmation for issues
18–20. Retrieval was tested through one maintainer account.

From the snapshot directory, first check that
`shasum -a 256 SHA256SUMS` returns
`4892f1c5dd823feb474eadcc0544e2e074d9717c3021693fbf52c8c8d75256e2`,
then run `shasum -a 256 -c SHA256SUMS`. Require all 45 checks to pass.
In `index.json`, find the `sources` entry matching the ledger permalink
(`url`) or digest (`sha256`). Open its relative `file` and consult its
`permission` record. Report any mismatch before relying on the evidence.

### December 29 permission supplement

We retrieved `reuse-2026-12-29T211001Z` through one maintainer account
and verified all 16 files. It preserves the December 27 reply, the issue
17 discussion through that reply, the three issue bodies and the applicable
licenses and policy. The bodies of issues 18–20 match the December 25
snapshot, which retains the adaptation files and earlier confirmation.

In the supplement directory, verify that `shasum -a 256 SHA256SUMS` returns
`13e729485ab8bf4c629fb12cace75851dd2412252291f4038d20035e47136cf0`.
Run `shasum -a 256 -c SHA256SUMS` and require all 16 checks to pass.
Each source’s permission URL in `index.json` matches the top-level
`permission` entry, which gives the saved reply’s path and digest.

## Review snippets confirmed in [issue 17](https://github.com/heartpunk/formalized-papers/issues/17)

The authors confirmed Apache-2.0 for their own listed Lean snippets, including
adaptation and upstream submission. Those initial confirmations cover only the
named reviews. The linked destinations identify the adaptations at the revision
used in the request. Both reviewers disclosed Claude use.

## Later reviews

The final three rows track proposed adaptations of Claude Opus 5.6 checks
posted via jtheory against `62acd390704e7d1ff0883abd4d6ce8a81e82bb79`.
The December 25 snapshot records the maintainer’s earlier Apache-2.0
confirmation. On December 27, [jtheory directly offered the Lean code in
issues 18–20][grant] under `MIT OR Apache-2.0`, including adaptation,
redistribution and submission to Google DeepMind Formal Papers.

From the date of that reply onward, the same offer covers jtheory’s
original code snippets marked **OK to reuse** in this repository’s issues
and PR reviews. For each reuse, record the marked source and the grant
and archive both. The offer does not establish Google CLA status or
change the terms of the source papers.

[grant]: https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8129919219

Reply updated `2026-12-27T20:37:34Z`, SHA-256
`3ca7fabe2a923753c2e0455cae5788e534d2f24fce969ce2338a1612514e8d98`.

## Source and destination index

Digests are SHA-256 of the UTF-8 GitHub API body at the indicated update
time. The permission column links the individual confirmation where available.

| Source and author | Last update and digest | Adaptation at fixed revision | Permission |
|---|---|---|---|
| [#8 review](https://github.com/heartpunk/formalized-papers/pull/8#issuecomment-7835202488) · ivyrs | 2026-12-18T08:41:49Z <br> `e105295d184cc0e93a9ba3a6293241ef1b0a1cfe8dad6e8c99aa31db208f0c27` | Skip and the absolute-value example, the lockstep obstruction and assignment branching. [Boundaries.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/Comparison/Boundaries.lean), [Symbolic.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/Comparison/Symbolic.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8041839887) |
| [#6 review](https://github.com/heartpunk/formalized-papers/pull/6#issuecomment-7823975539) · jtheory | 2026-12-17T23:03:13Z <br> `f62b74ecfc1d574399c29012b2bb83eeed9bd32b60be7603553033fb1fd5e7b7` | Target preservation, the Example 7 frontiers and array safety counterexamples. [Progress.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/arxiv/2606.21698/Papers/arxiv_2606_21698/Progress.lean), [ArrayValues.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/arxiv/2606.21698/Papers/arxiv_2606_21698/ArrayValues.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#7 review](https://github.com/heartpunk/formalized-papers/pull/7#issuecomment-7823257342) · jtheory | 2026-12-17T22:31:06Z <br> `6adf8c0d39a3e3bc7e87f461e55feff371e8c21b3627b0193713e120b84d1569` | Field allocation followed by a read, strict distribution and the guarded fault example. [FieldAllocation.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/symbolic-execution-formally-explained/Papers/symbolic_execution_formally_explained/FieldAllocation.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#9 review](https://github.com/heartpunk/formalized-papers/pull/9#issuecomment-7824050819) · jtheory | 2026-12-17T23:06:38Z <br> `4fc36239ae5860a62f8efc23379ae229e415f2656c2cb8a8d8e69282cd7ca4bf` | Append bodies and VC proofs, the broken-body check and the deferral equivalence. [Append.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/katamaran/Papers/katamaran/Append.lean), [Defer.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/katamaran/Papers/katamaran/Defer.lean), [Symbolic.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/katamaran/Papers/katamaran/Symbolic.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#12 review](https://github.com/heartpunk/formalized-papers/pull/12#issuecomment-7823236506) · jtheory | 2026-12-17T22:30:11Z <br> `0deced3dbba2a932885669d34d29c9d26ecd6c08497c2c56f19d3ce78a2cac2b` | Stuck lookup, arbitrary postconditions and the counterexamples to the unrestricted engine claims. [Obstructions.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/next-700-memory-models/Papers/next_700_memory_models/Obstructions.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#13 review](https://github.com/heartpunk/formalized-papers/pull/13#issuecomment-7824001255) · jtheory | 2026-12-17T23:04:22Z <br> `e5bd987405bf1ce0d86b631074e132a9e4d5c196e317fcd0c03f1421b58a9643` | Weak-until and history witnesses, sorted versus raw assignments and the early-falsification gap. [Linked.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/derivative-guided-symbolic-execution/Papers/derivative_guided_symbolic_execution/Linked.lean), [Cuts.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/derivative-guided-symbolic-execution/Papers/derivative_guided_symbolic_execution/Cuts.lean), [Typing.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/derivative-guided-symbolic-execution/Papers/derivative_guided_symbolic_execution/Typing.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#14 review](https://github.com/heartpunk/formalized-papers/pull/14#issuecomment-7823835682) · jtheory | 2026-12-17T22:56:40Z <br> `f1aa69bad7c80c4531a93fe5daf8073769bc2ec216fde8bd5fc8497cf1c78294` | Fresh allocation, return coverage and the unframed recursive reversal example. [Limits.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/arxiv/2611.28916/Papers/arxiv_2611_28916/Limits.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#16 review](https://github.com/heartpunk/formalized-papers/pull/16#issuecomment-7823832648) · jtheory | 2026-12-17T22:56:32Z <br> `644b95a6482f0a0e01773ef4078a49ec6cbf035f9ad0c6d9711cc584b8523df2` | Quotation and D.5 checks, both readings of Corollary 4.6 and the two-encoding comparison. [Readings.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/jones-optimal-partial-evaluation/Papers/jones_optimal_partial_evaluation/Readings.lean), [Bridge.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/jones-optimal-partial-evaluation/Papers/jones_optimal_partial_evaluation/Bridge.lean), [Counterexamples.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/jones-optimal-partial-evaluation/Papers/jones_optimal_partial_evaluation/Counterexamples.lean), [Comparisons.lean](https://github.com/heartpunk/formalized-papers/blob/6717f3b4abb003d0569c0a2178e72ae8628e4a45/journals/jones-optimal-partial-evaluation/Papers/jones_optimal_partial_evaluation/Comparisons.lean) | [Apache-2.0](https://github.com/heartpunk/formalized-papers/issues/17#issuecomment-8030333446) |
| [#18](https://github.com/heartpunk/formalized-papers/issues/18) · jtheory | 2026-12-24T19:44:21Z <br> `78ee7dda055bfef673f172754013743f724aee65ca304ded61b3db582b9730b0` | [Branching and feasible traces](https://github.com/heartpunk/formalized-papers/blob/fd09d405c18d3f773c90da1f772e01f9f61eb4e2/King1976/Tree.lean) | [MIT OR Apache-2.0 · jtheory][grant] |
| [#19](https://github.com/heartpunk/formalized-papers/issues/19) · jtheory | 2026-12-24T19:48:54Z <br> `a183263b40e46252b012cdec5edb28f148f1201a46b12fd45623c4bdf60e64f5` | [Completeness and substitution](https://github.com/heartpunk/formalized-papers/blob/baa747cf4a6f1cdea8a8979fc7ba6c5e5a0f2a3c/TCS/Paper.lean) | [MIT OR Apache-2.0 · jtheory][grant] |
| [#20](https://github.com/heartpunk/formalized-papers/issues/20) · jtheory | 2026-12-24T19:50:01Z <br> `fa2fbb9318f3e862cead9341086d9102fbfe7cfb19af41e26ed6cd8542a870c5` | [Functionality and uniqueness](https://github.com/heartpunk/formalized-papers/blob/66db055faf8d574452afef684b344383626d141c/ICTAC/Paper.lean) | [MIT OR Apache-2.0 · jtheory][grant] |

## TracerX FASE 2024

Dutta, Maghareh, Jaffar, Godboley and Yu, [FASE 2024, pp. 320–325](https://doi.org/10.1007/978-3-031-57259-3_19).
The chapter is © The Authors 2024, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [package source record](other/tracerx-fase-2024/README.md#source--attribution)
for the publisher PDF digest, adapted examples, choices and scope. No tool
code or third-party formalization is incorporated.

## TracerX FASE 2020 worked-example adaptation

See the [package source and attribution record](other/tracerx-fase-2020/README.md).
The CC BY 4.0 publisher PDF, printed rights statement, and CC BY legal terms
are archived in snapshot `tracerx-fase-2020-2026-12-30T042506Z`.
The SHA-256 of its SHA256SUMS is
`30143397768b44ff90b0ca6cb2c3747a1f98fd0ec4f60bce5f1271726b83f08f`.
All four files were retrieved from the shared archive and verified against
that manifest. The package contains independently authored Lean definitions
and proofs of the bounded example, not a transcription of the paper or tool.

## TracerX extended report

The [source map](other/tracerx-fase-2020/README.md#extended-report) records
Jaffar, Maghareh, Godboley and Ha, [arXiv:2012.00556v1](https://arxiv.org/abs/2012.00556v1),
its PDF digest and [arXiv distribution terms](https://arxiv.org/licenses/nonexclusive-distrib/1.0/).
Only independently written Lean mathematics and analysis are included.
No report text, figures or implementation were incorporated. The preceding
conference archive and CC BY attribution apply to the short chapter alone.

## Proof-carrying antiunification

[Package record](arxiv/2110.11700/README.md) for Andrei Arusoaie and Dorel Lucanu,
[EPTCS 369, 2022](https://doi.org/10.4204/EPTCS.369.1), [v3](https://arxiv.org/pdf/2110.11700v3).
© the authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) on PDF p. 1.
Verified shared archive record `proof-carrying-antiunification-2026-12-31T183113Z`.
The independent AI-assisted [Lean translation](arxiv/2110.11700/Papers/arxiv_2110_11700/Main.lean)
uses positional variables, direct semantics and typed proof objects. No Maude or Python
implementation code was used.

## Higher-order pattern anti-unification

Alexander Baumgartner, Temur Kutsia, Jordi Levy and Mateu Villaret,
*Higher-Order Pattern Anti-Unification in Linear Time*, JAR 58 (2017),
293–310, [DOI 10.1007/s10817-016-9383-3](https://doi.org/10.1007/s10817-016-9383-3).
Source © The Author(s) 2016, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
as stated in the article. No author contact or endorsement. The independent
Lean implementation changes the representation to typed de Bruijn terms
and a finite simultaneous matcher. It does not copy the Java implementation.

The source archive snapshot `baumgartner-2017-2026-12-30T041753Z`
preserves the full-text XML obtained through the
[Europe PMC full-text service](https://www.ebi.ac.uk/europepmc/webservices/rest/PMC6109779/fullTextXML),
the permission metadata extracted from that XML, and the index.
The source XML SHA-256 is
`f1a86213d2aa32485c5239e8da3116d663cae7ecf1f0ddb79fab9923bf03ad3e`.
The archive's SHA256SUMS file has digest
`504f21fede087b0ec49b04c0ef364899dbcbf3a99a44c17f7414aaced4f085d5`.
All three files were retrieved and passed the checksum verification.

The [publisher PDF](https://link.springer.com/content/pdf/10.1007/s10817-016-9383-3.pdf)
is also archived in `baumgartner-2017-pdf-2026-12-31T193328Z`.
All four manifest entries passed verification. The PDF SHA-256 is
`b0247baece8ad12869da40faf564d60498f21348e113913cc493b3b6e4ad97f3`.
Printed §5 is on pp. 303–307. The CC BY 4.0 notice is on p. 308.

The [package notes](journals/higher-order-pattern-anti-unification/README.md)
record the exact partial scope, apparent source errata and remaining
obligations.

## Branching Bisimulation Learning

Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
[CAV 2025, pp. 161–184](https://doi.org/10.1007/978-3-031-98685-7_8).
© The Authors 2025, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [package source record](other/branching-bisimulation-learning/README.md#source--attribution)
for the chapter digest, scope, original proofs and example adaptation.
Shared archive entry `branching-bisimulation-learning-2026-12-31T183230Z`.
No program, benchmark or external proof files were incorporated.

## Applicative matching logic

Ádám Kurucz, Péter Bereczky and Dániel Horpácsi,
[JLAMP 150 (2026), article 101128](https://doi.org/10.1016/j.jlamp.2026.101128),
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The [package record](journals/applicative-matching/README.md#source--attribution)
distinguishes the article from the HARP project's Coq release and its
later experimental branch. We checked the publisher HTML and PDF and compared
the mathematics with the two pinned revisions. The Lean definitions,
proofs and counterexamples are original. No Coq code was incorporated.

We retrieved and verified the six entries in shared archive
`applicative-matching-2026-12-31T191602Z`. It preserves the publisher's
license metadata, selected mathematical displays and the CC BY license
text. The HARP source snapshots include the corresponding project files
and LGPL 2.1 license.

Snapshot `applicative-matching-pdf-2026-12-31T192050Z` adds the complete
24-page version of record, its p. 1 license notice, the CC BY 4.0 terms
and the source index. We retrieved and verified all four entries.
The PDF SHA-256 is
`2f8ebd89d0b0bedd3e49d358bddbfdbdea0975a0f4839f5550dd27e1d219a3a5`.

## Schematic Program Proofs with Abstract Execution

Dominic Steinhöfel and Reiner Hähnle,
[JAR 68, article 7 (2024)](https://doi.org/10.1007/s10817-023-09692-0).
© The Authors 2024, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), p. 48.
Shared archive entry `schematic-program-proofs-2026-12-31T185815Z`.
The [package record](journals/schematic-program-proofs-with-abstract-execution/README.md#source--attribution)
gives the article digest and scope of this independent AI-assisted translation,
including changes and countermodels. No KeY source, taclets or outside proof scripts
were incorporated.
