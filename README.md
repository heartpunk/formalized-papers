# Formalized Papers

Formalizations of papers in Lean 4.

These formalizations are intended to be correct, and we think they are probably
mostly right. They are not presented as perfect: they may be a bit off or wrong.

In some cases, they have been cross-checked against existing peer-reviewed
formalizations. Where that is the case, we have stated as much.

## GigaLean index

Formalized Papers is registered with [GigaLean](https://gigalean.org/) ([indexing request](https://github.com/ricfulop/mit-cba-gigalean/issues/20)).
The [paper index](https://api.gigalean.org/api/v1/papers?q=heartpunk%2Fformalized-papers)
lists all nine nested paper packages. As of January 1, 2027, the live
index reports 383 Lean files at revision
[`8e83561c`](https://github.com/heartpunk/formalized-papers/tree/8e83561cdafc31bc3a4213dae46872b6ba5ff128)
(snapshot `snap-9f3fad2f3fa26c7d`), including the
[Bisimulation module](https://api.gigalean.org/api/v1/search?q=Bisimulation&repo=heartpunk%2Fformalized-papers).
The two arXiv entries ([2606.21698](https://api.gigalean.org/api/v1/papers?q=2606.21698)
and [2611.28916](https://api.gigalean.org/api/v1/papers?q=2611.28916)) link
to their formalization directories at that revision.

The Next 700 Memory Models entry is indexed under its package identifier
`journal:next-700-memory-models`, rather than found by its DOI in the
paper search. Individual declaration search coverage is not yet verified:
queries for `identity_bisimulation` and `Comparison.assignment_fanout`
returned no hits at this snapshot.

## Contributions and licenses

Formalized Papers is dual-licensed under [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE), at your choice (`MIT OR Apache-2.0`).
We intend to submit every eligible contribution to Google DeepMind Formal Papers.

See [how to contribute](CONTRIBUTING.md), the [license scope](LICENSE),
the [reuse record](PROVENANCE.md) and the [review checklist](PR_CHECKLIST.md).
