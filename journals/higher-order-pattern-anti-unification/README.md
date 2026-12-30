# Higher-Order Pattern Anti-Unification in Linear Time

Alexander Baumgartner, Temur Kutsia, Jordi Levy and Mateu Villaret,
*Journal of Automated Reasoning* 58 (2017), pp. 293–310.
[Published article](https://doi.org/10.1007/s10817-016-9383-3) ·
[open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6109779/).

This is an independent, AI-assisted Lean adaptation of part of the article,
not a port of its Java artifact and not an author-endorsed formalization.
The paper is © The Author(s) 2016, CC BY 4.0; the paper and any adapted
source material retain [those terms](https://creativecommons.org/licenses/by/4.0/).
Original Lean implementation work is offered under MIT OR Apache-2.0
(see repository license).
The package metadata selects the Apache-2.0 option for Formal Papers validation.

## Checked scope (partial)

| Source | Lean |
|---|---|
| §2, simple types, terms, η-long β-normal terms, Miller patterns | [Syntax.lean](Papers/higher_order_pattern_anti_unification/Syntax.lean) |
| Definition 2, simultaneous permuting matcher and uniqueness under the occurrence premise | [Matcher.lean](Papers/higher_order_pattern_anti_unification/Matcher.lean) |
| Example 1, first bullet, final merging matcher and resulting pattern's shape | [Examples.lean](Papers/higher_order_pattern_anti_unification/Examples.lean) |
| Lemma 4, counterexample to literal unrestricted statement | [Examples.lean](Papers/higher_order_pattern_anti_unification/Examples.lean) |

Terms use typed symbols and de Bruijn indices. The mutually inductive
normal/neutral judgments express the paper's η-long β-normal grammar;
`LongNormal.hasType` establishes the type of every term it accepts.
`Pattern` restricts free heads to distinct η-expanded bound variables;
the two input terms of anti-unification need not be patterns.

The matcher operates on a list of pairs, with exactly one map across the
whole list. It aligns the free-symbol occurrences in corresponding terms,
collects the candidate bindings, and checks bijectivity, types, preservation
of symbols outside the domain, and equality of the renamed terms.
`matcher_sound`, `matcher_complete`, and `matcher_unique` establish
soundness, existence of a returned candidate given a matcher on the
specified occurrence domain, and extensional uniqueness. These are
syntactic results for the de Bruijn representation, without a separate
proof of normal-form uniqueness for βη-equivalence.

The implementation is not a claim about the paper's complexity. In
particular, list search and equality checks need not be linear-time. The
paper's word-cost assumption, phase decomposition and indexed shared
representations remain to be formalized.

## Source observations

- The first bullet of Example 1 gives two disagreements sharing a
  metavariable through a simultaneous swap of arguments. The Lean
  example reconstructs this matcher without supplying the swap to
  the algorithm. The full transformation sequence and instance
  substitutions are future work.
- In the second bullet of Example 1, the inputs have rigid head `g` but
  the printed result has rigid head `f`. The rule Dec preserves the
  head; this appears to be a typographical error.
- Theorem 3's abstraction step writes the binder substitution in the
  opposite direction to rule Abs. Its proof also assumes without loss
  of generality that the compared pattern is already an lgg; the
  eventual formal proof must establish that existence or avoid the
  premise.
- Lemma 4 states its hypotheses for arbitrary selected variable sets.
  With `t = f(y,x)`, `s = f(y,y)`, `D = {x}`, `R = {y}`,
  a valid matcher sends `x` to `y`. The prescribed closures are
  `λx.f(y,x)` and `λy.f(y,y)`, which are not α-equivalent.
  The Lean examples verify the occurrence hypotheses, typing, long
  normality, successful matching and inequality of the closures. This
  does not refute the merge application, where selected variables
  originate as globally fresh bound names. A future formalization of
  Lemma 4 must state and justify its freshness condition.
- The paper's generality relation is most naturally a preorder before
  taking the mutual-instance quotient; Theorem 4 expresses mutual
  generality. Our initial slice has not yet defined that relation.

## Remaining paper scope

General capture-avoiding higher-order substitutions and βη-equivalence,
AUP transition semantics (Definition 1; Dec, Abs, Sol, Mer),
Theorems 1–4/Corollary 1, Lemmas 1–6 and Theorem 5, including the
word-versus-bit cost distinction, remain outside this milestone. The
functional reduction of Lemma 4 under the proper freshness premise is
also not yet proved; the exact simultaneous matcher is proved instead.

## Validation

From the repository root:

```sh
lake build --wfail HigherOrderPatternAntiUnification
lake env lean checks/HigherOrderPatternAntiUnification.lean
```

The standalone package additionally uses the repository's pinned PaperLib
validation path. No Mathlib or PaperLib modules are imported by the proofs.
See [source provenance](../../PROVENANCE.md#higher-order-pattern-anti-unification).
