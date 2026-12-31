# Formalization of `arxiv:2110.11700`

> This formalization is of v3 of the paper on arXiv — see [formalization.yaml](formalization.yaml) for details. All page references are to that version.

## Source & Attribution

Andrei Arusoaie and Dorel Lucanu, *Proof-Carrying Parameters in Certified Symbolic Execution: The Case Study of Antiunification*, FROM 2022, EPTCS 369, pp. 1–16. The [DOI](https://doi.org/10.4204/EPTCS.369.1) resolves to [arXiv v3](https://arxiv.org/abs/2110.11700v3). [PDF](https://arxiv.org/pdf/2110.11700v3) SHA-256 `c823fef147a3b7b048d903d5be66216476c60470ab5d73f97e95245094bf59ca`.

© A. Arusoaie and D. Lucanu. The Creative Commons Attribution notice on PDF p. 1 links to [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The arXiv record separately gives a [nonexclusive distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/). This independent AI-assisted Lean translation changes binding, notation and proof strategy as described below. No endorsement or warranty is implied. The original implementation here is offered under MIT OR Apache-2.0, with the [Apache 2.0](LICENSE) option recorded for Formal Papers. No Maude or Python source, proof file or third-party review code is incorporated.

## Main Results

Import [Main.lean](Papers/arxiv_2110_11700/Main.lean) and open `Papers.arxiv_2110_11700`.

| Paper | Lean | Scope |
| --- | --- | --- |
| §2.1, pp. 5–6 | `Signature`, `Term`, `Model`, `eval` | The sorted, total term fragment in an extracted algebra with a valuation. No freeness assumption is used. |
| Definitions 1–2, p. 7 | `Problem`, `instantiate`, `Values`, `constraints`, `phi` | Each hole carries an ordered pair. One existential assignment must satisfy the whole left or the whole right conjunction. |
| Proposition 1, p. 6, specialized elimination | `assignment`, `satisfies`, `subst`, `eliminate` | Construct witnesses and eliminate the existential block for this encoding. |
| Lemma 1, p. 8 | `Step.preserves`, `lemma1` | One decomposition at any depth preserves both instantiated terms and the set of matches. |
| Theorem 2, p. 8 | `orGen`, `Trace.valid`, `theorem2` | Every trace from a fresh hole, including unfinished prefixes, preserves the disjunction at every valuation. |
| Plotkin rule, p. 7 | `liftTrace`, `serial`, `certify`, `certified` | Structural recursion on the input, followed by serialization in child order. Reconstruct both inputs, establish no step remains and prove Theorem 2 on the actual result. Only generation requires decidable symbol equality. |
| §§4–4.1, pp. 8–10 | `emit`, `generate`, `Listing`, `generated` | Produce and validate a numbered high-level proof with a path for each rewrite, endpoints and transitivity references. |

## Formalization Notes

**Domain.** A fresh variable is its position in the tree. Old names disappear on decomposition. A node's assignments form a dependent product of its children's assignments. This represents the invariant from the initial state that each bound variable occurs once, all are used, and none occurs in a right side. It avoids capture even when input variables recur or occur on both sides. A hole with a variable on either side stays a hole, including equal variables. Decomposing identical constants leaves zero children and hence an empty substitution, extending Definition 1's nonempty requirement in the case where the printed rule exhausts the set.

These results cover the path representation of runs from the stated initial problem. There is no formal correspondence theorem to arbitrary named presentations. Definition 1 alone also allows nonlinear terms, unused entries and potentially conflicting bindings. Definition 2 requires functional substitutions and exact domains. Even then, if cyclic right sides are allowed, the unqualified Lemma 1 can fail. Take the term z and the single pair assigning successor of z on both sides. The equation z = succ z has no solution in the natural number term algebra. After decomposition the fresh y must equal the now free z. At z = 0 the result succ y matches 1. `Examples.cyclic` checks those two denotations.

**Generality.** The fresh-only rule on p. 7 need not give a least general generalization. `Examples.repeated` computes the result for cons(0,0) and cons(1,1), writing 1 for succ(0). The two independent holes allow cons(0,1) as an instance of the generalization. The common generalizer cons(x,x) excludes that instance. This concerns the generalization by itself. The shared disjunction in `phi` still excludes mixed choices. No sharing or merging rule was added.

**Worked proof.** `Examples.example2` checks the tree and all three ordered leaf pairs for the list example with variables 1 and 2 for x₁ and x₂ and 3 and 4 for l₁ and l₂. The intermediate line on p. 7 swaps the two tails. We retain input order as in the final substitutions and Example 4 on p. 10. `Examples.example4` projects the generated rows to numbers, zero-based paths and references. Steps 2.1 and 2.2 rewrite the root and child 1. Lines 3.1 and 3.2 cite (1, 2.1) and (3.1, 2.2). `Listing.next` requires an actual step and fixes both references. The proof of `generated` covers all rows and the conclusion. The Lean kernel checks typed objects. No parser or independent checker for untrusted external lists is provided.

**Proof boundary.** The proof uses algebraic semantics directly. Theorem 1's extraction from arbitrary ML models, the full Figure 1 calculus, both general Proposition 1 schemata, low-level expansions in §§4.2–4.4 and §5's tool and performance claims remain outside this translation. Figure 3 on p. 11 permits ↔ in the existential scope rule with only a freshness condition. `Examples.scopeIff` refutes that unrestricted reading by taking the fixed side false and the bound predicate true of exactly one Boolean. The high-level construction needs no such principle.

### Two separate issues in the printed schemata

- **Reference error, p. 12, §4.4.2.** DEC line k+2 cites k+1 and itself. The two instances of existential generalization are at k and k+1. Those are the premises for disjunction congruence. `Examples.decReferences` checks the index inequalities for any starting line. The subsequent references at k+4, k+6 and k+7 point backward.
- **Free variable, p. 13, §4.4.3.** Line k+12 reintroduces equations on the old z instead of carrying the fresh tuple equations from k+8. The right sides at k+12 and k+13 remove z from the binders but retain those equations. `Examples.staleEquation` takes t = z, successor for f, both arguments zero and both side predicates true. At match 1 both left sides hold. Giving the free z value 0 makes the right side fail. `Examples.stepRepair` proves the corrected two equivalences for unary f and t = z with arbitrary side propositions, retaining y = u and y = v in their respective branches. The general generator uses the fresh child pairs in `Step.dec` and avoids the printed low-level derivation.

## Checks

From the repository root run `lake build --wfail CertifiedAntiunification` and `lake env lean checks/CertifiedAntiunification.lean`. The latter audits the main declarations and executes the five-line example with a regression check. In this directory run `lake build --wfail`, `lake exe runLinter --no-build Papers.arxiv_2110_11700` and `lake exe axioms --root Papers`.
