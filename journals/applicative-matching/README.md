# Unification and anti-unification in applicative matching logic

**Partial semantic formalization.** We checked the [version of record](https://www.sciencedirect.com/science/article/pii/S2352220826000209) in HTML and PDF. Sections 5 and 8 describe mechanization of the development, including anti-unification. The cited release and later branch inspected below leave gaps. We separate the journal claims, the observed Coq sources and our own repairs.

## Source & Attribution

The 24-page publisher PDF has SHA-256 `2f8ebd89d0b0bedd3e49d358bddbfdbdea0975a0f4839f5550dd27e1d219a3a5`.
Page 1 credits © 2026 The Authors and specifies CC BY 4.0.
See the [source receipts](../../PROVENANCE.md#applicative-matching-logic).

Ádám Kurucz, Péter Bereczky and Dániel Horpácsi, [*Unification and anti-unification in applicative matching logic*](https://doi.org/10.1016/j.jlamp.2026.101128), Journal of Logical and Algebraic Methods in Programming 150 (2026), 101128, PII S2352220826000209. [Publisher metadata](https://api.elsevier.com/content/article/PII:S2352220826000209?httpAccept=text/xml) and [Crossref](https://api.crossref.org/works/10.1016/j.jlamp.2026.101128) identify the version of record as [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). No endorsement or warranty is implied. This independent AI-assisted Lean study uses direct model semantics, a new representation and original proofs. Original implementation under MIT OR Apache-2.0, with the [Apache option](LICENSE) recorded for Formal Papers.

References 20 and 26 identify HARP Project’s [release v1.0.16](https://github.com/harp-project/AML-Formalization/releases/tag/v1.0.16) and [PR 431](https://github.com/harp-project/AML-Formalization/pull/431) (head 234bdce95637280d97b4b83357e06228f5d6ac9a). The release is the merge revision used for [U, Unification.v](https://github.com/harp-project/AML-Formalization/blob/01e7fc771dc7db979ca1896e9bb82ac18688a7a3/matching-logic/src/Experimental/Unification.v). Reference 27 names a moving branch. [A, Anti.v](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Experimental/Anti.v) is the branch tip inspected, dated September 7, 2025, later than the bibliography’s April 30, 2025 access date. The repository carries [LGPL 2.1](https://github.com/harp-project/AML-Formalization/blob/01e7fc771dc7db979ca1896e9bb82ac18688a7a3/LICENSE). We consulted these files as mathematical references only. No Coq source was incorporated or built.

## Main Results

Import [Figures.lean](Papers/applicative_matching/Figures.lean) and open **Papers.applicative_matching**. All five modules use Std.

### Journal

Page numbers refer to the PDF. The sequent calculus appears in Figures 1–3
(pp. 5–6). The rules mentioned at the end of §4.2 are in **Table 2**
(p. 10), although the text points to Figure 2, which defines definedness.
Figure 4 (p. 11) compares the two decompositions. Figure 5 (p. 14) shows
the derivation for Example 3. Table 3 and the anti-unification example
span pp. 15–16. Definition 25 and the statements of Lemma 13 and
Theorem 5 are on p. 16. Section 5.1 (p. 18) describes the implementation's
different binding convention.

| Source | Lean | Scope |
| --- | --- | --- |
| Definitions 9–15 | inst, compose, mostGeneral, noPrintedMGU | Left-to-right substitutions, right-side composition, extensional equality on terms and comparison against unifiers only. |
| Definition 24, Properties 1–4 | sat, satCons, satRewrite, rewriteAll | Concrete lists. Substitution invariance here requires the equation to hold. No abstract representation theorem. |
| Table 2 and §4.4 | Decision, selectRule, terminalIff, conflicting, repeats | All seven rules on the selected head. Every nonempty list of term pairs admits a decision, including solved lists. |
| Lemmas 6–9 | extract, intersect, replaceDen, instDen | Semantic predicate extraction, singleton overlap and substitution in the binder-free fragment. |
| Lemmas 10–11 | stepEquiv, traceEquiv | Successful prefixes with explicit separation at the given model and valuation. |
| Theorem 4 and Corollary 1 | solved, conjunction, constrained | Repaired premises, as explained below. |
| Examples 1 and 3 | Example3.unifies, Example3.equalities, Example3.example3 | Check the printed ground answer by computation and prove the first conjunction identity at every valuation of a pairing algebra. See the separate trace below. |
| Lemma 12 | matching | Singleton equality under some assignment iff the closed singleton is contained in the union over assignments. Assumes the fixed side independent of the assignment. |
| Table 3, Definition 25, Lemma 13 and Theorem 5 | projection, normal, exactMeaning, disjunction | Computed shared result in the data algebra. For the literal all-free-variable quantifier see printed, deleteQuantifiers and literalFailure below. General preservation with repaired binding remains open. |
| Lemma 14, Theorem 6 | replaceAgrees, eqcon | Semantic congruence at all valuations, with sequential substitution on the binder-free fragment. |

**Figure 4 (p. 11).** Comparison.sameArity checks the two curried decompositions with explicit list permutations. sameHead checks Delete and rules out failure on either remaining variable-symbol pair. distinctHeads checks left clash on unequal symbols. arityMismatch checks right clash on an application against a symbol. These proofs concern the lower, applicative traces. The polyadic panels supply the comparison inputs.

**Figure 5 (p. 14).** Example3.figureFive checks all 21 rule applications in display order using Move and Run. Table 2 inserts the function pair first and the argument pair second. In a list with insertion at the head, Decision.dec therefore puts the argument pair first. The display puts the function pair first, as does Move.dec. The traces permute the selected pair to the front and restore display order after each action. Both Orient steps require a nonvariable left side. The three Elimination checks establish that z does not occur in O, x does not occur in S y and y does not occur in S O. The final row lists x,z,y. asBindings swaps the last two equations to match the x,y,z order of the substitution in the text. This permutes equations, without assuming that sequential substitutions commute. viaTrace consumes this run in the conjunction theorem. The semantic premise ConstructorSep concerns term applications at one valuation. fromPairing discharges it for the data algebra. The trace proof is independent of the earlier direct algebraic calculation.

The trace only needs separation for constructor-headed applications.
`figureFiveData` checks this side condition at all nine decompositions.
`ConstructorModel.figureWithDefinedness` establishes the conjunction identity
in the tree model at every valuation. Variables may occur as data, and
symbol 4 is reserved for definedness. This avoids assuming separation for
arbitrary applications of the definedness operator, which gives the same
whole carrier on different inputs.

**Shared example (p. 16).** Page16.replay executes the 15 indicated Table 3 moves on the two ground lists, using zero-based indices and renumbering after each insertion or deletion. Page16.sharing checks both sides of Delete2. Two distinct holes, 0 and 2, initially carry the same constructor pair. After sharing, both positions refer to 0. The next Delete1 replaces both occurrences. The final two residual pairs have opposite orders. Page16.compareSchedules checks that decoding the final state gives exactly the result of generalize, which shares keys immediately. This ground replay does not implement capture avoidance for arbitrary open inputs.

**Composition.** In Definitions 9–14 every proposed most general unifier has a finite list of keys. Pick a variable outside those keys and append a binding to a constant. Both substituted inputs remain equal after that extra replacement. No right-side-only composition can change this variable, contradicting Definition 11 on that variable. The proof uses natural-number variables and a signature with constants. This obstruction already applies to the reflexive problem. It concerns the printed all-terms comparison. Restricting comparison to input variables or changing composition would change the definitions. Theorem 3 and Theorem 4 have an impossible antecedent here. Our useful conjunction theorems instead consume actual traces or computed bindings.

The sameEffect comparison also fails to respect this composition. The empty list and a singleton identity binding act identically on every term. Composing both on the right with a binding of that variable to a constant distinguishes them (compositionFailure).

**Free variables and residuals.** Definition 2 uses FV for all free variables. Start Table 3 with fresh x, input terms y and y, and the single binding x ↦ (y,y). This meets Theorem 5’s displayed nonmembership condition, despite the conflicting words about freshness. Delete1 replaces x by y and removes the binding. Definition 25 initially binds x, so the constraint x = y forces the match to be the original value of y. After deletion it binds y itself. Taking the empty conjunction of Definition 15 as true, the result ∃y.y matches every element. With y valued at a, b now matches even though it matched neither the initial problem nor y ∨ y. This refutes the semantic readings of both Lemma 13 and Theorem 5 with the printed binder. The calculation works in any model with two distinct elements and uses no constructors. The concrete instance uses the definedness model below. No nonderivability theorem about the sequent calculus is asserted.

Theorem 5’s prose instead requires the variable to occur free in both inputs. For the two inputs x and x, the zero-step run already gives ∃x.x with a reflexive equality. proseFailure checks that any other element is an extra match. ConstructorModel.bothReadings witnesses both failures with finite trees as values. The distinguished operator returns the whole carrier on each argument (definedness). All other heads construct ordered nodes, so constructor-headed applications have singleton values and satisfy separation (appValue and constructorInj). This model does not assume injectivity when the operator is the distinguished element. No characterization of all term-algebra theories is claimed.

Section 5.1 instead describes as many binders as there are residual entries. With none left, the free input y stays free. The last conjunct of deleteQuantifiers verifies the original singleton meaning with that convention. This is distinct from the raw binder capture issue in the Coq substitution implementation.

**Failure and progress.** Table 2 allows the pair (x,x) to fail by Occurs or disappear by Delete. The reachable failure result ⊣ is terminal. The interpretations coincide for every valuation, so the semantic failure conclusion of §4.4 is false on that run. The overlap proof does not supply an object-level derivability premise for the converse. Elimination on the sole pair (x,c) can repeat unchanged but that pair is already solved by Definition 20. In unsolvedLoop, decomposing (f x,f c) exposes (x,c) alongside (f,f). Before Delete removes (f,f), the latter pair prevents solved form while elimination still returns exactly the same problem. These are literal rule applications. A strategy prioritizing Delete and requiring progress would be additional, so the unrestricted relation supplies no runtime guarantee for the discussion in §5.

**Data fragment.** Section 4.3 assumes definedness and injectivity on constructor applications. Terms.lean models the ordinary term sublanguage separately. Its total algebra does not encode the distinguished definedness operation, whose application must return the whole carrier. Pairing is an explicit hypothesis about the operation on data. No extension theorem to the full logic or sequent derivability is claimed. In particular the following unrestricted Coq counterexamples do not refute the journal's constructor-restricted rules.

**Two stopping conditions.** Definition 20 and the premise of §4.4
(pp. 13–14) differ. `Example3.solvedNotTerminal` checks that Figure 5
ends in solved form with Elimination still enabled. `terminalIff` shows
that the empty list is the only terminal nonfailure list of term pairs in
this representation. Its proof uses `selectRule`, one possible selector.
Table 2 guards Orient with a nonvariable test. HARP U permits Orient even
between variables. `Move.orient` captures the general symmetry of semantic
equality. The four sequent implications in §4.4 remain open as derivability
claims, including the two converses on p. 14.

### First-party artifacts

| Source | Checked result | Difference in scope |
| --- | --- | --- |
| U 90–127, 748–789 | conjunction | Both conjunction identities for two singleton inputs and an actual trace ending in bindings. |
| U 128–205, 230–257 | replaceDen, instDen, recover | Ordered substitution preserves denotation under the simultaneous equations. Even cyclic lists are allowed. |
| U 540–570, 584–660, 669–746 | stepEquiv, traceEquiv, solved | For one fixed model and valuation, nonfailure moves preserve satisfaction. Decomposition requires separation at the selected application pair. The trace theorem uses a list up to permutation and permits cyclic elimination. |
| U 576 | notSeparating | An empty right operand refutes unrestricted injectivity. |
| U 662–677 | noMapFactors, noUniversalFactor | Composition preserves length. Factoring every list would require length zero and one simultaneously. |
| U 795–906 | exampleBindings, constrained | Execute decomposition and orientation, obtaining x = g y, y = one, z = g x. Both identities follow for every successful result on terms in an injective applicative algebra. |
| A 18–41, 180–232, 344–383, 431–543 | generalize, projection, normal | Structural recursion decomposes both applications, deletes equal leaves and reuses equal ordered pairs. Both projections recover the inputs. |
| A 269–308 | exactMeaning, output, initialFailure, deleteFailure | The existential branch is possible precisely when each residual on that side denotes a singleton and the projected input matches. A symbol denoting two ordinary values gives counterexamples to the unrestricted initial and delete claims. |
| A 545–553 | decompositionFailure, disjunction | One simultaneous decomposition can lose a match even when the initial application denotes a singleton.  The computed template preserves disjunction for all terms under total single-valued symbol and application interpretations. No injectivity needed. |
| A 40 and Substitution.v 8–25 | captureFailure | Removing a duplicate under an existential captures an index in the raw pattern language. |

## Formalization Notes

**Other branch results.** At the same later revision as A, [MatchingEquivs.v 140–193](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Experimental/MatchingEquivs.v#L140-L193) ends exists_equal_equiv_in_exists_many (Lemma 12) with Qed, under closure, well-formedness, μ-freeness and functionality hypotheses. This file is absent from the build manifest. [FOEquality_ProofSystem.v 812–899](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Theories/FOEquality_ProofSystem.v#L812-L899) contains equality_elimination_functional_subst and eqcon (Lemma 14 and Theorem 6), both ending in Defined. This file appears on [manifest line 56](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/_CoqProject#L56). In particular its line 868 uses a right fold. For [x ↦ y, y ↦ c], x becomes y by that fold and c by Definition 9’s left-to-right order (orderDiffers). Both congruences hold in our fragment. eqconRight derives the right fold from eqcon by reversing the list. These observations are from source inspection, without a Coq build.

**Binding the inputs.** [Unif.v, lines 13–50](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Experimental/Unif.v#L13-L50)
starts each input's numbering at zero and uses the larger of the two
variable counts. Section 4.4 (p. 13) uses one enumeration covering the union.
For distinct x and y, `Binding.differentSlots` checks that x and S y can
overlap with two slots. With separate numbering, each free-variable set
has just one element, so both use slot zero. The resulting equation
requires a finite constructor tree equal to its own successor. The
experiment is outside the Coq build manifest and ends mid-proof. The
example distinguishes the two encodings. It makes no claim about the
experiment's conditional goal, which also requires a terminal run.

**Witness model.** The three elements are a, b and d. Symbols 0 and 1 denote {a,b}, symbol 2 denotes {d}, and symbol 3 denotes {a}. Application headed by d yields the entire carrier. All other applications yield {a}. See [Definedness_Syntax.v](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Theories/Definedness_Syntax.v#L53-L66) lines 53–66 and 161–179 and [Definedness_Semantics.v](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Theories/Definedness_Semantics.v#L577-L582) lines 290–295, 577–582, 611–617 and 689–693. axDefined covers every valuation. equalAtIff proves totality of the pointwise biconditional equivalent to equality of denotations. Thus these examples respect definedness.

For arbitrary predicates, `equalAtDoubleNeg` gives pointwise double
negation constructively. `equalAtDecidable` recovers equality given
membership decisions. `witnessMembership` computes them for the whole
binder-free fragment in this model, so `equalAtWitness` needs no such input.
Only the unrestricted corollary `equalAtIff` uses classical logic here.

**Capture.** For two identical residuals (s,s) with s denoting {a}, use the template ∃ b₂. A line 40 removes the second pair and replaces index 1 with index 0. [Substitution.v](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Substitution.v#L8-L25) increments the target under a binder while leaving the replacement unchanged. The resulting ∃ b₀ matches every element. The initial template matches only a. Both satisfy the depth test of [Pattern.v](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Pattern.v#L259-L272) at their respective arities. This example concerns raw well-formed problems, outside the generated term runs.

**Source status.** The later branch splits unification into additional modules. Admissions below refer to the release only. At the inspected branch revision [the build manifest](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/_CoqProject) omits Anti.v. That unfinished file refers to varsAUP at lines 352–354 and 373–374 without a definition in the inspected source tree. The algorithm and aborted final goal are textual evidence only.


**Unification.** U admits Lemma₂ (195), the set-fold lemma (399) and Lemma₃ (660). It postulates injectivity (576) and the bridge from most-generality to a run (677). Theorem₁ ends in Defined at 789. The list factorization issue also appears on the later branch in [Definitions.v 447–451](https://github.com/harp-project/AML-Formalization/blob/044af865aa65b0528484ad9cbc598c583b45c54b/matching-logic/src/Experimental/Unification/Definitions.v#L447-L451). Our counterexample concerns that definition, leaving standard MGU semantics untouched. The independent algorithm returns constraints. Success need not mean a unifier exists, as cyclic bindings illustrate. Failure means a residual pair could not be oriented. No general clash, occurs-check, MGU, or proof-system completeness result is claimed. The pairing assumption has concrete instances for arbitrary valuations into syntax via syntacticPairing.

**Anti-unification.** A admits its step-equivalence goal at 293, shows an unfinished proof starting at 295 and aborts its final preservation goal at 553. We use pairs as variable names, one global branch for all assignments and a singleton predicate for each used element variable. This avoids de Bruijn shifts. The expected initial template is a single hole, including for identical inputs. A fixed node corresponds to deletion. The deletion counterexample uses these two shapes directly. For decomposition, both sides are the application of symbol 0 to symbol 1. Each symbol matches a and b but their application always yields a. After the sole decomposition neither residual can be assigned an element. The two distinct keys represent the two new variables. There are no further application pairs to decompose. A’s plotkin_full repeatedly decomposes and does not normalize all three rules. Our recursion additionally normalizes residuals. Its projection and normality theorems do not prove simulation of the raw indexed machine, arbitrary-run confluence or least generality.

**Limits.** The model has free element variables, symbols, binary application, bottom and implication. The outer existential block, disjunction and equality are interpreted semantically. The full binder and fixed-point syntax, well-formedness infrastructure, object-level derivability, unrelated helper proofs, the complete abstract interface, the §5 efficiency claim, §6 non-term rules and their examples remain open. No combined paper and artifact coverage percentage is available.

## Checks

From the repository root run `lake build --wfail ApplicativeMatching` and `lake env lean checks/ApplicativeMatching.lean`. Here run `lake build --wfail`, `lake exe runLinter --no-build Papers.applicative_matching` and `lake exe axioms --root Papers`.
