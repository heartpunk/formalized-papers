# Jones-Optimal Partial Evaluation by Specialization-Safe Normalization

**Partial formalization.** A Lean specializer computes the Section 5 graph on closed inputs.
The CBV bounds cover its returned programs. The object-language mix of Figures 18–20,
its self-application and full Jones-optimality remain open.

## Source & Attribution

Matt Brown and Jens Palsberg, [PACMPL 2, POPL, Article 14 (2018)](https://doi.org/10.1145/3158102).
Copyright © 2018 the authors. [Crossref](https://api.crossref.org/works/10.1145/3158102)
records [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the version of record.
Provided without warranties. No endorsement implied. The Lean proofs and indexed syntax are
new adaptations. The [53-page author copy](https://web.cs.ucla.edu/~palsberg/paper/popl18-full.pdf)
includes appendices A–E and a personal/classroom copying notice on page 1. Its SHA-256
bda8e41344405db77a015166dcb122cf621ac77f9b357af624487ab96c315115
also matches the full PDF linked by the [artifact site](http://compilers.cs.ucla.edu/popl18/).
No independent CC grant for the appendices was established. No manuscript is included.

The [review and Lean tests](https://github.com/heartpunk/formalized-papers/pull/16#issuecomment-7823832648)
posted by @jtheory (Claude Opus 5.5) informed the revised readings, corollary and
two-representation specification. The calculus reference on page 14 is Brown and
Palsberg’s [2017 paper](https://doi.org/10.1145/3009837.3009853).

## Main Results

Names are relative to Papers.jones_optimal_partial_evaluation.

| Pages | Paper | Lean coverage |
| --- | --- | --- |
| 3 | Definition 2.1 | PartialEvaluator in Projections |
| 4 | Figure 1 | compile, compiler, generator, fourth, mixpoint |
| 4 | Figure 2, Definition 2.2 | MogensenSpec (specification only), SelfInterpreter |
| 5 | Figure 3, Definition 2.4 | Calculus defines CBV, Run, TimeCBV and proves cbv_unique, run_unique |
| 5 | Figure 4 | Church.pre, rep, u, pre_normal, rep_normal, u_normal, decode, interprets, selfInterpreter |
| 6 | Figure 5 | Numerals.original, not_printed, specialized, example_slowdown |
| 7 | Definitions 3.1–2, Theorem 3.3 | Safe, Strong, normalization_bound, cbv_bound |
| 8 | Figures 6–7 and Definition 4.1 | Affine.A, Eval, Cost |
| 9 | Figures 8–9 | Affine.Split, WF, SSR, Red |
| 10–11 | Corollary 4.6 | Affine.Printed46 refuted by speed_loss and refute46 |
| 11 | Figure 11 | Affine.uses, mark, annotate, erase, Specializes, erase_annotate |
| 11, 41 | Lemma 5.1 | Affine.cost_iff by erase_eval and reflect_eval |
| 30–31 | NP-1–6, A.1–A.3 | Affine.Par, SSR.parallel, Par.serial, Par.invert |
| 31–32 | A.4–A.6 | Par.subst, Par.replace, plug_plug |
| 32–33 | A.7 | diamond |
| 10, 33 | Theorem 4.3, Corollary 4.4 | confluent, unique |
| 10, 35 | Theorem 4.2 | preservation |
| 34–35 | B.1–B.6 | decompose, WF.mono, spare, sub, unlimited_subst, affine_subst, value |
| 36–37 | B.7–B.10 | delay, SSR.subst_value, SSR.subst_arg |
| 33, 39 | Figure 22, B.14–B.16 | Weak, Prefix, Weak.cbv, Prefix.cbv, Prefix.bound |
| 37–38 | B.11–B.13 | toValue, Counted.value, closed_postpone |
| 39 | Corollary B.1 | refuteB1 and the corrected Prefix.result |
| 40 | B.17–B.18 | rearrange, termination_run |
| 10–11, 40–41 | Theorem 4.5, Figures 10 and 23 | safety, safe_app |
| 37 | Definition B.1 | successors, Weak.mem, of_mem, Counted |
| 11 | Annotation validity | Ground, annotate_wf |
| 41–42 | Figure 24, C.1–C.4 | quoteBody, quoteA, body_wf, quote_wf, unquote_wf, decode |
| 12, 42 | Lemma 5.3 | annotate_pre, interpreted, church_strong |
| 11–12, 41 | Lemma 5.2 and Theorem 5.4 (partial) | Residual, bridge, church_cost |
| 12, 43–44 | Figure 12, C.5–C.8, Lemma 5.5 | Scott.fix_wf, unfold_msint, unfold_fix, plain_decode, decode_rep, strong |
| 13, 44–46 | Figure 13, C.3’s C.1–C.2, Lemma 5.7 | DB.lookup_correct, compile_pre, execute, strong |
| 14–15 | Figure 14 | Typed.K, Ty, Tm, Equal, Step, Kinded, Der, Value, Neutral |
| 15–16 | Definitions 6.1–2 | Typed.te, Time, erase_map, erase_lift, erase_sub |
| 16 | Figure 15 | absType, appType, tabsType, tappType, recursiveType, pExp, expType |
| 17, 48 | Figure 16, D.11, 6.2 | preQuote, represent, preQuote_normal, represent_normal, printed_pre_redex, printed_quote_redex |
| 46 | Definition D.1, D.1–2 | mapped, kinds_unchanged, recontext, moveClosed, closed_typing |
| 48–49 | Figure 25, D.6 | eqTy, reflTerm, reflAt, refl_redex, refl_not_value, refl_normal |
| 48–50 | Figure 27, D.7 | isAllType, isAll, printed_isAll_counterexample, isAll_normal |
| 48, 50 | Figure 29, D.8–10 | inst_normal, strip_normal, under_normal, inhabit_kind |
| 17, 47–48 | Figure 16, D.5 uniqueness | Literal, literal_identity, fixedDer, distinct_outputs, both_typed |
| 18, 49–51 | Figures 17, 26 (sym only), 28 (pair and projection), 30–31 | interpreter, symA, pairA, sndA, underA, annotate_run |
| 48, 51–53 | E.1 | theta, project, tabs_decode, tapp_decode, pre_decode, literal_decode |
| 16, 53 | Lemma 6.3 | run_handlers, interpret, literal_interpret |
| 11, 41 | Section 5 normalization graph | contracts, next, results, specializeAt, search_exact, search_dynamic |
| 12–13 | 5.6 and 5.8 (cost only) | scott_ground, db_ground, scott_cost, db_cost |
| 16 | 6.4 (erased cost only) | erased_scope, quote_scope, interpreter_scope, typed_cost |
| 11, 41 | Totality test | suspended_cost, no_three_results, delayedDer, delayed_cost, no_erased_result |
| 4 | Definition 2.3 | JonesComparison, JonesOptimal, JonesTotal (specifications) |
| 11 | Unique maximum | annotate_open, WF.usage, WF.maximum, unique_maximum |
| 12–13 | Interpretation and search | scott_interpreter, db_interpreter, search_unique, search_cost |
| 22 | Definitions 7.1–2 | Experiment.normalAt, timeNO, evaluate, reify, memoRun, timeMNO |
| 46–47 | D.3, pair encoding | Kinded.rename, Equal.rename, tc_typed, un_typed, isAll_typed |
| 47 | D.4 | Kinded.beta, under_typed, strip_typed, inst_typed |
| 47–48 | D.5 existence | Formed, Der.kind, target, pre_typed |
| 14, 48 | 6.1 | represent_typed, printed_fragment, printed_quotation_failure |
| 18 | Figure 17 | interpreter_typed, interpretation_typed, unAbs_typed, unApp_typed, unTabs_typed, unTapp_typed, unFold_typed, unUnfold_typed |
| 49–50 | Figures 25 and 27 (partial) | refl_typed, sym_typed, unAll_typed |
| 10–11, 41 | 4.6 with e in the premise and closed x | counterexample_not_wf, cor46_intended, bridge |
| 11–13 | Section 5 on coded inputs | unquoteCode_iff, probe_complete, mixAt, returns_iff, mix_correct |
| 4, 12–13 | Object-language specifications | JonesOptimal₂, jones_special, ClosedOptimal, Theorem54, Theorem56, Theorem58 |
| 12–13 | Machine bounds | machine54, machine56, machine58, three_successes, three_failures |
| 14–18, 47–48 | Figures 14, 16–17 and D.5 | no_closed_quotation, printed_rejects_unquote, d5_outputs_equivalent, d5_same_erasure |
| 16 | 6.4 machine on erasures | machine64, machine_identity, machine_delayed |
| 14–17, 48 | Erased quotation and execution | preQuote_erased, Literal.erased, represent_erased, literal_erased, specializeTyped_exact, specializeTyped_cost |
| 20 | Figure 20 decision on exposed syntax | semAppRoot_contracts |

## Formalization Notes

Definition 2.1 supplies selected witnesses. The first three rows retain the conditional
normalization clause and the double quotations. The fourth follows directly from the two
third-row equations. An arbitrary output satisfying only a conversion equation need not
identify the selected witness without information about the representation.
Definition 2.3 uses A and B in an untyped section. JonesOptimal tests every
untyped program and argument and every encoded output satisfying the displayed
conversion. JonesTotal also requires such an output to exist. These are
specifications only. JonesOptimal₂ separates the outer representation used by mix
from the inner one consumed by the interpreter (p. 12). JonesOptimal is its diagonal.
ClosedOptimal restricts static terms, interpreted programs and timed arguments to
closed terms, following the strong interpretation lemmas and the closed safety proof.
It retains every dynamic y in Definition 2.1. Theorem54, Theorem56 and Theorem58
are propositions about an object-language term, with Church outside Church,
Scott or de Bruijn respectively. The typed cost lemma uses explicit derivations
at A → B and A and the operational residual obtained after erasure.

Theorem 3.3 compares a given reachable normal form using confluence. No totality is inferred.
TimeCBV is a graph of finite runs. NoSlowerCBV requires a matching run only when the
original terminates. Variable indices count intervening lambdas. Modes annotate occurrences
and binders. Substitution acts on the index. On well-formed syntax the binder determines
the mode. The annotation pass counts nested references twice to reject them for affine use.
For Section 5, unique_maximum applies to any free variables in the unlimited
context. It bounds the affine binder count of every valid annotation and proves
equality of the entire annotation at the maximum. Free variables default to
unlimited. This is a mathematical algorithm, separate from the typed folds.

The indexed syntax Affine.Expr carries Agrees, which enforces binder modes and permits
arbitrary usage counts. Raw trees A support structural recursion. Agrees.substitute,
SSR.agrees and Red.agrees prove that reduction stays within the syntax. The counterexample
still inhabits this syntax (scoped_loss). Figure 8 adds the separate affine-use restriction.

Appendix A.6 prints a on both sides, while its proof uses a′ on the right.
Par.replace proves the former without using a parallel step of a. Par.subst proves
the stronger conclusion using a parallel step for a and the allowed argument cases
of A.4–A.6. At an unlimited variable redex, substitution of a value turns NP-5
into NP-4. For A.7 the proof joins both reducts at a common parallel development,
factoring the application cases by whether the original root can contract.

- Page 6. The printed costs are 82 and 89. With the literal Figure 5 terms and Figure 3
  rules the original program takes 91 steps. A computed common beta normal form of g
  and u applied to the representation of g takes 99 steps on the same input. The kernel
  checks both runs and rules out the printed costs for these terms by determinism.
  The specialization is slower in both accounts.
  The search limit of 100 is only for constructing the concrete normal form witness.
  No general uniqueness of beta normal forms is claimed here.
- Page 8, eta discussion. For I the identity, applying λy.λx.(I I) x to I takes one step.
  Applying λy.I I to I takes two (eta_cost). This concerns unrestricted contextual eta,
  leaving the paper’s value example intact.
- Pages 10–11. Corollary 4.6 checks p while reducing e. Take p to be identity and e to
  apply an affine duplicator to I (I I). SSR-4 duplicates two steps of work, saving one.
  With argument I the cost increases from five to six. The proof invokes Theorem 4.5
  on e x. Figure 8 rejects the duplicator in every context (counterexample_not_wf).
  This supports reading p as a slip for e. cor46_intended assumes well-formed e
  and closed x with arbitrary annotations. Lemma 5.1 permits reannotation before
  safe_app. This covers the use in Lemma 5.2 on p. 41 (bridge). The statement
  with unrestricted open x is outside this result.
- Page 39. Corollary B.1 omits the well-formedness premise of B.16. The same
  duplicator before the dynamic application takes six weak steps versus four CBV steps.
  Prefix.result uses B.16 with well-formedness. The safety proof uses that version.
- Page 11. With δ = λx.x x, δ δ is closed after annotation (omega_closed). Its only SSR
  successor is itself (omega_only), so no_specialization rules out a total NF operator.

B.17 counts weak steps by enumerating successors of the actual source and proving
membership equivalent to existence of a weak derivation. The induction budget is the
original CBV cost. B.13 moves the first weak step to the front. B.16 then decreases
the budget. B.18 runs the progress argument for at most one more step than that cost
and eliminates the long-prefix case by B.17 and B.16. Theorem 4.5 retains both the
cost inequality and the reduction between result values.

The body of B.16 treats the first WSSR-4 occurrence as a root contraction. Weak.bound
also handles occurrences inside evaluation contexts. The delay argument generalizes
B.7 to an unlimited context fresh for the affine variable, as needed in B.16.

On page 41 the annotated output is obtained by normalizing the initial annotated
application. The bridge uses confluence to reach this output from the interpreted
program and applies the repaired cost bound. The input and initial application are
closed here. The proof uses the actual finite normalization graph, without asserting
that an object-language specializer computes it or that it is total.

Appendix C reuses C.1 and C.2 for the de Bruijn representation. Scott.plain_decode
leaves the source variables unlimited, as in the proof of C.8. Scott.decode_rep allows
different annotations and relates the result by erasure. DB.compile_pre constructs
the intermediate value. On page 45 dbVar applied to a selector actually returns an
abstraction applying the selector to its environment. DB.execute includes this extra
step and returns the unlimited embedding of the source term. Scoped counts enclosing source binders.

The strong successor enumeration includes both subterms and lambda bodies.
specializeAt returns a list at one exact reduction depth. search_exact proves that
membership at some depth is equivalent to Residual. Depth counts specialization
steps, not execution time. Different paths can return the same term. search_dynamic
proves the dynamic beta equation for every returned program. The closed cost
bounds for all three untyped interpreters and for typed erasure require a result.

Machine.lean inverts the two-handler Church code, then probe retains the first
answer through depth k. mixAt returns its Church representation. Returns ranges
over all depths. There is no fixed cutoff. For closed source applications
returns_iff proves both directions, including that every reachable normal form
gives a successful observation. mix_correct proves dynamic correctness for any
successful observation, beta normality of the code and stability thereafter.
observation selects a witness per depth. An unanswered observation emits nothing.
In that branch f x serves only as a proof witness.
This puts the existential inside the depth quantifier. It does not prove a
single witness across all depths as in the object-language Definition 2.1.

The three MachineBound proofs use the interpreter’s own inner encoding and
derive the CBV comparison for every result. machine64 runs the same search
on the erased interpreter and erased typed representation. three_successes
checks identity for each interpreter. machine_identity covers both D.5 inputs
and both evidence modes. These are proofs of eventual return, with no
efficiency claim for exhaustive search. The machine cannot quote itself.
The following negative tests concern this same machine at every depth
(three_failures and machine_delayed).

The function λx.λy.Ω returns a value in one CBV step on identity. All three
untyped interpreter applications reduce to an annotation of this function.
Every beta reduct of the function is itself, and every annotation still has
a redex. Confluence therefore excludes normal forms for all three applications.
The typed example uses a negative recursive type and explicit fold and unfold.
Its erased interpretation has the same obstruction for both evidence generators.
This qualifies the uniqueness language on page 11 if read as asserting existence.
It does not contradict the partiality permitted by Definition 2.1, nor does it
establish the behavior of the artifact’s evaluator on that example.

### Typed versions

Figure 14 has separate printed and repaired rules. In the printed version,
printed_fold_ill_kinded witnesses the problem with F T, printed_no_tapp rules out
an explicit type application, and caseK stops before the scrutinee. The repaired
rules use μ F T, explicit application and the final input kind (see the artifact’s
Derivation.hs, lines 177–217). Figure 16 (p. 17) itself prints the corrected type
application and fold. The Typecase equivalences in Figure 14 and TcAll in
Figure 27 supply the scrutinee. The missing subject application in Figure 14
blocks every closed Literal quotation (no_closed_quotation) and even the
Figure 17 interpreter (printed_rejects_unquote). These diagnose a misprint.
represent_typed is the positive reading of Theorem 6.1. Derivations are data, so quotation can inspect
intermediate types. Both evidence generators run on these explicit derivations.
The polymorphic identity input polyId has a derivation in either system.

On pages 48–50, literal application of refl to a type has a type-beta redex.
That redex occurs under a binder in isAll and survives wrapping the quotation
of polymorphic identity. This affects D.6, D.7, D.11 and 6.2 if refl is an
object-language constant expanded before reduction. Quotation.hs constructs
the specialized body directly. The artifact also checks normal form of refl,
mkUnAll, mkTcAll, mkIsAll, mkStripAll, mkUnderAll and mkInst
(tests/Language/FOmegaMuI/Test/Quotation.hs:62–99). The normality proofs for both quotation stages
use that generator. The printed IsAll lacks the outer eliminator arrow of
the pair used by the artifact. underTypeAt exposes the free A in UnderAll
on page 50. The handlers instantiate it with the intended bound argument.
The redex tests use literal evidence inside these handlers, independently of
the type annotation discrepancies. Normality alone does not establish typing.

Literal follows Figure 16 as its own relation without conversion. literal_identity
checks the witness against it. literal_quote_failure works with any third handler
annotation, including any reading of the free A. It requires a printed derivation
of the input. In preQuote the version selects evidence only. Its type application
uses the substituted result of Figure 16. Quotation.hs instead normalizes the
function type and initially supplies an unreduced type application (line 217).
This intermediate redex is removed by the final normalize (lines 17, 357–364,
MemoNormalOrder.hs:123–132, 220–223), which traverses types as well as terms.
These are not a claim of syntactic agreement with the artifact. Figure 25 gives
Eq a unary kind despite defining two arguments. eqTy uses both as in Eq.fw.

D.5 on pages 47–48 adds a conversion clause. Under that clause distinct_outputs
and both_typed give two different well-typed quotations of the same judgment.
One derivation converts the type of the bound variable and then converts the
abstraction back. Page 14 says “the input is the type derivation”. For one
derivation and a fixed evidence generator preQuote is a function. These two
different inputs refute only syntactic uniqueness across derivations. Their
outputs agree up to type equivalence and have identical erasures. More generally,
preQuote_erased and Literal.erased factor through erasedBody on the source
syntax. At fixed source and handler depth, all derivations, both evidence
generators and every existing Figure 16 output agree after type erasure.
This does not establish general equality up to type conversion. For closed terms
represent_erased and literal_erased give the common six-handler erasedCode.
specializeTyped computes from syntax alone. Its exact graph and cost theorems
require repaired typing derivations only in the proofs.
For existence, pre_typed checks the computed quotation for a derivation
in a context where the term entries have kind star. This condition is explicit.
It is needed to instantiate the handlers at the types of the subterms. The
bare variable rule in Figure 14 tests membership only. The closed theorem
represent_typed establishes the empty-context case itself and needs no extra
hypotheses. It uses the repaired rules, the D.3 evidence pair and the three
D.4 witnesses. printed_quotation_failure shows the output for polymorphic
identity cannot have a printed type because it contains a type application.

Appendix E substitutes unUnfold for both fld and unfld on page 48. Page 53
uses unFold for fld. erase_fold_handlers proves agreement after erasure.
theta plugs the six erased, annotated handlers under the source binders.
The proof uses the actual Figure 11 annotation, which marks unused s and u
affine in unTAbs despite the unlimited marks in Figure 31. The result returns
the erased source. Separately, interpreter_typed proves the repaired type of
the actual interpreter. interpretation_typed applies it to every computed closed quotation. The two
reductions cover all repaired input derivations and separately all literal
pre-quotations. The latter does not supply a quotation for every printed
Figure 14 derivation.

Figure 18 (p. 19) declares ssnorm on ExpAnn Bool A but binds e at Exp A.
It also gives annotate an unused initial V of kind * → * but passes B of
kind * first. In the artifact fomega/lib/Annotate.fw:94–104 omits V.
SSRMix.fw:184–203 binds the annotated input and uses forceExp before
annotation. Unit there abbreviates the printed polymorphic identity type
(Fix.fw:38). Lines 114–138 use the affine flag
or a value/unlimited argument for a non-neutral function. semAppRoot_contracts
checks the untyped analogue of that decision against Figure 9 on annotated
syntax. In the artifact reify produces unannotated PExp (lines 39–51).
The decision itself reads flags and an optional semantic function.
It does not identify semantic closures with syntax, implement the typed folds,
prove reification correct or typecheck the four projections of Figure 21.

## Empirical coverage

The [author ZIP](http://compilers.cs.ucla.edu/popl18/popl18-artifact.zip) has SHA-256
4a7d05225aa9bc247067425fa20b194cf183687157f344941585abb9d0392e6a.
LICENSE and FOmegaMuI.cabal identify MIT, copyright 2014, 2015 Matt Brown.
No code was imported or executed. Tables 2–7 (pages 22–24) remain empirical.
The authors describe the Stack setup and resource requirements (up to 80 GB) on their site.
JonesOptimality.sh selects bb, ms and db under CBV, NormalOrder and MemoNormalOrder.
Futamura.sh 2 uses Ackermann, cube and factorial for each interpreter and strategy.
Argument 3 selects the three interpreters and 4 selects the self-generation fixture.
The reporters in JonesOptimality.sh and Futamura.sh count the first observation twice when computing the mean
(initialization and the unconditional action both include it). Only means are affected. Minima and maxima
are unchanged, including the minimum speedup of 1 used in the argument on page 22. No benchmark numbers have been reproduced.

### Reproduction inventory

Counts below are files in the ZIP, before multiplying by the three strategies.
The overhead script has a plural filename in the ZIP and a singular name on the site.

| Page and table | ZIP command | Fixtures | Strategy and fixture pairs |
| --- | --- | ---: | ---: |
| 22, Table 2 | `./interpretationalOverheads.sh` | 51 | 153 |
| 23, Table 3 | `./JonesOptimality.sh ssr` | 49 | 147 |
| 23, Table 4 | `./JonesOptimality.sh beta` | 49 | 147 |
| 23, Table 5 | `./Futamura.sh 2` | 9 | 27 |
| 24, Table 6 | `./Futamura.sh 3` | 3 | 9 |
| 24, Table 7 | `./Futamura.sh 4` | 1 | 3 |

The usual range is seven cube, seven factorial and three Ackermann files per
interpreter. Both de Bruijn compilation suites omit factorial 6 and 7.
The shell patterns therefore match 15 files for db and 17 each for bb and ms.
In tests/runSpeedupTest.hs the runner normalizes the representation with
MemoNormalOrder, extracts a program via metaUnquote, checks result equality
and prints both counts and a speedup rounded to two decimals. To reproduce,
retain the individual rows, inspect FAILED outcomes, and compare means before
and after the reporter's duplicate first row. The header values above count
expected runs only. The fourth projection uses divide.py separately.

Definitions 7.1 and 7.2 count beta contractions after type erasure. normalAt
uses the existing leftmost outermost stepper and requires a normal endpoint.
memoRun follows the value cache in MemoNormalOrder.hs. Reading back a closure
normalizes its body again. The recursion index bounds derivation height, while
timeMNO quantifies over all indices. shared_normal and shared_memo check a
small sharing example only. Equivalence to the Haskell timing code is open.

## Open work

Table 1 on page 3 marks all nine typed interpreter and strategy combinations as
experimental. Only tagless-final HOAS with CBV also carries the formal mark.
Pages 1–7 still lack some motivating examples.
Pages 8–13 lack the object-language specializer
and the complete Jones-optimality proofs. Pages 14–21 still lack the typed specializer and projections. Pages 22–29 have no mechanized
experiments or related-work results. Appendices A–E (pages 30–53) remain open apart
from A.1–A.7, B.1–B.18, the untyped encodings of Appendix C and the Appendix D and E entries above. This inventory covers implemented declarations only.
