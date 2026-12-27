# Formalization of `arxiv:2611.28916`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner, *An End-to-End Theory for Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version)*. This package uses the [v1 preprint](https://arxiv.org/abs/2611.28916v1) dated 21 November 2026, including Appendices A–D. The article header inside the preprint says January 2027. Numbering follows the [v1 PDF](https://arxiv.org/pdf/2611.28916v1), SHA-256 `4a7d10fc5e70d70f1d0c1ec92b2abd662ebe77d050bde07d1bbe35a3980f861a`.

© the paper's authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This independent AI-assisted Lean adaptation changes the notation, representation of paths, proof organization and treatment of SMT terms as described below. No warranty or author endorsement is implied. The new Lean code is licensed under [Apache 2.0](LICENSE). Review is by agents.

## Main Results

Import [Main.lean](Papers/arxiv_2611_28916/Main.lean). All names below are relative to `Papers.arxiv_2611_28916`. The package is independent of earlier translations. The direct baseline (§§1.3, 2–3) is [OOPSLA 2025, Next 700 Memory Models, ref. 34](https://doi.org/10.1145/3763151) ([PR 12](https://github.com/heartpunk/formalized-papers/pull/12)). The earlier [ECOOP 2024 work, ref. 32](https://doi.org/10.4230/LIPIcs.ECOOP.2024.25) ([PR 11](https://github.com/heartpunk/formalized-papers/pull/11)) was reviewed for the meaning of framing, folding, calls, returns and the abort/miss side condition.

| Paper | Lean declarations | Guarantee |
| --- | --- | --- |
| §§1.3, 2.3 UX | `Front.UX.sound`, `Check.ux_checked`, `Check.Fresh.ux_generated` | Replay for every modeled output of a surviving UX path in the denotational command language. Call contracts cover success and error. A callee miss cannot pass through the contract. A checked state query gives a concrete run. |
| Fig. 2 and Theorem 4.1 | `Examples.Framed.local_reverse`, `Limits.fig2_not_verified` | The generic rule requires whole-state contracts. The unframed call fails. The worked proof threads the residual heap explicitly. |
| A.1, A.3 and §6 | `Check.Fresh.example_checked`, `Check.Fresh.typed_client` | Worked allocation with extended valuations. Original coverage excludes fresh results. |
| Theorem 3.1 | `Front.ox_indexed`, `Front.ox` | Concrete runs are covered under valid contracts and the abort/miss condition. |
| Theorem 4.1 | `Front.recursive_verification`, `Front.recursive_return` | The specification under verification may be used in its own proof. Only concrete runs carry the depth bound. |
| Theorems 4.2–4.3 | `Front.ghost_ox`, `Front.verify_lemma` | Measured ghost execution and removal of the induction annotation. |
| Theorem B.1 | `Front.total_verification` | Totality with a decreasing measure, followed by erasure. |
| Theorems 6.1–6.2 | `Enc.total`, `Enc.sorted`, `Enc.sorted_as`, `SMT.query_signature` | Gradual typing suffices for encoding. The circuit and its guards are well sorted. |
| Theorems 6.3–6.4 | `Enc.sound`, `Enc.requested_iff`, `Enc.ill_sound` | Both directions of guarded evaluation and the separate negative typing rule. |
| Lemma 6.5 | `SMT.model_exists`, `SMT.model_equations`, `SMT.frontend_model` | Total model of the guarded definitions, with the source precondition on represented arguments. |
| Theorem 6.6 | `Check.encoded_iff`, `SMT.ground_sat_iff`, `Check.reliable`, `Check.from_functions` | A source witness excludes UNSAT. SAT supplies a source witness. |
| Theorem 6.7 | `Check.state_ox`, `Check.state_ux`, `Check.entails_sound` | State queries under the respective memory assumptions and the two-query entailment test. |
| Theorem 6.8 | `Check.ghost_ox`, `Check.ghost_ux` | Both pruning commands preserve their concrete state. |

[EndToEnd.lean](Papers/arxiv_2611_28916/EndToEnd.lean) combines the generic results conditionally. `Check.verify_with_solver` discharges the OX guard obligation in recursive verification using the actual encoding relation, source function validity and compliance on guarded ground queries. It still needs the old contracts, lemma validity, memory support and a verified body. `Check.exact_covers` and `Check.view_queries` give a mathematical choice of presentation for every representable path. A path with no presentation is retained. This leaves the construction of an efficient materializer open.

[EquationQuery.lean](Papers/arxiv_2611_28916/EquationQuery.lean) strengthens that interface. `Check.equations_iff`, `Check.with_equations` and `Check.verify_with_equations` use the generated equations in the query. The solver need not be assumed to reproduce the source denotation. `SMT.Generated.satisfies` derives agreement for **any** normalized model of those equations by functional induction. This requires well-founded dependencies in the expression presentation. `Enc.Uses` follows left-to-right evaluation through the first failed operand, the selected match arm, and calls with evaluated arguments. The dependency relation considers preconditions and enabled bodies only. Well-foundedness is explicit because extensional agreement of a separate presentation with a terminating source function would not itself guarantee termination of that presentation.

## Formalization Notes

### Frontend and proof boundaries

Names are relative to `Front`. Import `FrontLookup`, `FrontDataBridge`, and `FrontDataMatch` to include all frontend modules.

- §§3, A.1–A.3. `SL` and `ISL` interpret quadruples over concrete `Run`. `Linear.Holds` interprets the assertion language on finite heaps relative to predicate interpretations satisfying the unfolding equations (`predicate_iff`, `star_iff`). `Linear.lookup_ok_iff`, `lookup_miss_iff` and `lookup_err_iff` connect backend interpreted rows and exact exposed lookup, distinguishing absent addresses, ill-typed addresses and expression failures.
- Theorem 3.1 and §4.1. `ox_indexed` and `ox` prove coverage assuming validity and the abort/miss side condition. `depth_iff`, `valid_iff` and `recursive_verification` prove Theorem 4.1 with the recursive specification already in scope. `Linear.call_evaluated` specializes the successful call rule. `recursive_return` and `returns_defined` make the A.3 return check explicit.
- §4.3 and B.2. `apply_ox` checks decrease on the residual state. `ghost_ox` and `verify_lemma` give Theorems 4.2 and 4.3. `apply_ux` uses reconstructible frames, while `apply_ux_exact` states extra conditions for replay from the OX projection. `oxt_terminates` and `total_verification` prove Theorem B.1 for every nondeterministic choice by depth and measure induction. `Terminates.result` supplies a concrete outcome.

The frontend works on sets of state models, retaining the original valuation and existentially hiding fresh names. `produce` and `consume` use all compatible splits at a given instantiation. A verified branch must account for the entire residual heap. A call site fixes an internalized contract for the whole entry state (including any frame), an argument interpretation and an exit protocol. The successful specialization assumes well-scoped formals, defined arguments and return. Pre-entry faults can be explicit error branches. Primitive images group visible paths by outcome. A miss with hidden predicates carries a separate flag and aborts retain reachability only. Matching-plan search, syntactic freshening, and extraction of a finite representation of every path are outside this extensional treatment. The original ECOOP engine's UX bi-abduction is background. [34] §5.4, footnote 7 (373:14) reports a counterexample even to the strictly exact predicate claim of [32] and establishes fold/unfold soundness only for OX. Accordingly, no UX conclusion here follows merely from folding an ambiguous predicate or projecting an OX match.

### Under-approximate execution and bug witnesses

Section 1.3 (p. 7:6) states the UX direction for success and error. The [authors’ Figshare v2 source](https://doi.org/10.6084/m9.figshare.34398291.v2), file 71891497, also treats non-aborting misses. The following source locations are in `CSE/theories/`. The comparison uses the ZIP with MD5 `5d85cccdcbaba81bd51840a1bdbaa725` (MIT, © 2025 CSE developers). These are independent Lean proofs.

| Rocq source | Lean result and boundary |
| --- | --- |
| CompositionalSymbolicExecutionUX.v:15–35, ConsumeProduceInterface.v:118–138 | [FrontUX](Papers/arxiv_2611_28916/FrontUX.lean), `UX.ghost`. A successful ghost has no concrete effect. Reverse and bidirectional lemmas use `apply_ux`. Folding and unfolding use the defining equivalence and universal `uxFrame` reconstruction, without a uniqueness premise. |
| Assertion.v:974–978, FunctionSpecificationContext.v:856–880 | `UX.Valid` uses the internal backwards quadruple `ISL`. Given a post-state it supplies some matching input. `UX.certify` derives such a quadruple from symbolic coverage of the claimed outputs. |
| CompositionalSymbolicExecution.v:592–630, CompositionalSymbolicExecutionUX.v:850–1220 | `UX.summary` fixes logical arguments and a post-state. Every possible pre-state at those arguments must lift to a caller on the incoming path with the required entry and projected result. The contract can then select any such pre-state. Contracts here describe whole states including any frame. |
| CompositionalSymbolicExecutionUX.v:397–414 | `UX.sound` replays each result model under its original valuation by induction on `UX.Step`. Sequence reconstructs the intermediate state from the second command first. Real errors and misses stop the sequence. Hidden misses and aborts have no UX witness rule. |
| CompositionalSymbolicExecutionUX.v:1326–1348 | [UXCheck](Papers/arxiv_2611_28916/UXCheck.lean), `Check.ux_checked`. Theorem 6.7 supplies the model when the checker is reliable, memory supports UX and the full state query returns SAT. Every model of the view must belong to the output path. UNKNOWN cannot establish a witness. |

Two checks explain why reversing the OX theorem would fail. `UX.Boundary.crossed` uses the identity function with a contract valid in both directions. The OX summary can pair input true with output false. The UX summary rejects that pair. In `Check.Fresh.after_extra` the OX view permits a null input parameter. `uxAfter` keeps the incoming natural-number test alongside the address test. The resulting `ux_view` implication goes from each solver model to a reachable path model.

In `Check.Fresh`, `ux_valid` verifies the allocator's internal UX postcondition including its actual local store. `ux_path` recovers the original allocation path after the call. `ux_generated` proves that a sorted query reaches the generated-equation oracle, returns SAT, and yields a concrete execution of the call followed by a ghost check. As in `example_checked`, the function table is empty and the real-number interface is a parameter. Separately, `fail_replay` exercises a branch on a typed store. Zero selects a null-pointer type error. Every successor selects a missing address in the empty heap. Both paths retain the diagnostic and stop before a subsequent allocation.

This is an extensional UX engine for every constructor of `Front.Cmd`. Its relations describe surviving paths, without matching-plan search. It shares the primitive image with OX, so primitive replay uses the represented visible transition directly. The Rocq theorem also treats exact modes, an explicit oracle, syntactic well-formedness, reserved variables, local closure, fresh names and resource framing. The Lean interface abstracts those details into denotations and call sites. The following modules instantiate some of these interfaces. Full translation of Rocq derivations and implementation equivalence remain open.

### Generated models, matching and frames

Theorems 6.6–6.7 concern satisfiability. The following refinements keep the individual witnesses in view. They are independent Lean results using the same Figshare v2 sources listed above. Paths to Rocq files are relative to `CSE/theories/`.

| Source | What the new construction establishes |
| --- | --- |
| §§6.4–6.7, `SMTInterface.v:122–220` | [Replay](Papers/arxiv_2611_28916/Replay.lean) decodes each guarded ground assignment, including typed names outside the expression. `realize` lifts any particular source model to the same generated packet, with agreement on all declared variables. `materialize` reconstructs the store and linear heap in enumeration order. `replay` takes the supplied solution directly. `checked` traces a compliant SAT response to a sorted packet with at least one solution and proves replay for **every** solution. This requires a valid source context, a surviving UX derivation and a query view contained in its output. |
| `CPInstantiation.v:17–22, 67–107, 258–302, 412–423`, `SMTSexp.v:24–28` | [Plan](Papers/arxiv_2611_28916/Plan.lean) compiles an ordered list of already instantiated live points-to assertions against a symbolic heap. It emits address and value equalities plus the remaining cells. SAT-mode consumption adds constraints. Implication-mode consumption uses both entailment checks. `take_ux` reconstructs the input with any compatible chunk. `put_iff` proves exact production under the existing ordered join. `fold` feeds ghost execution and `discharge` proves the leak check for every decomposition with an empty computed residual. |
| `Instantiation/LinearMemoryModel.v:392, 619–650, 698–711`, `SymbolicBasics.v:1587–1588` | [SelectCell](Papers/arxiv_2611_28916/SelectCell.lean) treats the arbitrary-key choice separately. `choices` enumerates all single-row removals. `remove` proves a disjoint split up to permutation. `find` recovers a successful branch for every concrete binding. `absent` characterizes the missing-cell guard in both directions. `query` checks that a matching branch, or the abort branch on absence, survives OX state pruning. This consumption abort differs from a program-level miss. |

[NextCell](Papers/arxiv_2611_28916/NextCell.lean) is a new example. The logical function `next(x) = x + 1` is compiled from source syntax, with proofs of validity, signature well-formedness, arity and consistent typing. The query uses the function in a matching condition and in the address of a re-produced cell. `generated` gives one sorted SAT packet with a solution for every natural input. Each solution decodes to an execution allocating exactly the successor address. This selects some of the allocator's possible outcomes. In particular `no_unconditional_match` proves that **no** reliable implication checker can match that address on the unrestricted path. Adding the independent arithmetic constraint `p = i + 1` suffices. `closed` issues both sorted UNSAT packets and discharges the entire heap. `reachable` exhibits the constrained execution for every input.

[Search](Papers/arxiv_2611_28916/Search.lean) iterates the arbitrary-key choice for a list of addresses and infers the symbolic outputs in request order. Before removing each item it preserves the previous implicit heap constraints. This protects against a spurious SAT answer after dropping an alias conflict. `sound` reconstructs a represented input and a disjoint split at the same store. `complete` finds a branch for every concrete selection, with the residual heap up to permutation. `covered` proves OX pruning retains that branch and `blocked` handles absence after any successful prefix, including a repeated address. `generated` decodes every satisfying ground model of an actual positive UX packet to its original heap, outputs and residual.

[SearchTyping](Papers/arxiv_2611_28916/SearchTyping.lean) proves typing preservation across the search, including generated pairwise inequalities. `witness` proves that the semantic equation oracle returns a positive branch for every concrete selection given derivations for the input syntax. `Example.positive` selects the third cell and then the first using `next(i)` and `i` at input zero. Their values are 7 and null. The second cell, containing false, remains as a disjoint frame.

[Outcomes](Papers/arxiv_2611_28916/Outcomes.lean) extends that search to the first missing cell. It composes the live positive and missing-cell rules in `Instantiation/LinearMemoryModel.v:619–650` with the OX state check of Theorem 6.7. `Search.run` enumerates every possible stopping position, including a failure on the first request and a successful empty sequence. For any represented input and list of natural-valued demands, `total` derives a surviving branch with ordered reads and a disjoint residual from the caller’s heap. The caller supplies neither the cut nor the split. `retain` also recovers any specified concrete execution. Conversely `explain` and `report` require a model of a returned branch. UNKNOWN alone gives no witness. On failure only the failing demand must evaluate to a natural address beyond the prefix. Later demands are untouched. `Example.diagnostic` consumes address one, requests it again and obtains `["MissingCell", 1]` while preserving two cells, even with a null request still pending. The checker uses the semantic oracle. Enumeration of prefixes is a Lean construction, with no claim about the implementation’s search order.

Use [Guarded](Papers/arxiv_2611_28916/Guarded.lean) for positive cell requests whose inputs have not yet been checked. The lower-level `Search.run` assumes that stage is complete. With an undefined address and a nonempty symbolic heap, neither equality nor inequality holds at that valuation, so both hit and miss can lose the model. On an empty heap the missing-cell guard is vacuously true even if the diagnostic cannot be evaluated.

`Search.guarded` checks each reached input before lookup, following the implication-mode input stage of `CPInstantiation.v:17–22,295–299,321–332`. The two queries for membership in the value type use the empty typing context (`SMTInterface.v:88`, `SMTSexp.v:24–28`). Both must return UNSAT. SAT or UNKNOWN on either produces an input abort with unchanged state. This need not mean that evaluation failed. In contrast, `undefined_input` proves that an undefined demand necessarily takes this abort on a represented input with a reliable checker. A non-natural value that passes the check leads to a missing cell (`absent_value`, `value_miss`). Only a hit issues another request. On a miss, the memory rule adds the absence guard, while the caller returns the pre-lookup state as in `C_Resource_err_consume_res` (line 332). The wrapper keeps the guarded branch inside `Exit.missing` for inspection. The caller state alone cannot witness absence.

`guarded_total` retains a branch for every represented input under a reliable checker, with no hypothesis on request values. Its `ReplayPath` records ordered reads, residual heaps and the reason for stopping. The wrapper composes the singleton searches in Lean. It takes already substituted expressions and covers the input stage and live positive cell lookup, leaving the Rocq rules for learning output substitutions outside this result.

[Abort](Papers/arxiv_2611_28916/Abort.lean) covers `LCR_neg_cell_err_pos`, `LCR_cell_miss` and `LCR_cell_err_ins_length` in `Instantiation/LinearMemoryModel.v:638–648`. In this live-only heap, a negative points-to request at an existing binding aborts with empty output. At a missing binding both polarities abort with the diagnostic. `abort_iff` characterizes the modeled aborts of the OX filter in both directions and proves the heap is unchanged. `wrong_arity` shows that a represented state survives exactly once, unchanged, without evaluating malformed argument lists. The first-party relation also has two cases involving an actual freed binding. Neither is represented by treating that binding as absent.

The ordered plan uses `Fresh.resources` (list concatenation). Recursive live-cell search uses `Fresh.split` (permutation). The ordered plan batches constraints and uses the state's typing context. Rocq's `consPure` instead calls `check_impl_without_ste` and its memory rule branches on key equality. Lean filters collisions through heap representation rather than testing syntactic map membership at insertion. The recursive search infers live-cell outputs for given addresses. It adds the old heap constraints explicitly and treats a missing resource as a consumption abort, distinct from a program lookup miss. It does not implement a general plan generator over assertions. Successful negative consumption, positive consumption at a freed cell, inference of substitutions, existential opening, fresh variables and folded-predicate search are outside this fragment. The concrete example uses the mathematical oracle with a real-number interface. It does not serialize SMT-LIB or execute an external solver.

### ADTs and logical functions

All names are relative to `Front.Data`. Files `FrontData`, `FrontDataADT`, `FrontDataLogic`, `FrontDataBridge`, `FrontDataMatch`.

- §4.2 and B.1/B.3. `Val D` is a subtype of the encoder's pre-values `Enc.V`, carrying proof of membership in the dynamic type. `construct_ok` checks the declared type and field vector. `first_match` and `dispatch_ok` use the earliest successful pattern, simultaneously extending logical bindings. `eval_tester_failed` gives false on an evaluation error. Typed pattern binders are assumed to have the declared length and distinct names.
- Figure 6 and B.1. `Match.compile` specializes a ghost command to the pattern environment and lowers it into ordered tests. The branch restrictions accumulate negative guards. `Match.key_correct` and `Match.key_fields` recover typed fields even for an externally supplied value. `Match.coverage`, `Match.abort` and `Match.match_ox` lift the selected branch and its result through the enclosing command. ExprEval, Type and NoMatch are separate failure branches. As for other ghost commands the path semantics retain the reason at the command and abort reachability, omitting the diagnostic store.
- §4.4 and B.3. A logical expression is a tree of requests to unfold named functions, parameterized by the logical and program stores. Expansion instantiates only a function's parameters with an empty program store. The inductive relation `Eval` distinguishes finite failure from divergence. `Eval.unique` requires no validity hypothesis. `terminates` assumes the paper's validity of Ψ (guard terminates and a true guard entails a typed body result). `eval_iff`, `eval_eq` and `eval_then` justify extraction by classical choice and the rewriting equations.
- `backend h` installs the resulting denotation in `Enc.Decl`. `call_iff` relates each returned value to the actual guard and body evaluations, `admissible` shows exactly when the call guard holds and `good` discharges `Enc.Good` from validity and well-formed signatures. This verifies the logical function boundary. The separate backend expression syntax is given its own evaluation rules. Semantic validity of Ψ is a premise, as in the paper.

### SMT semantics and background theories

The declarations below are in `SMT`.

- `SMTSemantics` gives Figure 7 after resolving ranks. Terms carry a sort and a stack
  of binder frames. One frame handles a simultaneous let, and an ordered sequence
  of arms with a default handles matches. `domain` fixes Bool and total function
  spaces, `interpretation` curries a rank, and `eval` interprets every term.
  `Sat` uses a common structure and valuation. `SMTInterpret` proves injectivity,
  successful binding and fallthrough from the tester and selector laws, leaving
  wrong-constructor selector results arbitrary.
- `SMTSignature` adds the sort constructors, constructor ranks, testers, selectors,
  logical functions and representability symbols to a supplied standard vocabulary.
  `signature_valid` checks formation. The lookup for a variable outside the typing
  environment gives MaybeVal. Only variables in the query's domain need guards.
- `SMTGround` and `SMTDecode` implement representability by the recursive graph
  `Reads` over finite constructor trees. `reprRat_iff` checks positive rational
  membership using a nonzero integer denominator. The Real carrier is parametric
  with an injective rational embedding reflecting positivity. The integer, real,
  dynamic, list, ADT and MaybeVal guard equivalences characterize the printed
  clauses. `represent`, `Reads.erase_eq`, `guard_iff` and `realize` connect the trees
  to normalized values. Source null, missing MaybeVal and a failed guard differ.
- `SMTModel` constructs a model from the partial source denotation by arbitrary
  totalization off its domain. `inconsistent` and `negative_test` check the two
  examples in §6.4. Dropping the argument guards can expose a contradictory
  equation at −1 even when no natural satisfies the precondition.
- `SMTEquations` verifies both emitted equations in that model. In particular,
  `Theory.equations` retains the precondition's guards and discards the body's
  guards at the defining ite. `frontend_model` uses validity and well-formedness
  of the source context, a consistently typed expression presentation and
  `Denotes` linking that presentation to the same recursive source semantics.
  The latter relates source expressions and source calls independently of SMT.
- In `SMTRanks`, `extended_equations` interprets the
  generated symbols at their curried ranks for every native argument tuple.
  `domain_iff` identifies the argument domain with the conjunction of individual
  guards. `observed_call` relates the lifted function to the normalized model.
  `preserve_rank` leaves all names outside the reserved tags untouched.
- In `SMTBackground`, `ground_sat_iff` proves that using
  ground valuations with the generated guards gives exactly the satisfiability
  relation in `Check.Query`. `ground_check` transfers solver compliance.

**Operator coverage.** Theorems 6.1–6.4 here range over `Enc.Unary` and
`Enc.Binary`, following the representative cases in Appendix C.3. The authors’
Rocq `op1` and `op2` in `CSE/theories/Basics.v:780–836` also include natural
multiplication, list append and indexing, rational < and ≤, a test for an
integral natural value, and conversions in both directions between naturals
and rationals. Those eight operators are outside this encoding.

**Datatype existence.** Page 7:19 assumes that every declared datatype has a
finite value (`Aenv_well_founded` in `CSE/theories/Basics.v:252`). At the ranked
interface `Presentation.fallback` already supplies a value at every native sort.
The normalized `model_exists` theorem works with normalized values and does not
establish this source assumption. This is distinct from well-foundedness of
recursive function dependencies.

Lemma 6.5 is split across these constructions. At the ranked level the underlying
background structure and `Presentation` are inputs. They supply the standard
carriers, defaults and a ground view realizing represented trees. Standard
theories must leave the generated names fresh. The proof interprets the recursive
representability predicates directly by their ground clauses and runs encoded
packets on normalized observations. It does not construct all of SMT-LIB's
external theory files, reify each packet into the generic term AST, or derive
the normalized model contract from arbitrary external solver models.

### Expressions and coercions (Appendix C)

The names below are in `Enc`.

- **Theorem 6.1** (`EncodeTyping`). `Typed.supports` proves that every gradual typing derivation
  produces a circuit supporting every consistent expected type. `total` specializes
  to the type of the expression. The syntax requires a nonempty match, declared
  datatypes and well-formed patterns with the indicated number of fields.
- **Theorem 6.2** (`EncodeSorting`). `sorted` and `sorted_as` check the ranks of the generated
  circuits. They assume a valid declaration context and well-formed known variable
  types. The expected type must also be well formed.
- **Theorem 6.3** (`EncodeSound`). `exact_result` proves equality of guarded target decoding
  with source evaluation by induction on the encoding derivation. `sound` gives
  both implications, `requested_iff` handles an expected type, and `bool_iff`
  specializes to the Boolean queries. Assumptions are `Good` (well-formed declarations
  and typed successful calls), `Satisfies` (the model equations on represented inputs),
  `Models` (known variables have the stated types), `Legal` (defined source values
  belong to Val), and pointwise source/target valuation correspondence.
- **Theorem 6.4** (`EncodeIll`). `ill_sound` proves that, given `Good` and `Models`, evaluation
  of an ill-typed expression cannot produce a result of the excluded type. The
  ill-typing judgement is a sufficient test. `lists_overlap` checks why two list
  types with disjoint element types can still share a value.

`EncodeBase` and `EncodeExpr` give the source evaluator and value typing. Source
null, an undefined result, and a value outside the represented target image
are distinct. `EncodeTree` and `EncodeTarget` implement Figure 8 and C.3 at the
level of a typed macro circuit. `Emits` is the graph of the translation.
`encodeAs` uses classical choice, and the soundness proof works for every
derivation. We do not claim uniqueness of emitted syntax, implement a solver
printer, or prove a parser round-trip.

A `Packet` jointly represents a term and its guard conjunction. Evaluation uses
normalized values at the enclosing sort. In particular, wrapper/selector pairs
on represented data disappear. A call uses model symbols `pre` and `apply`.
The source denotation `Decl.call` enters the proof via `Satisfies`. Native
operations on normalized data share the primitive value algebra, with the
target supplying an arbitrary result outside a partial operator's domain.
Predicates such as type membership internalize a failing operand guard as
false. Matches consider only the selected arm and reject noncoverage.

`EncodeCasts` proves the recursive wrapper/projection rules equivalent to the
partiality check (`conversion_iff`), derives the indexed sequence condition
(`project_list`), and checks both encodings of x/y = 2 in §6.3.
`EncodeArithmetic` relates guarded operations to ground target arithmetic,
including arbitrary values of integer div and mod at zero. For positive
rationals the target carrier is parametric, with explicit preservation of the
relevant operations and ordering under the embedding. `EncodeFree` proves
source evaluation agreement under changes outside the free variables.

### From queries to states

- `Check.refine_type` records how type information can be added without losing a model. The solver guard domain includes every typed variable as well as every free variable. `Check.restricted` and `Enc.eval_agree` justify forgetting everything else.
- `Check.division_iff` and `Check.division_answers` test both typing contexts. Even a compliant solver can return UNKNOWN on a satisfiable query. `Check.reject_nat` tests a query that is rejected before any solver call. `Check.oracle` is a noncomputable witness to consistency of the solver contract.
- `Check.storePC_iff`, `Check.heapPC_iff` and `Check.linear_support` prove both directions for the linear memory model. Distinct address expressions must still evaluate to distinct naturals. A true OX answer need not provide a whole state. `Check.hidden_contradiction` exhibits an unsatisfiable folded predicate with a SAT answer from the exact oracle in OX and UNKNOWN in UX.
- In the entailment rule, checking that the target cannot be false alone would let an undefined expression through. A separate check excludes non-Booleans and evaluation errors. No rule treats UNKNOWN as proof of satisfiability or unsatisfiability.

### Figure 2 and Appendix D examples

Declarations are relative to `Papers.arxiv_2611_28916.Examples`.

- Figure 2a–f, D.1. `Lists.concatr` uses the displayed length measure. `Lists.prepend`, `Lists.reverse_into`, `Lists.reverse_spec`, and `Lists.reverse` prove allocation, existence of a successful run, correctness of every successful run, and the wrapper. `Lists.Reverse` reads two concrete cells per node. The input list survives, disjoint from the result, with an arbitrary frame preserved.
- D.2–D.3. `Trees.Tree.max_conj_add`, `min_conj_add`, and `tree_add_inorder` prove the three lemmas for both mathematical integers and naturals (`Trees.integer_order` and `Trees.natural_order`). `Trees.Tree.smaller` checks the size measure. `Trees.Located.init_spec` and `Trees.Located.add_spec` establish the helper and insertion contracts. The insertion algorithm recurses on a tree carrying concrete addresses. `Trees.Located.rewires` checks on its flattened heap graph that insertion changes exactly one null child pointer and adds a three-cell leaf. The root, existing payloads and frame are retained.
- The graph examples above are independent semantic checks of the displayed programs and assertions. They do not replay a C compiler, VeriFast, or the CSE implementation. Finite heap graphs are compared up to permutation, with disjoint domains enforced by `Sep`. Null is distinct from address zero. Allocation chooses a block above the occupied addresses, which always exists (`fresh_exists`). The examples cover successful allocation in the mathematical model. The C-only allocation failure/abort branch and machine arithmetic are outside this model.

### Empirical boundary

Section 7 and Appendix D.4 describe experiments. This package neither measures solver performance nor certifies the Gillian bridge, code extraction, SMT-LIB serialization or a deployed solver. The preprint says the experiment extracts only the expression encoder and skips negative typing and representability guards. The theorem about the full operational check does not automatically transfer to that experiment.

### Translation scope

`Check.Checked` requires an entailment query for every symbolic return
evaluation. With no evaluation the universal condition is vacuous.
`verify_with_equations` separately requires `ReturnCoverage` to supply a
representative on each retained path and uses the full state test. `Check.External`
models A.1 in both directions. `external_ox` exports internal validity given
signature metadata, entry equality and postcondition projection. The caller
supplies the implementation signature because the generic command map erases it.

`SMT.ConverseObligation` records the stronger converse for arbitrary presentations
as a proposition. `self_call_obstruction` isolates why an enabled self-call
cannot meet the auxiliary induction premise. It does not refute the paper's
claim about a translation generated from the source itself.

`Check.verify_external` specializes A.3 (p. 7:32) to `successSpec`. It uses
the declared parameters and null-initialized locals, the actual two entailment
checks on value membership, and a postcondition bound to the signature's return
expression. It derives the A.1 OX projection with locals existentially hidden.
There is no successful verification of a retained error path in A.3. A.1's
general error projection reads err. The assertions and consumption are semantic,
without a syntax-level compiler for fresh substitution or learned bindings.
Accurate signature metadata and return-expression coverage are still required.

For §4.4 and Appendix B.3, [Source.lean](Papers/arxiv_2611_28916/Source.lean)
uses one table of expression definitions for both the recursive source semantics
and the generated SMT equations. `Check.Source.compile` constructs request trees
before any termination proof. A failed operand stops evaluation, including in
argument lists. A match evaluates only the first matching arm.
`result` relates these trees to expression evaluation. `denotes` handles
parameter binding and guard and body results. `correspondence` shows that
each collected dependency is an actual request, so `Front.Data.requests_wf`
supplies the induction order for `satisfies`. The same construction gives
`model`, `query_iff` and `verify`, the specialization of `Check.verify_external`.

The caller still establishes source validity (including termination on the
required inputs), well-formedness, matching formal and signature lengths, and
consistent expression typing. No separate dependency order or correspondence
proof is required for this translation. For independently supplied trees and
expressions, the more general interface still requires correspondence. The
A.3 return coverage assumption is independent of this construction.

## Worked checks and limits

The [review of 7fa2acb](https://github.com/heartpunk/formalized-papers/pull/14#issuecomment-7823835682) supplies the counterexamples adapted in `Limits`. The original `ReturnCoverage` fixes one expression under the old valuation. A valid one-cell allocator cannot meet it. Neither can a call with two different returns at one valuation. The same obstruction applies to Fig. 2 list functions wherever fresh heads vary on one path. `Covers` also fixes the visible store, so the original guard can retain an allocation without a query. The original `Source.verify` retains these restrictions.

* `Fresh`, `Allocation`, `Consumer` and `Issued` give a separate successful fragment. Choose one expression per path and check every permitted evaluation (A.3). `joint` realizes the initialized parameter and local, output store, heap and result in one extension per outcome, preserving contract names, input free names and the typing domain. Every presented outcome requires a model of an actual entry in that same extension. For this allocator the entry is unique per input and `initialized` covers every entry. In general this existential link alone does not recover execution provenance for multiple heaps at one valuation. Two different addresses work even when the old valuation binds the new name. The guard ranges over covering presentations semantically. It supplies no executable search. The postcondition still needs resource discharge.
* `example_checked` uses an empty source function table and assumes the real-number interface. Both sorted entailment packets reach a mathematical SMT oracle. Recursive verification yields the external allocation contract. `typed_client` separately consumes the checked raw validity for actual linear allocation via visible lookup and heap decoding. This bridge is specific to allocation. No production solver, general command translation or verified compiler is asserted.
* `Paths`, `Framed`, `Recursive` and `ListFrame` handle Fig. 2a's accumulator helper and prepend. The null accumulator can coexist with the caller's cells. `split_iff` identifies the local list and disjoint frame. The proof verifies the allocating and mutating body, the reads and both calls with a local return slot. It proves existence of successful runs and the reversal specification. `Concatr` uses measured ghost verification for the pure lemma used in that proof. The proof uses semantic reasoning for ghost steps and explicit framed specifications, without a generic Fig. 4 matching algorithm, automatic frame lifting or a combined list-to-SMT run.
* The [authors’ Rocq development](https://doi.org/10.6084/m9.figshare.34398291.v2), including its separate OX and UX developments and [rocq-smt-lib](https://rocq-prover.org/p/rocq-smt-lib), provides a comparison target. The UX source comparison above identifies the replay results and their scope. Full implementation correspondence remains open.

## Checks

From the standalone package with Lean 4.36.0 and the pinned PaperLib revision, run

```sh
lake build
lake exe runLinter --no-build Papers.arxiv_2611_28916
lake exe axioms --root Papers
```

At the repository root, run `lake build CSEtoSMT` and `lake env lean checks/CSEtoSMT.lean` for the theorem list and the declaration-wide axiom audit. The Linux flake exposes the same check as `checks.x86_64-linux.smt`.
