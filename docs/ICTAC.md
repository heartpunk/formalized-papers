# Denotational Semantics for Symbolic Execution

Voogd, Kløvstad and Johnsen, ICTAC 2023, pp. 370–387. Zotero J7NCNLHG,
PDF JLGY86SB (SHA-256 b1ff9381791066d7bdf195e54dac82bacea0190b6744c58e9f50d593e2b6ebac).
The paper cites [Zenodo 8096802](https://doi.org/10.5281/zenodo.8096802).
The comparison below uses [Aqissiaq/ICTAC-DenotSymbEx at submission](https://github.com/Aqissiaq/ICTAC-DenotSymbEx/tree/4d2136d9920bfe9f0a1a11bb9dd15b3efbb05136).
It is a source map for future verification. No cross-prover equivalence is claimed.

Run `nix develop -c lake build` then `nix develop -c lake env lean checks/ICTAC.lean`.
Import `Voogd`. All names below are in that namespace.

| Source | Lean declaration and comparison obligation |
|---|---|
| Expr.v Aexpr, Bexpr and Maps.v Valuation, sub | Trace.lean Sig, Term, Form, Store, Sub. Instantiate variables as Rocq byte strings, values as naturals, nullary constants, binary addition and binary ≤. Translate BFalse as neg top. Compare satisfaction with evaluation to true. |
| Maps.v Aapply, Bapply, Aeval, Beval, Comp, comp_sub, comp_subB | Term.sub, Form.sub, Term.eval, Form.holds, act, eval_sub, holds_sub. Operations are total. Only variable equality must be decidable. |
| Syntax.v While.Stmt and BigStep.v denot_fun | While.lean Stmt and Exec. Relate Some output to the inductive graph. Undefined means no finite derivation. No choice of a fuel bound is required. |
| BigStep.v Branch, denot__S, loop_helper | Piece and Den (pieces L), abbreviated Big. Relate ensembles extensionally. stop and more give zero and successor unrollings of the union. Sequencing pulls the second domain back along the first transformer. |
| Lemma 1, Definition 1, Theorem 1. BigStep.v pairwise_disjoint_preconditions, big_step_is_partial_function, concrete_symbolic_correspondence | disjoint, deterministic, concrete. The section hypothesis for disjointness is proved here via trace_unique. |
| SmallStep.v red__S, red_star__S, canonical | Steps.lean Step labels carry the appended suffix. Path concatenates them. canonical proves equivalence with Den (traces L) at skip. |
| Correspondence.v acc_subst, acc_pc, PHI, feasible | acc, pc, phi, existence of a store satisfying pre. Lemmas 2–3 are both projections of phi_append. |
| Theorem 2. Correspondence.v small_to_big, big_to_small, big_small_correspondence | image proves both directions even for empty domains. bijection proves unique preimage for inhabited domains, stronger than the Rocq existence iff. |
| Direct.v Sstep, multi_Sstep, direct_if_trace, trace_if_direct | advance, Direct Step, via_trace, accumulated. Each rule emits zero or one event. Proposition 1 compares path conditions by satisfaction, including for nonterminal residuals. |
| Direct.v correctness, completeness | Both directions of direct_exact, with output equality. |

## Procedure extension

Section 5 lies outside that Rocq artifact. Calls.lean represents assignments
by total state updates (skip is identity), tests by predicates and local
parameters by a fresh scoped tuple. Use the global store and a finite tuple
for G and U. Calls restore the caller tuple, retaining the callee globals.
The interface permits arbitrary updates and tests. In the paper's main
program these only access globals. No syntactic renaming theorem for an
infinite store of inactive locals is claimed.

Calls.clock and stable give Lemma 4 on visible frames. Der implements Figure 4
with empty domain at clock zero. exact_run, unique, read_trace and unbounded
relate feasible nested traces and pieces across clocks. Feasibility requires
a successful derivation, since a cutoff has an empty trace and false domain.
The printed §5.3 step leaves the trace unchanged on entry. Replaying that
trace alone would lose the argument of a procedure copying its parameter to
a global. Token.call therefore records argument binding and the nested trace.
