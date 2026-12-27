# Correct and Complete Symbolic Execution for Free

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This Lean 4 package derives concrete and symbolic transitions from the same structural operational semantics (SOS) rules. It proves that identity is a syncrete bisimulation and that the two models correspond along finite paths. The [formalization notes](#formalization-notes) explain the scope of one-step coverage at termination.

## Source & Attribution

- Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva, [*Correct and Complete Symbolic Execution for Free*](https://arxiv.org/abs/2606.21698v1), arXiv:2606.21698v1, 19 June 2026. The conference version appeared at [iFM 2024](https://doi.org/10.1007/978-3-031-76554-4_13).
- Copyright © the authors. The arXiv version is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- Sophie Smithburg’s AI-assisted Lean adaptation translates the definitions, supplies proofs and checks examples. No endorsement by the original authors is implied. This package is released under [Apache 2.0](LICENSE).

- The [review for @jtheory](https://github.com/heartpunk/formalized-papers/pull/6#issuecomment-7823975539) supplied the target-preservation argument, counterexamples and Example 7 checks adapted here. Kløvstad’s related [Coq development](https://github.com/Aqissiaq/symex-formally-formalized/tree/c866b2418d27a82bdf89a076fae79d513646bb07) proves fixed-language results in `BasicConcrete.v` (142, 195) and `ContextReduction.v` (197). The latter matches existing steps at one valuation, requiring feasibility in the symbolic-to-concrete direction. These related statements were compared by inspection. They do not supply the generic rule-format theorem. We identified no dedicated mechanization of the arXiv version.

## Main Results

All declarations live in [`Papers.arxiv_2606_21698`](Papers/arxiv_2606_21698/).

| Source | Module | Lean declarations |
| --- | --- | --- |
| §3 expressions, predicates and Boolean formulas | `Substitution` | `Expr`, `Algebra`, `Formula`, `Predicates`, `Expr.eval`, `Formula.eval` |
| §§3, 6 and Appendix A, term algebra | `Substitution` | `eval_extension`, `subst_extension`, `eval_unique`, `operations_alone`, `subst_units`, `subst_assoc`, `flatten_natural`, `eval_flatten` |
| Definitions 1–2, rule format and specification | `Rules` | `Language`, `Program`, `Ref`, `Rule`, `Specification`, `targetOf` |
| Definitions 3 and 6, Lemma 2 | `MetaSubstitution` | `concreteOutput`, `symbolicOutput`, `OccursIn`, `meta_substitution` |
| Definition 4, concrete semantics | `Semantics` | `concrete`, `CStep`, `concrete_rule`, `deterministic` |
| Definition 5, Lemma 1(i–ii) | `Substitution` | `after`, `eval_after`, `formula_eval_after`, `satisfies_after` |
| Definition 7, symbolic semantics | `Semantics` | `symbolic`, `SStep`, `feasible_rule`, `realize_rule` |
| Proposition 1, one-step coverage | `Products`, `Coverage` | `finite_product`, `finite_successors`, `feasible_unique`, `coverage`, `coverage_enabled`, `terminal_boundary`, `nested_boundary` |
| Definition 8, Theorem 1 | `Bisimulation` | `Syncrete`, `step_correct`, `step_complete`, `identity_bisimulation` |
| §2 and Corollary 1 | `Paths` | `Path`, `concrete_path_unique`, `path_correct`, `path_complete`, `correctness`, `completeness` |
| Examples 1–3 and Figure 1 | `While` | `While.lang`, `While.signature_example`, `While.rule`, `While.spec` |
| Examples 4 and 7 | `WhileExamples` | `While.abs_negative`, `While.abs_positive`, `While.abs_symbolic`, `While.abs_branch_step`, `While.abs_branch_feasible`, `While.abs_final` |
| Examples 5 and 6 | `Example` | `Example.transform_initial`, `Example.eval_negation`, `Example.assignment_outputs` |
| §7 displayed array and sampling rules | `Arrays`, `Sampling` | `Arrays.assignment`, `Arrays.ifRules`, `Arrays.sifRules`, `Sampling.rule`, `Sampling.sample_agreement`, `Sampling.sample_index` |
| Iterating Proposition 1 | `Progress` | `enabled_not_preserved`, `step_enabled`, `sstep_enabled`, `while_reserved`, `while_coverage` |
| Example 7, exact frontiers | `Progress` | `abs_first`, `abs_second`, `abs_substitution`, `abs_store`, `abs_execution` |
| §7 array interpretation | `ArrayValues` | `Arrays.sparse`, `Arrays.no_delta`, `Arrays.no_delta_read`, `Arrays.integer_fallback` |
| §7 sorted writes | `SortedWrite` | `SortedWrite.step`, `SortedWrite.present` |
| §7 control and path coverage | `ArraySOS` | `Arrays.spec`, `write_success`, `write_error`, `check_if`, `branch_if`, `loop_safe`, `loop_error`, `unroll`, `loop_exit`, `reserved`, `RandomWhile.path_coverage` |
| §7 sampling throughout While | `RandomWhile` | `step`, `path`, `from_initial`, `sound`, `complete`, `two_draws` |

## Formalization Notes

### Terms and transitions

Arguments of an n-ary operator are indexed by `Fin n`. A rule may refer to any source program and to the targets of exactly those premises that progress. The input store and each premise output have separate names. Lemma 2 requires agreement only on names actually read by the conclusion. For example, simultaneously doubling x and copying its old value into y sends (21, 0) to (42, 21). Assigning 0 − x then yields (−42, 21).

The opening of Appendix A describes the extension of the evaluation map as unique. This uses the action on generators from §3. The operation equation in isolation does not suffice. For a single unary operator interpreted as identity on Booleans, both constant maps preserve the operation (`operations_alone`). Fixing each leaf as well gives uniqueness (`eval_unique`). The two appendix squares use substitution by variables for renaming and substitution by the identity for flattening. In the proof of Lemma 1(ii) the third line for an atomic predicate repeats the first argument in the last position. The statement and the other lines use the entire tuple, as does `formula_eval_after`.

The specification supplies both trigger polarities for every set of progressive premises. Definition 7 takes the full product of child outcomes, including infeasible ones. The conjunction retains every child's condition in index order. Conditions are syntax trees. We compare their truth at each valuation without assuming that differently grouped trees are equal.

### One-step coverage and termination

Proposition 1 states that distinct outgoing conditions are disjoint and that their disjunction is equivalent to the incoming condition. The second clause needs a convention about which sources count. The appendix treats constants as having two rules, while Definition 2 exempts the termination symbol ✓. As in the discussion following Definition 4, ✓ has no outgoing step. At (✓, id, ⊤) the outgoing disjunction is empty and hence false. `terminal_boundary` checks this case.

At each valuation, `coverage` identifies the outgoing disjunction with the incoming condition conjoined with `Enabled`. Thus a witness to failure consists precisely of a valuation satisfying the condition and a source containing ✓, including a nested occurrence.

We allow ✓ anywhere in a closed term, following the inclusion of ✓ in Σ. If it occurs below a constructor, one of the required premise sets is empty. For instance, `While.seq_boundary` checks the raw term `seq skip ✓`. The second premise is required even though the conclusion ignores its result. This term is outside the ordinary While source grammar. As `nested_boundary` shows, neither transition system can step from it. The observation after Definition 4 that every program except ✓ has exactly one concrete successor therefore also depends on reserving ✓ for whole results. This convention must cover rule targets too. Definition 1 (p. 7) admits a changed Skip rule producing `seq ✓ ✓`. In `Progress.enabled_not_preserved`, ordinary Skip then reaches a disabled nonterminal term in one step.

`Progress.Reserved` requires each target to be ✓ or contain no ✓. A reference to a premise result already requires progress. With this additional convention, both concrete and raw symbolic steps preserve the alternative “stopped or enabled”. Figure 1 meets the condition. `Progress.while_coverage` proves the disjunction at every nonterminal node of every finite symbolic path from a ✓-free While source. The condition is sufficient for this iteration. It is absent from Theorem 1 and Corollary 1.

`Enabled p` means that p contains no ✓. The equivalence `concrete_rule` checks this domain against the concrete premise rule. For every source, `coverage` proves finiteness and pairwise disjointness. A valuation satisfies some outgoing condition exactly when it satisfies the incoming condition and the source is enabled. `coverage_enabled` gives the stated disjunction on this domain. No transition is added to a stopped program.

### Bisimulation and paths

Theorem 1 and Corollary 1 apply to all terms, including stopped ones. Each direction of the bisimulation matches an existing step. For correctness, satisfaction of the last condition suffices to recover every intermediate store and the unique concrete path from the same start of the same length. For completeness, every concrete path lifts to a symbolic path whose conditions all hold at the initial valuation. Paths include zero steps and finite prefixes of nonterminating executions. The paper leaves the choice of a search strategy open.

### Examples and extensions

The calculation in Example 2 uses disjunction and falsity from §3 and writes the positive comparison with >. `signature_example` uses the equivalent reversed < test. `Progress.abs_execution` recovers both concrete steps of the absolute-value program from Example 7 for arbitrary stores, including all inputs in Example 4 with x = −42.

The While instance uses integers and numbers its variables by natural numbers. Where Figure 1 omits a rule with trigger ¬⊤, we use the same conclusion as for ⊤. Example 7 shows the simplified conditional branches. Under the full premise product, choosing ¬⊤ for either the assignment or the skip makes the whole branch infeasible. `While.abs_branch_feasible` and `While.abs_final` check all trigger choices, recovering the two feasible transformations. `While.loop_once` also exercises both sequencing rules and both loop guards.

On p. 12, Example 7 displays two branches and four continuations. `Progress.abs_first` gives all first successors in both directions, with three independent polarity choices. Fixing both child triggers to ⊤ and removing redundant true conjuncts gives the displayed pair. `Progress.abs_second` gives exactly the two final trigger choices per branch. Keeping both gives the four displayed continuations, including the two with ¬⊤. The final stores agree with the displayed substitutions on **every** variable, as syntax and after evaluation.

### Arrays (§7, pp. 13–14)

The paper supplies ε for lookup, functional update and domain cardinality. `Arrays.ArrayMap` represents partial maps on the naturals, `lookup` returns an option and `Size` witnesses finite cardinality by a duplicate-free enumeration. An infinite domain has no finite size. Even a singleton with domain {1} passes the size bound at 0 where lookup fails, and fails it at 1 where lookup succeeds (`sparse`).

Section 3 interprets a unary predicate on values. Section 7 specifies δ by expression structure. `ArrayValues` isolates necessary instances of clauses (i)–(iii) and records (iv) for ordinary operations. The contradictions need no assumption about priority among overlapping clauses.

- **Updates.** Updating index 1 to 7 in {0 ↦ 1} and {0 ↦ 1, 1 ↦ 0} gives the same map. The original sizes give opposite bounds. Clauses (i) and (iii) alone therefore preclude any such value predicate, even for finite dense arrays.
- **Reads.** If a bounds failure returns an integer, that result coincides with an integer constant which must pass δ. This contradicts (i) and (ii). Every total integer fallback fails already on the empty array. This argument depends on the result sort. The printed partial lookup itself specifies no fallback.

`Arrays.Operators.delta` retains the printed unary predicate. The displayed assignment checks only the left-hand access, independently of the right-hand side. The two conditional stages leave the safety test on Boolean formulas as a parameter. The paper sketches safe loops by analogy and leaves Error handling open. `no_update_instance` derives the contradiction for any proposed `Language` and `Operators` interpreting literals and `Arrays.write` according to ε. Even a noninjective representation maps equal results to equal values. `guard_collision` shows that the assignment guard accepts any read evaluating like an accepted integer literal. These rule families do not constitute a complete array specification satisfying the printed requirements.

[ArraySOS](Papers/arxiv_2606_21698/ArraySOS.lean) assembles the clauses into a full rule table for the original concrete and symbolic step relations. It keeps expressions, values, δ and Boolean safety parametric. Under the displayed assignment guard, success evaluates the supplied update expression in the old state and terminates. Failure reaches Error with the original state. This says nothing about the subsequent Error action, which the caller supplies separately.

The generic table allows both assignment forms on every variable. [SortedWrite](Papers/arxiv_2606_21698/SortedWrite.lean) specializes the actual step to §7, p. 13. `pack` represents arbitrary disjoint scalar and array stores. For any index and RHS evaluating to a natural index and an integer, `step` computes the guarded transition. Success writes `updateAt` at the specified array, preserving every other cell, array and scalar. Failure signals Error with no change. `present` proves lookup on the domain. Missing reads and ill-sorted operations have arbitrary completions because the generic algebra is total. For every unary δ, the guard selects one of these outcomes. This supplies no bounds guarantee from δ. The paper’s size test need not imply membership.

For example, the guard of `a[0] := b[0]` may accept the left access even when the right access is undefined. With an arbitrary completion, a successful step can then leave a scalar in the array slot. The integer RHS premise of `SortedWrite.step` matters here. Checking the RHS as well would change the printed rule on p. 13.

The handler in `Arrays.spec` controls Error alone. Sequencing retains an enabled continuation. When the handler terminates the continuation runs, and a diverging handler blocks it. In a loop the continuation can include another test of the loop condition. The paper leaves error handling open.

For every pair of enabled branches, `check_if` takes the safety step to Error or the safe conditional. The latter selects an original branch by `branch_if`. Neither step commits any premise writes. Likewise `loop_error` and `loop_exit` distinguish failing the safety check from a false loop guard.

The loop expansion implements the analogy on p. 14. The first stage tests safety and the second tests the guard. A true branch sequences the original body with the unchecked loop so every iteration repeats the safety check. This is an explicit interpretation of the sketch. It does not repair δ. For any Error handler respecting the termination convention, `Arrays.reserved` proves the hypothesis of `Progress.path_coverage` for the entire rule table.

### Randomization (§7, pp. 14–15)

`RandomWhile.spec` embeds Figure 1 and adds sampling into ordinary variables. Source assignments retain the original While syntax over X. We likewise keep the original guard syntax. Only stores acquire the disjoint stream names Y. As for Skip, the infeasible ¬⊤ sampling rule has the same output as the positive rule.

The embedded While rules preserve the target shapes of Figure 1, and the sampling rule targets ✓. Thus `RandomWhile.spec` also satisfies `Progress.Reserved`. Starting from an enabled program, `Progress.path_coverage` applies at every nonterminal node of a finite symbolic path, including infeasible branches. `RandomWhile.reserved` and `RandomWhile.path_coverage` check this application of the generic result.

`draw` follows the premise whose store the current action commits. Sequencing forwards only its first premise. Testing a conditional or loop consumes no sample, even if a required premise samples. `step` proves that a selected sample assigns the next name, leaves other ordinary variables unchanged and shifts the tail once. All other actions preserve the tail. `path` and `from_initial` establish the exact offset for every finite prefix. `sound` and `complete` connect those paths to execution at an arbitrary initial valuation. `two_draws` checks that two sequential samples use names 0 and 1 and leave the tail starting at 2. This derives an index for the shifting semantics. It does not compare two independently implemented machines. These statements concern stream positions. They assume no probability law and imply no statistical independence of values.

## Verification

Run `lake build`, `lake exe runLinter --no-build Papers.arxiv_2606_21698` and `lake exe axioms --root Papers` here. The proof modules import only Lean core and each other. The pinned PaperLib dependency provides the standalone audit tools.
