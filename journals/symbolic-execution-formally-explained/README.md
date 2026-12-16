# Symbolic execution formally explained

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This independent Lean 4 translation follows the 2021 journal article. It proves the basic and recursive execution results and formalizes the object-oriented trace calculus. The [formalization notes](#formalization-notes) explain a scope convention in Proposition 3.1 and a well-typed trace for which the reverse implication in Theorem 4.5 fails under the printed allocation rules.

## Source & Attribution

- Frank S. de Boer and Marcello Bonsangue, [*Symbolic execution formally explained*](https://doi.org/10.1007/s00165-020-00527-y), *Formal Aspects of Computing* **33**, 617–636 (2021). [Published PDF](https://link.springer.com/content/pdf/10.1007/s00165-020-00527-y.pdf).
- Copyright © the authors. The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- Sophie Smithburg’s AI-assisted Lean adaptation makes the syntax and semantics explicit, supplies proofs, and adds examples and separately labeled variants. No endorsement by the authors is implied. The Lean package is released under [Apache 2.0](LICENSE).

## Main Results

All modules are in [`Papers.symbolic_execution_formally_explained`](Papers/symbolic_execution_formally_explained/). The last column uses names relative to that namespace.

| Article | Module | Lean declarations |
| --- | --- | --- |
| §2, Lemma 2.1 and Corollary 2.2 | `Expressions` | `Signature`, `Expr`, `Cond`, `eval_after`, `cond_after`, `assignment` |
| Theorems 2.3 and 2.4 | `Basic` | `Basic.SStep`, `Basic.CStep`, `Basic.correctness`, `Basic.completeness` |
| §2.1, array operations and error branches | `Arrays` | `Arrays.read_write`, `Arrays.eval_after`, `Arrays.Step`, `Arrays.store_cases`, `Arrays.bases_agree`, `Arrays.two_writes` |
| §3, call-by-value stacks, Lemma 3.3 and Corollary 3.4 | `Recursion` | `Recursion.SStep`, `Recursion.CStep`, `Recursion.substitution`, `Recursion.assignment` |
| Proposition 3.1 and Corollary 3.2 | `Scope` | `Recursion.reachable_scoped`, `Recursion.substitution_scope`, `Recursion.main_counterexample`, `Recursion.path_scope`, `Recursion.local_independence` |
| Theorems 3.5 and 3.6 | `RecursionPaths`, `RecursionExample` | `Recursion.correctness`, `Recursion.completeness`, `Recursion.Witness.nested_calls` |
| §4, expressions, heaps and forward trace generation | `Heap`, `Generation` | `Heap.Term.eval`, `Heap.Consistent`, `Heap.Generate`, `Heap.setter_trace`, `Heap.faultTrace_generated` |
| Definition 4.1 and Lemma 4.3 | `Delta` | `Heap.Term.delta`, `Heap.Receivers`, `Heap.delta_iff` |
| Definition 4.2 and concrete trace execution | `Traces`, `Functionality` | `Heap.Path`, `Heap.Path.functional`, `Heap.Step`, `Heap.finishes_iff` |
| Lemma 4.4, assignment and fresh allocation | `Assignment`, `Allocation`, `Functionality` | `Heap.eval_subst`, `Heap.NewSub`, `Heap.eval_new`, `Heap.normal_iff`, `Heap.alloc_path_iff` |
| Conditional rewrites on p. 630 | `Distribution` | `Heap.read_ite_iff`, `Heap.strict_distribution`, `Heap.eq_ite_left`, `Heap.eq_ite_right` |
| Theorem 4.5 | `Traces`, `AllocationExample` | `Heap.path_of_execution`, `Heap.printed_iff`, `Heap.printed_of_defined`, `Heap.allocation_counterexample`, `Heap.missing_premise`, `Heap.checked_iff` |
| §4.1, fields as arrays | `FieldArrays` | `Heap.read_as_array`, `Heap.field_write`, `Heap.field_initialize`, `Heap.fresh_field` |

## Formalization Notes

### Basic and recursive programs

Sections 2 and 3 use lists for sequences, list append for composition and the empty list for ε. Associativity and the unit laws follow from list laws. A self-assignment still consumes a transition. Operations and tests have fixed finite arities and total interpretations. The proofs work for arbitrary variable types with decidable equality, including the finite variable sets of §3. A call supplies one actual per formal, indexed by the local names. Global and local names are disjoint by construction.

The correctness and completeness proofs cover arbitrary reachable prefixes. The recursive proofs match every suspended frame as well as the active frame and global store. `Recursion.realize_run` and `Recursion.lift_run` also allow empty final stacks. The loop in `Basic.Witness` and the recursive call that restores a caller’s local in `Recursion.Witness` are additional test cases.

**Scope in Proposition 3.1 (pp. 623–625).** Under the total-map declaration of τ, main initially maps every local u to u. After a global assignment, τ still does so. `main_counterexample` checks a single step with a procedure call still to come. If “in its domain” means the formals bound by the current activation, main binds none. Lean proves that every global image is local-free and that each τ(u) is local-free exactly when the frame has a caller. The path condition is always local-free for a main statement without locals, as in Corollary 3.2. Theorems 3.5 and 3.6 do not depend on discarding main’s identity entries.

The symbolic union on p. 624 maps variables to expressions. The concrete choice rules on p. 626 retain the concrete local valuation L where the display uses τ. The negative object-language choice on p. 629 retains the same continuation as the positive branch.

### Array conventions

Section 2.1 uses the printed inclusive upper bound. For a bounded assignment the display on p. 623 writes the base as a. `Arrays.Base.literal` takes this to mean the initial array. `Arrays.Base.current` reads it as shorthand for σ(a). Two successive writes to distinct indices distinguish the readings. They agree precisely when the initial and current arrays agree off the written index. Both leave the bound unchanged. The module covers the displayed rules and their guards. It leaves further execution of an error statement open, as does the article. Section 4.1 checks the field-array equations without adding a second object-machine semantics.

### Object traces

The model uses natural numbers for names and class-indexed identities, a finite heap domain, and strict expressions. Scalar operations on Boolean and integer data cannot manufacture references. A failed evaluation is distinct from the value nil. `Consistent` excludes dangling references. `Sorted` records the part of the paper’s typing convention used in the proof, namely that receivers at reachable prefixes cannot evaluate to scalar data. It permits nil. The trace rules include fresh variables, static method lookup, simultaneous inlining and return. Theorem 4.5 concerns traces directly, so the concrete semantics at this level consumes trace actions.

**Domain of allocation substitution (p. 630).** `NewSub` and `Path` are single-valued relations. This keeps the domain of the paper’s partial substitution visible. A fresh name can occur directly as a receiver or equality operand. `normal_iff` and `alloc_path_iff` characterize the syntactic requirement. We do not assume that every conditional can be normalized without changing its meaning. Under the strict interpretation on p. 631, reading a field of `if true then x else nil` succeeds for a live x. Distributing the read evaluates the unused `nil.f` and fails. `read_ite_iff` gives the exact condition for this rewrite. Both equality rewrites preserve evaluation.

### Theorem 4.5 and nil-pointer errors

Consider a class C with a single field f of type C. Start with an empty heap and all variables nil. Allocate a new C into z, then take the negative branch of `z = y.f`. The trace generator uses a fresh temporary x.

1. The trace allocates x, copies x to z and tests `¬(z = y.f)`.
2. Working backwards through the copy gives `¬(x = y.f)`, apart from true conjuncts.
3. The mixed equality clause on p. 630 reduces `x = y.f` to false. The printed path condition therefore holds.
4. Concrete evaluation must read `y.f`. Since y is nil, the test fails for every choice of fresh identity.

`OneClass.fault_typed` checks static typing in this fragment. `faultTrace_generated` checks freshness and generation, and `OneClass.fault_prefix` uses two nonempty branches. No conditional normalization is involved. `allocation_counterexample` packages the true printed condition and the absence of a concrete run. `live_receiver` checks the same trace on a heap where the field can be read.

The allocation part of Lemma 4.4 assumes definedness on both sides. In this example the suffix condition after allocation is undefined, so the lemma does not give the reverse implication in Theorem 4.5. `discard_iff` shows that discarding the other operand in a mixed equality preserves its value exactly when that operand is defined.

- **Printed rules.** `Policy.printed` keeps both mixed equality clauses. Concrete execution implies satisfaction of the path condition. Lean proves both directions without allocation, and also with allocation when the suffix condition has a value after every reachable allocation. The latter is an extra sufficient hypothesis, violated by this trace.
- **Separate variant.** `Policy.checked` replaces a mixed comparison by `¬(r = r)`, where r is the residual expression for the other operand. This is false on any value and propagates an error. `checked_iff` proves both directions for this variant on consistent states and sorted traces within the substitution domain. It uses the same concrete semantics. `checked_rejects` checks the example.

## Verification

Run `lake build`, `lake exe runLinter --no-build Papers.symbolic_execution_formally_explained` and `lake exe axioms --root Papers` from this directory. The proof files use Lean core and each other. PaperLib supplies the audit tools.
