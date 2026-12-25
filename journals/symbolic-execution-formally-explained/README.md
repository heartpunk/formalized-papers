# Symbolic execution formally explained

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This independent Lean 4 translation follows the 2021 journal article. It proves the basic and recursive execution results and formalizes the object-oriented trace calculus. The [formalization notes](#formalization-notes) explain a scope convention in Proposition 3.1 and three distinct limits of Theorem 4.5. A generated trace can lack a path condition. Distributing a read can lose a successful run under strict evaluation. Separately, the printed allocation rule can discard a fault.

## Source & Attribution

- Frank S. de Boer and Marcello Bonsangue, [*Symbolic execution formally explained*](https://doi.org/10.1007/s00165-020-00527-y), *Formal Aspects of Computing* **33**, 617–636 (2021). [Published PDF](https://link.springer.com/content/pdf/10.1007/s00165-020-00527-y.pdf).
- Copyright © the authors. The article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and provided [without warranties](https://creativecommons.org/licenses/by/4.0/legalcode#s5).
- Sophie Smithburg’s AI-assisted Lean adaptation makes the syntax and semantics explicit, supplies proofs, and adds examples and separately labeled variants. No endorsement by the authors is implied. The Lean package is released under [Apache 2.0](LICENSE).

### Related work

The independent Coq development [symex-formally-formalized](https://github.com/Aqissiaq/symex-formally-formalized/tree/c866b2418d27a82bdf89a076fae79d513646bb07) contains basic correspondence results (`BasicConcrete.v`, lines 142–255) and recursion with one parameter and an extended caller scope (`Recursion.v`, lines 29, 87–90, 168, 224). Its `_CoqProject` excludes `Oop.v`. In that file the allocation argument is unfinished (line 365) and `subst_newB` (lines 202–208) simplifies even equalities unrelated to the fresh variable. This is a source comparison only. The Lean proofs are independent. The [review of this port](https://github.com/heartpunk/formalized-papers/pull/7#issuecomment-7823257342) suggested the two field traces and the extra test guard below.

## Main Results

All modules are in [`Papers.symbolic_execution_formally_explained`](Papers/symbolic_execution_formally_explained/). The last column uses names relative to that namespace.

| Article | Module | Lean declarations |
| --- | --- | --- |
| §2, Lemma 2.1 and Corollary 2.2 | `Expressions` | `Signature`, `Expr`, `Cond`, `eval_after`, `cond_after`, `assignment` |
| Theorems 2.3 and 2.4 | `Basic` | `Basic.SStep`, `Basic.CStep`, `Basic.correctness`, `Basic.completeness` |
| §2.1, p. 622 extension of Theorems 2.3 and 2.4 | `Unbounded` | `Unbounded.eval_after`, `Unbounded.assignment`, `Unbounded.store`, `Unbounded.correctness`, `Unbounded.completeness` |
| §2.1, array operations and error branches | `Arrays` | `Arrays.read_write`, `Arrays.eval_after`, `Arrays.Step`, `Arrays.store_cases`, `Arrays.bases_agree`, `Arrays.two_writes` |
| §3, call-by-value stacks, Lemma 3.3 and Corollary 3.4 | `Recursion` | `Recursion.SStep`, `Recursion.CStep`, `Recursion.substitution`, `Recursion.assignment` |
| Proposition 3.1 and Corollary 3.2 | `Scope` | `Recursion.reachable_scoped`, `Recursion.substitution_scope`, `Recursion.main_counterexample`, `Recursion.path_scope`, `Recursion.local_independence` |
| Theorems 3.5 and 3.6 | `RecursionPaths`, `RecursionExample` | `Recursion.correctness`, `Recursion.completeness`, `Recursion.Witness.nested_calls` |
| §4, expressions, heaps and forward trace generation | `Heap`, `Generation` | `Heap.Term.eval`, `Heap.Consistent`, `Heap.Generate`, `Heap.Forward.call_order`, `Heap.setter_trace`, `Heap.faultTrace_generated` |
| Definition 4.1 and Lemma 4.3 | `Delta` | `Heap.Term.delta`, `Heap.Receivers`, `Heap.delta_iff` |
| Definition 4.2 and concrete trace execution | `Traces`, `Functionality` | `Heap.Path`, `Heap.Path.functional`, `Heap.Step`, `Heap.finishes_iff` |
| Lemma 4.4, assignment and fresh allocation | `Assignment`, `Allocation`, `Functionality` | `Heap.eval_subst`, `Heap.NewSub`, `Heap.eval_new`, `Heap.normal_iff`, `Heap.alloc_path_iff` |
| Conditional rewrites on p. 630 | `Distribution` | `Heap.read_ite_iff`, `Heap.strict_distribution`, `Heap.eq_ite_left`, `Heap.eq_ite_right` |
| Theorem 4.5 | `Traces`, `AllocationExample` | `Heap.path_of_execution`, `Heap.printed_iff`, `Heap.printed_of_defined`, `Heap.allocation_counterexample`, `Heap.missing_premise`, `Heap.checked_iff` |
| §4, static typing and application | `AllocationExample` | `Heap.OneClass.sorted`, `Heap.OneClass.checked_of_typed` |
| Definition 4.2, p. 630 rewrites and Theorem 4.5 | `FieldAllocation` | `Heap.FieldAllocation.generated`, `prefixes`, `no_path`, `distributed_equality`, `distributed_failure`, `guard_blocks_fault` (same namespace) |
| §4.1, streamed and explicit algorithms | `Forward`, `ArrayPass`, `ArrayExecution`, `ReceiverCheck` | `exact_path`, `generated_prefix`, `resume`, `create_read`, `arrays_eq`, `eliminated`, `separation`, `printed_fault`, `ArrayPass.checked`, `alias_failure`, `correct` |
| §4.1, fields as arrays | `FieldArrays` | `Heap.read_as_array`, `Heap.field_write`, `Heap.field_initialize`, `Heap.fresh_field`, `Heap.createField`, `Heap.fresh_read`, `Heap.createField_correct` |
| §5, postcondition test (p. 635) for the basic language | `Basic` | `Basic.postcondition` |

## Formalization Notes

### Basic and recursive programs

Sections 2 and 3 use lists for sequences, list append for composition and the empty list for ε. Associativity and the unit laws follow from list laws. A self-assignment still consumes a transition. The port gives tests a separate sort where §2 uses Boolean values. Operations and tests have fixed finite arities and total interpretations. The proofs work for arbitrary variable types with decidable equality, including the finite variable sets of §3. A call supplies one actual per formal, indexed by the local names. Global and local names are disjoint by construction.

The correctness and completeness proofs cover arbitrary reachable prefixes. `Basic.postcondition` combines both directions. Concrete partial correctness for all terminating runs is equivalent to checking the substituted postcondition under every terminating symbolic path condition. This does not require finite exploration. The recursive proofs match every suspended frame as well as the active frame and global store. `Recursion.realize_run` and `Recursion.lift_run` also allow empty final stacks. The loop in `Basic.Witness` and the recursive call that restores a caller’s local in `Recursion.Witness` are additional test cases.

**Scope in Proposition 3.1 (pp. 623–625).** Under the total-map declaration of τ, main initially maps every local u to u. After a global assignment, τ still does so. `main_counterexample` checks a single step with a procedure call still to come. If “in its domain” means the formals bound by the current activation, main binds none. Lean proves that every global image is local-free and that each τ(u) is local-free exactly when the frame has a caller. The path condition is always local-free for a main statement without locals, as in Corollary 3.2. Theorems 3.5 and 3.6 do not depend on discarding main’s identity entries.

The symbolic union on p. 624 maps variables to expressions. The concrete choice rules on p. 626 retain the concrete local valuation L where the display uses τ. In the call case on p. 628 the displayed chain for the callee’s formal uses the caller’s formal where the actual expression is needed. `Recursion.actuals` uses the actual as specified in the transition. The negative object-language choice on p. 629 retains the same continuation as the positive branch.

### Array conventions

**Unbounded arrays (p. 622).** [Unbounded](Papers/symbolic_execution_formally_explained/Unbounded.lean) extends both correspondence theorems to the basic language with cell writes. Each scalar has its own type. Each one-dimensional array has its own index and cell types. Names and indices have decidable equality. No enumeration, bound or equality on cells is needed. A concrete update reads both operands in the old store and changes a single cell. Its symbolic counterpart appends the substituted operands to the current array expression. Reads expand all prior writes through conditional expressions. The two proofs cover arbitrary finite prefixes, including loops and choice, and recover the whole store.

**Bounded arrays (pp. 622–623).** Section 2.1 uses the printed inclusive upper bound. For a bounded assignment the display on p. 623 writes the base as a. `Arrays.Base.literal` takes this to mean the initial array. `Arrays.Base.current` reads it as shorthand for σ(a). Two successive writes to distinct indices distinguish the readings. They agree precisely when the initial and current arrays agree off the written index. Both leave the bound unchanged. The module covers the displayed rules and their guards. These bounded rules use natural indices. The correspondence theorems above concern unbounded arrays. It leaves further execution of an error statement open, as does the article. Page 623 mentions four choice transitions and displays two. `Arrays.Step` gives the two successful polarities and one shared error transition. A relation cannot distinguish duplicate errors with identical endpoints.

### Object traces

The model uses natural numbers for names and class-indexed identities, a finite heap domain, and strict expressions. Scalar operations on Boolean and integer data cannot manufacture references. A failed evaluation is distinct from the value nil. `Consistent` excludes dangling references. `Sorted` records the part of the paper’s typing convention used in the proof, namely that receivers at reachable prefixes cannot evaluate to scalar data. It permits nil. The trace rules include fresh variables, static method lookup, simultaneous inlining and return. `Forward.call_order` proves the order claim on p. 629 for every permutation of the zipped parameter assignments. The receiver test stays first. Given the generator’s length, distinctness and freshness premises, the same continuations finish from the same inputs, even when some actuals fail to evaluate. Theorem 4.5 concerns traces directly, so the concrete semantics at this level consumes trace actions.

**Executing Definition 4.2.** [Calculate](Papers/symbolic_execution_formally_explained/Calculate.lean) computes the condition backwards from any finite action list. For each policy, `substituteNew_iff` and `calculate_iff` identify the results with the exact syntax of the two relations. The calculator checks every argument of a primitive and both operands of mixed equality, even when the printed rule later discards one. `calculate_none` distinguishes a missing derivation from a false condition. `calculated_checked` relates the resulting condition to concrete execution under the same consistency and sorting hypotheses as `checked_iff`. The printed counterexample still applies.

**Domain of allocation substitution (p. 630).** `NewSub` and `Path` are single-valued relations. This keeps the domain of the paper’s partial substitution visible. A fresh name can occur directly as a receiver or equality operand. `normal_iff` and `alloc_path_iff` characterize the syntactic requirement. We do not assume that every conditional can be normalized without changing its meaning. Under the strict interpretation on p. 631, reading a field of `if true then x else nil` succeeds for a live x. Distributing the read evaluates the unused `nil.f` and fails. `read_ite_iff` gives the exact condition for this rewrite. Both equality rewrites preserve evaluation.

### Generated traces and the domain of Theorem 4.5

`OneClass.sorted` derives the reachable-prefix condition from static typing for a fragment with one reference class, reference fields and variables, equality and negation. Initially the heap must be consistent, and variables and live fields must contain references or nil. The proof covers all fresh choices and field writes. `OneClass.checked_of_typed` applies the checked theorem with those premises. This fragment supplies no type checker for the full language.

In [FieldAllocation](Papers/symbolic_execution_formally_explained/FieldAllocation.lean), start with y live and y.f nil. Execute `y.f := new C` via fresh x. The rules on p. 629 generate both traces below, also as prefixes before nonempty branches (`generated`, `prefixes`). Both traces are typed and execute. Backwards through the copy, y.f becomes `if y = y then x else y.f fi`. The bare x in that conditional is outside the domain of `NewSub`. Under **either** policy neither unmodified trace has a `Path` (`no_path`). This matters for the claim about every generated trace at the end of p. 633.

| Test and chosen branch | Applying the proposed transformation on p. 630 |
|---|---|
| `y.f = nil`, negative | Distributing equality exposes x as an operand. Both policies give a true initial condition (`distributed_equality`). |
| `y.f.g = nil`, positive | The new object's g is nil. The suffix holds after allocation. Distributing the read over the conditional evaluates the old y.f.g too, which faults. Substitution now exists but the initial condition is undefined under both policies (`distributed_failure`). |

The second row refutes execution implying satisfaction **with this distribution and strict evaluation**. The paper introduces the conditional as a ternary operation on p. 628 and calls operations strict on p. 631. A lazy conditional would skip the failing arm. The example does not rule out other normalization strategies. The next counterexample needs no distribution.

### Theorem 4.5 and nil-pointer errors

Consider a class C with a single field f of type C. Start with an empty heap and all variables nil. Allocate a new C into z, then take the negative branch of `z = y.f`. The trace generator uses a fresh temporary x.

1. The trace allocates x, copies x to z and tests `¬(z = y.f)`.
2. Working backwards through the copy gives `¬(x = y.f)`, apart from true conjuncts.
3. The mixed equality clause on p. 630 reduces `x = y.f` to false. The printed path condition therefore holds.
4. Concrete evaluation must read `y.f`. Since y is nil, the test fails for every choice of fresh identity.

`OneClass.fault_typed` checks static typing in this fragment. `faultTrace_generated` checks freshness and generation, and `OneClass.fault_prefix` uses two nonempty branches. No conditional normalization is involved. `allocation_counterexample` packages the true printed condition and the absence of a concrete run. `live_receiver` checks the same trace on a heap where the field can be read.

Definition 4.2 (p. 630) omits δ(b) because a test evaluating to true cannot have faulted. That reasoning applies in the state where b is tested. Backward substitution across allocation can erase the operand that would have faulted. `FieldAllocation.guard_blocks_fault` checks that recording b ∧ δ(b) rejects this example even with printed allocation. General correctness of that change is open.

The allocation part of Lemma 4.4 assumes definedness on both sides. In this example the suffix condition after allocation is undefined, so the lemma does not give the reverse implication in Theorem 4.5. `discard_iff` shows that discarding the other operand in a mixed equality preserves its value exactly when that operand is defined.

- **Printed rules.** `Policy.printed` keeps both mixed equality clauses. Given an unrearranged `Path` derivation and a consistent initial state, concrete execution implies satisfaction of its condition. Both equivalences additionally require `Sorted`. The first (`printed_iff`) excludes allocation. The second (`printed_of_defined`) allows allocation when the suffix condition has a value after every reachable allocation. The latter is an extra sufficient hypothesis, violated by this trace.
- **Separate variant.** `Policy.checked` replaces a mixed comparison by `¬(r = r)`, where r is the residual expression for the other operand. This is false on any value and propagates an error. `checked_iff` proves both directions for this variant on consistent states and sorted traces within the substitution domain. It uses the same concrete semantics. `checked_rejects` checks the example.

Why require `Sorted`? In `FieldAllocation.scalar_receiver`, the assignment `y.f := nil` has a true condition but cannot execute when y is a scalar. The initial state is consistent and the trace has no allocation. This example lies outside the paper’s well-typed programs. It illustrates the role of the Lean hypothesis.

### Fields as arrays

For `y.f := new C`, §4.1 (p. 634) first writes `f[y] := x`, then `g[x] := nil` for every declared field g. `createField` constructs these array expressions from variable names before choosing identities. For any live receiver and fresh object, `createField_correct` compares their evaluation with concrete allocation followed by the copy. It covers every old live cell and each listed fresh field. `fresh_read` shows that reading the updated g at x evaluates to nil for every valuation and agrees with each heap substitution result. The new `selectField` generates the corresponding heap term for every read in this array language. It simplifies matching variable names and retains a conditional equality for distinct names because they can alias. `selectField_eval` proves the expansion correct under arbitrary object assignments. For every declared fresh field, `select_created` derives the syntactic residual nil and identifies it with the result of the backward rule under either policy. The field list is an input because the port has no class declaration table. This checks the displayed expansion for a field destination. [Forward](Papers/symbolic_execution_formally_explained/Forward.lean) extends the comparison to arbitrary traces.

**Streaming Definition 4.2.** `Forward.push` consumes each action with a substitution on observations and a stack of translated guards. Field updates use term-indexed functional arrays. `get` retains strict conditionals, even for identical indices. Allocation uses the p. 630 clauses on each observation, initializing reads on demand instead of enumerating a class table. `exact_path` proves syntactic equality with the backward calculator, including undefinedness, on every finite trace under either policy. `generated_prefix` covers every reachable prefix, including one with code still to run. No allocation temporary from the prefix occurs in a successful result. `generated` gives the same guarantee for a complete unfolding. This preserves the undefined substitutions on the two field traces above and the printed mixed-equality bug.

**Explicit field arrays (§4.1, p. 634).** [ArrayPass](Papers/symbolic_execution_formally_explained/ArrayPass.lean) implements the separate sketch using a substitution for variables and a current array expression for every field. The caller supplies the fields declared by each class. For the allocation and copy emitted by `Generate.create`, `process` writes the fresh variable to the destination before initializing the declared cells to nil. `resume` proves that processing can pause after any generation step and continue from the saved environment with any suffix. This includes calls of arbitrary arity. The allocation and copy form a single step. `create_read` proves the displayed fresh read is nil after any prior updates for both variable and field destinations. The pass translates guards as they arrive and eliminates temporary names newest first. `arrays_eq` identifies the constructed arrays with the earlier `createField` for an initial variable receiver. `fresh_read_eq` connects reads to the allocation rule. `eliminated` covers every allocated name in any successful result.

The paper leaves array simplification open. We select the written value immediately at the same variable index, retaining strict equality conditionals for other indices. This can change the domain of substitution. In `separation`, a class-0 receiver has field 0, and the newly allocated class-1 object has only field 1. Reading back field 0 at the same receiver yields the fresh name directly. The negative nil test has a true array condition under both policies. The generated trace executes, yet the unrearranged Definition 4.2 calculation fails on the bare name inside its conditional. Thus the exact agreement for `Forward` does not extend to `ArrayPass`. `printed_fault` also runs the typed `faultTrace` through this pass with field 0 declared in class 0. The printed result holds despite failed execution. The checked result fails to evaluate on this input. Thus the printed pass cannot characterize execution in general.

**Checked execution and its domain.** [ArrayExecution](Papers/symbolic_execution_formally_explained/ArrayExecution.lean) proves both implications for every returned checked condition. For every prefix generated from an empty trace, any field lists, a consistent initial heap and sorted receivers, `ArrayPass.checked` states that if the pass returns p, execution finishes exactly when p evaluates to true. A false or undefined p therefore excludes every execution to completion. The proof evaluates each translated guard against a heap with the chosen fresh identities installed and program writes represented by the substitution. Future allocations can still change unused variables and dead cells. The array invariant covers strict reads at those future identities too. Allocation resets all concrete fields to nil in this model. The field lists govern which symbolic initializations the pass emits.

The pass can also return no condition. In `alias_failure`, variables 2 and 3 initially denote the same object. After writing a new object into field 0 through variable 3, the non-nil test through variable 2 succeeds. The two variable names differ, so the pass retains an equality conditional with the fresh name as a branch value. Elimination rejects that occurrence under both policies. This is a generated, executing, one-class trace with field 0 declared. It refutes the unrestricted implication from execution to existence of a true returned condition for this implementation of the sketch. The printed counterexample above concerns an actual returned condition.

**Checking receivers.** [ReceiverCheck](Papers/symbolic_execution_formally_explained/ReceiverCheck.lean) checks mixed stores, arbitrary classes, both conditional arms and all primitive arguments. The caller marks reference variables and fields by name. The initial state must respect those marks and be consistent. The checker derives `Sorted` at every reachable prefix for all fresh choices. Its `correct` theorem uses the checked policy and requires a successful calculation. This is a sufficient receiver check. The paper abstracts from the class declarations and typing rules on p. 628. We do not decide class membership, scalar signatures or method typing.

## Verification

Run `lake build`, `lake exe runLinter --no-build Papers.symbolic_execution_formally_explained` and `lake exe axioms --root Papers` from this directory. The proof files use Lean core and each other. PaperLib supplies the audit tools.
