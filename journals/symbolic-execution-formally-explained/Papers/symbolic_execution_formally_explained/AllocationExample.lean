module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Generation
public import Papers.symbolic_execution_formally_explained.Traces

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- A consistent starting state. All variables are of the same reference type, initially nil.
Field zero of this class has the same reference type. -/
@[expose] def emptyHeap : State := ⟨fun _ => .nil, [], fun _ _ => .nil⟩

theorem empty_consistent : Consistent emptyHeap :=
  ⟨fun _ _ h => (by cases h), fun _ h => by cases h⟩

namespace OneClass

/-- Static certificate for the reference fragment of §4. There is one class, numbered
zero. Every variable and the single field, also numbered zero, have that class type. -/
inductive Reference : Term → Prop where
  | nil : Reference .nil
  | var (x : Nat) : Reference (.var x)
  | read {a} : Reference a → Reference (.read a 0)

/-- Equality of two references is a Boolean expression, as is its negation. -/
inductive Test : Term → Prop where
  | eq {a b} : Reference a → Reference b → Test (.eq a b)
  | neg {a} : Test a → Test (.neg a)

/-- A sufficient typing derivation for actions in the one-class fragment. -/
inductive Typed : Action → Prop where
  | assign {x e} : Reference e → Typed (.assign (.var x) e)
  | alloc (x : Nat) : Typed (.alloc x 0)
  | test {b} : Test b → Typed (.test b)

/-- The problematic trace is well typed independently of the run-time state. -/
theorem fault_typed : ∀ a ∈ faultTrace, Typed a := by
  intro a ha
  simp only [faultTrace, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact .alloc _
  · exact .assign (.var _)
  · exact .test (.neg (.eq (.var _) (.read (.var _))))

/-- The same trace occurs before executing either arm of a choice with nonempty arms.
Both fresh-name and typing conditions are independent of any optimization. -/
theorem fault_prefix :
    Star (Generate (fun _ => none))
      (.create (.var 2) 0
        (.branch (.eq (.var 2) (.read (.var 3) 0)) (.assign (.var 2) .nil .done)
          (.assign (.var 3) .nil .done) .done), [])
      (.assign (.var 3) .nil .done, faultTrace) := by
  refine .tail (.tail (.refl _) (.create (x := 4) ?_)) .no
  simp [reserved, Code.names, Location.term, Term.names]

end OneClass

/-- The generated trace uses only a fresh allocation, a reference copy and a Boolean
comparison of references. In particular, nil is a legal input to this program. -/
theorem fault_sorted : Sorted emptyHeap faultTrace := by
  refine ⟨trivial, fun s h => ?_⟩
  cases h
  refine ⟨⟨trivial, trivial⟩, fun t step => ?_⟩
  cases step with
  | assign a =>
    cases a with
    | var he =>
      cases Option.some.inj he
      refine ⟨⟨trivial, ⟨?_, trivial⟩⟩, fun _ _ => trivial⟩
      intro d hd
      cases hd

/-- The residual condition for the generated trace. The comparison operand that
matters here is the field access on variable 3. -/
@[expose] def faultCondition (m : Policy) : Term :=
  .conj (.conj (.bool true) (.neg (m.different (.read (.var 3) 0))))
    (.conj (.bool true) (.bool true))

/-- The source's syntactic domain condition on allocation is satisfied in both cases.
There is no conditional expression to normalize. -/
theorem fault_path (m : Policy) : Path m faultTrace (faultCondition m) := by
  refine .alloc 0 (.assign (.var 2) (.var 4)
    (.test (.neg (.eq (.var 2) (.read (.var 3) 0))) .done)) ?_
  exact .conj (.conj (.bool true) (.neg (.left (.read 0 (.var (by decide))))))
    (.conj (.bool true) (.bool true))

/-- No choice of new identity can make the dereference of variable 3 succeed. -/
theorem fault_blocked : ¬ Finishes emptyHeap faultTrace := by
  intro run
  cases run with
  | cons alloc rest =>
    cases alloc
    cases rest with
    | cons act tail =>
      cases act with
      | assign a =>
        cases a with
        | var he =>
          cases Option.some.inj he
          cases tail with
          | cons test _ =>
            cases test with
            | test ok => cases ok

/-- Theorem 4.5, reverse implication under the literal p. 630 equality rule.
The printed condition is true, but no concrete execution reaches the empty trace.
This is the very trace emitted by `faultTrace_generated`. -/
theorem allocation_counterexample :
    Consistent emptyHeap ∧ (∀ a ∈ faultTrace, OneClass.Typed a) ∧ Sorted emptyHeap faultTrace ∧
    Path .printed faultTrace (faultCondition .printed) ∧
    Holds emptyHeap (faultCondition .printed) ∧
    ¬ ∃ s', Star Step (emptyHeap, faultTrace) (s', []) :=
  ⟨empty_consistent, OneClass.fault_typed, fault_sorted, fault_path _, rfl,
    fun h => fault_blocked (finishes_iff.mpr h)⟩

/-- The well-typed trace fails precisely the definedness check needed to apply the
allocation lemma. It supplies no counterexample to Lemma 4.4 itself. -/
theorem missing_premise : ¬ DefinedAfterNew .printed emptyHeap faultTrace := by
  intro h
  have he := (printed_of_defined (fault_path _) empty_consistent fault_sorted h).mpr rfl
  exact fault_blocked (finishes_iff.mpr he)

/-- Retaining the operand rejects the same trace, without changing the concrete machine. -/
theorem checked_rejects : ¬ Holds emptyHeap (faultCondition .checked) :=
  fun h => fault_blocked (execution_of_path (fault_path _) empty_consistent fault_sorted h)

/-- When the tested field is readable, the same program can execute. -/
theorem live_receiver :
    let s : State := ⟨fun _ => .ref (0, 0), [(0, 0)], fun _ _ => .nil⟩
    Consistent s ∧ Finishes s faultTrace ∧ Holds s (faultCondition .checked) := by
  intro s
  have hs : Consistent s := by
    constructor
    · intro x o h
      cases h
      exact List.mem_cons_self
    · intro o _ f p h
      cases h
  have run : Finishes s faultTrace := by
    refine .cons (.alloc 4 0 1 (by simp [s])) (.cons (.assign (.var rfl))
      (.cons (.test ?_) (.done _)))
    simp [Holds, Term.eval, State.alloc, State.setVar, State.read, s, Value.asBool]
  exact ⟨hs, run, path_of_execution (fault_path _) hs run⟩

/-- Exact local boundary of the printed simplification. Discarding an operand in
the mixed comparison is sound precisely when that operand evaluates successfully. -/
theorem discard_iff {s : State} {x : Nat} {o : Obj} {a u : Term}
    (hs : Consistent s) (ho : o ∉ s.live) (d : NewSub .printed x a u) :
    (Term.eq (.var x) a).eval (s.alloc x o) = (Term.bool false).eval s ↔
      a.eval (s.alloc x o) ≠ none := by
  constructor
  · intro eq bad
    simp [Term.eval, bad] at eq
  · intro h
    have ok : (Term.eq (.var x) a).eval (s.alloc x o) ≠ none := by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
      simp [Term.eval, hv]
    exact (eval_new hs ho (.left d) (.inl ok)).symm

end Papers.symbolic_execution_formally_explained.Heap
