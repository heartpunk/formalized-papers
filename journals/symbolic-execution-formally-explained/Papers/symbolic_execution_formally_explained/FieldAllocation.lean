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

public import Papers.symbolic_execution_formally_explained.AllocationExample
public import Papers.symbolic_execution_formally_explained.Functionality

/-!
Definition 4.2 and Theorem 4.5 on pp. 630–633. Variable 3 is y, variable 4 the
generated x, and fields 0 and 1 are f and g. These examples follow the two
programs in the review of PR 7 (issuecomment-7823257342).
-/

public section

namespace Papers.symbolic_execution_formally_explained.Heap.FieldAllocation

/-- The live-receiver state of AllocationExample.lean. -/
@[expose] def start : State := ⟨fun _ => .ref (0, 0), [(0, 0)], fun _ _ => .nil⟩

theorem consistent : Consistent start := live_receiver.1

private theorem refs : OneClass.RefStore start :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => by cases h⟩

/-- The test follows the creation of a fresh object and its copy to y.f. -/
@[expose] def trace (b : Term) : List Action :=
  [.alloc 4 0, .assign (.field (.var 3) 0) (.var 4), .test b]

theorem typed {b : Term} (hb : OneClass.Test b) :
    ∀ a ∈ trace b, OneClass.Typed a := by
  intro a h
  simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact .alloc _
  · exact .store (.var _) (.var _)
  · exact .test hb

/-- After y.f := new C, take the negative branch of y.f = nil. -/
@[expose] def fieldTest : Term := .neg (.eq (.read (.var 3) 0) .nil)

/-- The same assignment, followed by the positive branch of y.f.g = nil. -/
@[expose] def nestedTest : Term := .eq (.read (.read (.var 3) 0) 1) .nil

private theorem sorted {b : Term} (hb : OneClass.Test b) : Sorted start (trace b) :=
  OneClass.sorted consistent refs (typed hb)

/-- Both guards are statically typed. Both programs execute, yet neither trace
admits the unrearranged allocation substitution, even under the checked policy. -/
theorem no_path (m : Policy) {b : Term} (test : b = fieldTest ∨ b = nestedTest) :
    (∀ a ∈ trace b, OneClass.Typed a) ∧ Sorted start (trace b) ∧
    Finishes start (trace b) ∧ ¬ ∃ p, Path m (trace b) p := by
  have ok : OneClass.Test b := by
    rcases test with rfl | rfl
    · exact .neg (.eq (.read (.var _)) .nil)
    · exact .eq (.read (.read (.var _))) .nil
  refine ⟨typed ok, sorted ok, ?_, ?_⟩
  · refine .cons (.alloc 4 0 1 (by decide))
      (.cons (.assign (.field (o := (0, 0)) rfl rfl)) (.cons (.test ?_) (.done _)))
    rcases test with rfl | rfl
    · simp [Holds, fieldTest, Term.eval, State.alloc, State.setField, State.read, start,
        Value.asBool]
    · simp [Holds, nestedTest, Term.eval, State.alloc, State.setField, State.read, start]
  · intro path
    obtain ⟨p, hp, normal⟩ := (alloc_path_iff m _ 4 0).mp path
    cases hp with
    | assign _ _ tail =>
      cases tail with
      | test _ last =>
        cases last
        rcases test with rfl | rfl <;>
          simp [fieldTest, nestedTest, Term.subst, Normal] at normal

/-- The fresh name and the guards come from the actual branch rules on p. 629. -/
theorem generated :
    Emits (fun _ => none) (trace fieldTest)
      (.create (.field (.var 3) 0) 0
        (.branch (.eq (.read (.var 3) 0) .nil) .done .done .done), []) ∧
    Emits (fun _ => none) (trace nestedTest)
      (.create (.field (.var 3) 0) 0 (.branch nestedTest .done .done .done), []) := by
  constructor
  · refine .step (.create (x := 4) ?_) (.step .no .done)
    simp [reserved, Code.names, Location.term, Term.names]
  · refine .step (.create (x := 4) ?_) (.step .yes .done)
    simp [reserved, Code.names, Location.term, Term.names, nestedTest]

/-- The two prefixes also occur with distinct nonempty arms, before the
selected assignment. Theorem 4.5 applies to prefixes as well (p. 633). -/
theorem prefixes :
    let yes := Code.assign (.var 2) .nil .done
    let no := Code.assign (.var 3) .nil .done
    let program := fun b => Code.create (.field (.var 3) 0) 0 (.branch b yes no .done)
    Star (Generate (fun _ => none))
      (program (.eq (.read (.var 3) 0) .nil), []) (no, trace fieldTest) ∧
    Star (Generate (fun _ => none)) (program nestedTest, []) (yes, trace nestedTest) := by
  intro yes no program
  constructor
  · refine .tail (.tail (.refl _) (.create (x := 4) ?_)) .no
    simp [yes, no, reserved, Code.names, Location.term, Term.names]
  · refine .tail (.tail (.refl _) (.create (x := 4) ?_)) .yes
    simp [yes, no, reserved, Code.names, Location.term, Term.names, nestedTest]

/-- In the shallow case p. 630 distributes equality. This exposes x directly
to the mixed comparison rule. Both policies yield a true initial condition. -/
theorem distributed_equality (m : Policy) :
    let guard := Term.eq (.var 3) (.var 3)
    let old := Term.read (.var 3) 0
    let ctx := fun t : Term => Term.conj (.conj (.bool true) (.neg t))
      (.conj old.delta (Term.var 4).delta)
    let before := ctx (.eq (.ite guard (.var 4) old) .nil)
    let after := ctx (.ite guard (.eq (.var 4) .nil) (.eq old .nil))
    Path m (trace fieldTest).tail before ∧
      ∃ r, NewSub m 4 after r ∧ Holds start r := by
  intro guard old ctx before after
  refine ⟨.assign _ _ (.test fieldTest .done), _, .conj
    (.conj (.bool true) (.neg (.ite (.eq (.var (by decide)) (.var (by decide)))
      (.left .nil) (.eq (.read 0 (.var (by decide))) .nil))))
    (.conj (.conj (.neg (.eq (.var (by decide)) .nil)) (.bool true)) (.bool true)), ?_⟩
  cases m <;>
    simp [Holds, Policy.different, Term.eval, start, State.read, Value.asBool, select]

/-- Context for the left operand of the nested equality, including the
definedness checks contributed by the assignment. -/
@[expose] def condition (lhs : Term) : Term :=
  .conj (.conj (.bool true) (.eq lhs .nil))
    (.conj (Term.read (.var 3) 0).delta (Term.var 4).delta)

/-- Distribute exactly the outer read as proposed on p. 630. The original
suffix holds after allocation. Distribution faults on the unused old y.f.g.
The substitution now exists but produces an undefined initial condition. -/
theorem distributed_failure (m : Policy) :
    let guard := Term.eq (.var 3) (.var 3)
    let old := Term.read (.var 3) 0
    let before := condition (.read (.ite guard (.var 4) old) 1)
    let after := condition (.ite guard (.read (.var 4) 1) (.read old 1))
    let allocated := start.alloc 4 (0, 1)
    Path m (trace nestedTest).tail before ∧ Holds allocated before ∧
    after.eval allocated = none ∧
    ∃ r, NewSub m 4 after r ∧ r.eval start = none ∧
      Finishes start (trace nestedTest) ∧ ¬ Holds start r := by
  intro guard old before after allocated
  refine ⟨.assign _ _ (.test nestedTest .done), ?_, rfl, ?_⟩
  · simp [allocated, before, guard, old, condition, Holds, Term.eval, State.alloc, State.read,
      start, Value.asBool, Term.delta, select]
  refine ⟨_, .conj (.conj (.bool true) (.eq (.ite
    (.eq (.var (by decide)) (.var (by decide))) (.here 1)
    (.read 1 (.read 0 (.var (by decide))))) .nil))
    (.conj (.conj (.neg (.eq (.var (by decide)) .nil)) (.bool true)) (.bool true)),
    rfl, (no_path m (.inr rfl)).2.2.1, ?_⟩
  intro h
  cases h

/-- Local experiment with the omitted test guard in Definition 4.2. The printed
allocation policy rejects this strengthened variant of faultTrace on emptyHeap. -/
theorem guard_blocks_fault :
    let b := Term.neg (.eq (.var 2) (.read (.var 3) 0))
    ∃ r, Path .printed [.alloc 4 0, .assign (.var 2) (.var 4), .test (.conj b b.delta)] r ∧
      ¬ Holds emptyHeap r := by
  intro b
  refine ⟨_, .alloc 0 (.assign _ _ (.test _ .done))
    (.conj (.conj (.bool true) (.conj (.neg (.left (.read 0 (.var (by decide)))))
      (.conj (.bool true) (.conj (.neg (.eq (.var (by decide)) .nil)) (.bool true)))))
      (.conj (.bool true) (.bool true))), ?_⟩
  simp [Holds, Term.eval, Value.asBool, emptyHeap, Policy.different]

/-- A boundary of the Lean typing hypothesis, outside the article's typed
programs. A scalar receiver is non-nil but cannot be dereferenced. -/
theorem scalar_receiver (m : Policy) :
    let s : State := ⟨fun _ => .data (.num 0), [], fun _ _ => .nil⟩
    let actions := [Action.assign (.field (.var 3) 0) .nil]
    Consistent s ∧ ¬ Sorted s actions ∧ ¬ Finishes s actions ∧
      ∃ p, Path m actions p ∧ Holds s p := by
  intro s actions
  refine ⟨⟨fun _ _ h => (by cases h), fun _ h => by cases h⟩, ?_, ?_,
    _, .assign _ _ .done, ?_⟩
  · intro h
    exact h.1.1.1 (.num 0) rfl
  · intro h
    unfold actions at h
    cases h with
    | cons step _ =>
      cases step with
      | assign a =>
        cases a with
        | field he _ => cases he
  · simp [Holds, Term.subst, Location.term, Term.delta, Term.eval, Value.asBool, s]

end Papers.symbolic_execution_formally_explained.Heap.FieldAllocation
