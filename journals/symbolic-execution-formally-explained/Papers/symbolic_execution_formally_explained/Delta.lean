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

public import Papers.symbolic_execution_formally_explained.Heap

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- A predicate holds when it evaluates successfully to the Boolean true. -/
@[expose] def Holds (s : State) (e : Term) : Prop :=
  e.eval s = some (.data (.bool true))

private theorem asBool_true (v : Value) : v.asBool = true ↔ v = .data (.bool true) := by
  cases v with
  | data d => cases d <;> simp [Value.asBool]
  | _ => simp [Value.asBool]

/-- Both conjuncts must evaluate successfully to true. -/
theorem holds_conj (s : State) (a b : Term) :
    Holds s (.conj a b) ↔ Holds s a ∧ Holds s b := by
  unfold Holds
  rw [Term.eval]
  cases a.eval s <;> cases b.eval s <;> simp [asBool_true]

/-- Finite conjunction in argument order, with true as the empty conjunction. -/
@[expose] def Term.allArgs : {n : Nat} → (Fin n → Term) → Term
  | 0, _ => .bool true
  | _ + 1, args => .conj (args 0) (allArgs fun i => args i.succ)

private theorem holds_allArgs (s : State) {n : Nat} (args : Fin n → Term) :
    Holds s (Term.allArgs args) ↔ ∀ i, Holds s (args i) := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    rw [Term.allArgs, holds_conj, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Section 4 assumes well-typed receivers. Every field base that evaluates successfully
denotes nil or an object. A failed evaluation is permitted here. -/
@[expose] def Receivers (s : State) : Term → Prop
  | .nil | .var _ | .bool _ => True
  | .read a _ => (∀ d, a.eval s ≠ some (.data d)) ∧ Receivers s a
  | .app _ args => ∀ i, Receivers s (args i)
  | .eq a b | .conj a b => Receivers s a ∧ Receivers s b
  | .neg b => Receivers s b
  | .ite g a b => Receivers s g ∧ Receivers s a ∧ Receivers s b

/-- Definition 4.1. Every operand must be defined. This includes the unselected
branch of a conditional, since operations are strict in this model. -/
@[expose] def Term.delta : Term → Term
  | .nil | .var _ | .bool _ => .bool true
  | .read a _ => .conj (.neg (.eq a .nil)) a.delta
  | .app _ args => allArgs fun i => (args i).delta
  | .eq a b | .conj a b => .conj a.delta b.delta
  | .neg b => b.delta
  | .ite g a b => .conj g.delta (.conj a.delta b.delta)

private theorem defined_app (p : Primitive) (u : Fin p.arity → Option Value) :
    p.apply u ≠ none ↔ ∀ i, u i ≠ none := by
  unfold Primitive.apply
  split
  · rename_i h
    exact ⟨fun _ i => Option.ne_none_iff_isSome.mpr (h i), fun _ => by simp⟩
  · rename_i h
    exact ⟨fun hn => (hn rfl).elim, fun g => (h fun i => Option.ne_none_iff_isSome.mp (g i)).elim⟩

private theorem nonNil_iff (s : State) (a : Term) :
    Holds s (.neg (.eq a .nil)) ↔ a.eval s ≠ none ∧ a.eval s ≠ some .nil := by
  simp only [Holds, Term.eval]
  cases a.eval s with
  | none => simp
  | some v => cases v <;> simp [Value.asBool]

private theorem delta_exact (s : State) (e : Term) :
    e.eval s ≠ none ↔ Receivers s e ∧ Holds s e.delta := by
  induction e with
  | nil | var | bool =>
    exact ⟨fun _ => ⟨True.intro, rfl⟩, fun _ => by simp [Term.eval]⟩
  | read a f ih =>
    rw [Term.delta, holds_conj, nonNil_iff, Receivers, Term.eval]
    cases h : a.eval s with
    | none => simp
    | some v =>
      have ha := ih.mp (by rw [h] <;> simp)
      cases v <;> simp [State.read, ha.1, ha.2]
  | app p args ih =>
    rw [Term.delta, holds_allArgs, Term.eval, defined_app, Receivers]
    exact ⟨fun h => ⟨fun i => ((ih i).mp (h i)).1, fun i => ((ih i).mp (h i)).2⟩,
      fun h i => (ih i).mpr ⟨h.1 i, h.2 i⟩⟩
  | eq a b ia ib | conj a b ia ib =>
    rw [Term.delta, holds_conj, Receivers, Term.eval, and_and_and_comm, ← ia, ← ib]
    cases a.eval s <;> cases b.eval s <;> simp
  | neg b ih =>
    rw [Term.delta, Receivers, Term.eval, ← ih]
    cases b.eval s <;> simp
  | ite g a b ig ia ib =>
    rw [Term.delta, holds_conj, holds_conj, Receivers, Term.eval, and_and_and_comm, ← ig,
      and_and_and_comm, ← ia, ← ib]
    cases g.eval s <;> cases a.eval s <;> cases b.eval s <;> simp [select]
    split <;> simp

/-- Lemma 4.3. At object-typed receivers the non-nil test characterizes safe evaluation. -/
theorem delta_iff (s : State) (e : Term) (ht : Receivers s e) :
    Holds s e.delta ↔ e.eval s ≠ none :=
  (and_iff_right ht).symm.trans (delta_exact s e).symm

/-- The forward implication needs no separate typing assumption. -/
theorem delta_of_defined (s : State) (e : Term) (h : e.eval s ≠ none) : Holds s e.delta :=
  ((delta_exact s e).mp h).2

end Papers.symbolic_execution_formally_explained.Heap
