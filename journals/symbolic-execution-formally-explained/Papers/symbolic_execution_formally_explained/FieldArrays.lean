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

public import Papers.symbolic_execution_formally_explained.Allocation
public import Papers.symbolic_execution_formally_explained.Arrays

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- Section 4.1. A field denotes one array indexed by object identity. -/
@[expose] def State.arrayAt (s : State) (f : Nat) (o : Obj) : Value :=
  s.fields o f

/-- A(e.f) reads the array f at the object denoted by e. -/
theorem read_as_array (s : State) (e : Term) (f : Nat) (o : Obj)
    (h : e.eval s = some (.ref o)) :
    (Term.read e f).eval s = some (s.arrayAt f o) := by
  rw [Term.eval, h]
  rfl

/-- A heap write updates just the array of the assigned field.
The index and value here are the already evaluated operands of the assignment. -/
theorem field_write (s : State) (o : Obj) (f : Nat) (v : Value) (g : Nat) :
    let a : Arrays.ArrayExpr Nat Obj Value := .var g
    (s.setField o f v).arrayAt g =
      (if g = f then a.write o v else a).eval s.arrayAt id id := by
  intro a
  funext p
  by_cases hf : g = f <;>
    simp [hf, State.arrayAt, State.setField, Arrays.ArrayExpr.eval, a, eq_comm (a := p)]

/-- Initializing each field to nil amounts to one functional write per field array. -/
theorem field_initialize (s : State) (x : Nat) (o : Obj) (f : Nat) :
    (s.alloc x o).arrayAt f =
      ((Arrays.ArrayExpr.var f).write o Value.nil).eval s.arrayAt id id := by
  funext p
  simp [State.arrayAt, State.alloc, Arrays.ArrayExpr.eval, eq_comm (a := p)]

/-- At the fresh index every field reads nil. Old objects retain their entries. -/
theorem fresh_field (s : State) (x : Nat) (o : Obj) (ho : o ∉ s.live) (f : Nat) :
    (Term.read (.var x) f).eval (s.alloc x o) = some .nil ∧
      ∀ p ∈ s.live, (s.alloc x o).arrayAt f p = s.arrayAt f p := by
  constructor
  · simp [Term.eval, State.alloc, State.read]
  · intro p hp
    have h : p ≠ o := fun e => ho (e ▸ hp)
    simp [State.arrayAt, State.alloc, h]

end Papers.symbolic_execution_formally_explained.Heap
