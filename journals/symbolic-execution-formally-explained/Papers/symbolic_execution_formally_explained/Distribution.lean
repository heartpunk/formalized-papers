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

private theorem bind_select (g a b : Option Value) (f : Value → Option Value) :
    (select g a b).bind f = select g (a.bind f) (b.bind f) ↔
      ((select g a b).bind f ≠ none → a.bind f ≠ none ∧ b.bind f ≠ none) := by
  cases g with
  | none => exact ⟨fun _ h => (h rfl).elim, fun _ => rfl⟩
  | some v =>
    cases a with
    | none => exact ⟨fun _ h => (h rfl).elim, fun _ => rfl⟩
    | some x =>
      cases b with
      | none => simp [select]
      | some y =>
        cases hv : v.asBool <;> cases hx : f x <;> cases hy : f y <;>
          simp [select, hv, hx, hy]

/-- The distributive rewrite on p. 630 works exactly when success of the original
read implies that both branches can be dereferenced. -/
theorem read_ite_iff (s : State) (g a b : Term) (f : Nat) :
    (Term.read (.ite g a b) f).eval s = (Term.ite g (.read a f) (.read b f)).eval s ↔
      ((Term.read (.ite g a b) f).eval s ≠ none →
        (Term.read a f).eval s ≠ none ∧ (Term.read b f).eval s ≠ none) :=
  bind_select (g.eval s) (a.eval s) (b.eval s) (s.read f)

/-- Page 630 suggests distributing field access over an object-valued conditional.
With strict operations this may introduce a fault in the unselected branch. -/
theorem strict_distribution :
    let s : State := ⟨fun _ => .ref (0, 0), [(0, 0)], fun _ _ => .nil⟩
    let g := Term.bool true
    let x := Term.var 0
    Consistent s ∧
      (Term.read (.ite g x .nil) 0).eval s = some .nil ∧
      (Term.ite g (.read x 0) (.read .nil 0)).eval s = none := by
  intro s g x
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro y o h
    cases h
    exact List.mem_cons_self
  · intro o _ f p h
    contradiction

/-- Distributing equality over its left conditional operand preserves even failed tests. -/
theorem eq_ite_left (s : State) (g a b c : Term) :
    (Term.eq (.ite g a b) c).eval s =
      (Term.ite g (.eq a c) (.eq b c)).eval s := by
  simp only [Term.eval]
  cases g.eval s with
  | none => simp [select]
  | some v =>
    cases hv : v.asBool <;> cases c.eval s <;> cases a.eval s <;> cases b.eval s <;>
      simp [select, hv]

/-- The symmetric equality rewrite on p. 630. -/
theorem eq_ite_right (s : State) (g a b c : Term) :
    (Term.eq c (.ite g a b)).eval s =
      (Term.ite g (.eq c a) (.eq c b)).eval s := by
  simp only [Term.eval]
  cases g.eval s with
  | none => cases c.eval s <;> simp [select]
  | some v =>
    cases hv : v.asBool <;> cases c.eval s <;> cases a.eval s <;> cases b.eval s <;>
      simp [select, hv]

end Papers.symbolic_execution_formally_explained.Heap
