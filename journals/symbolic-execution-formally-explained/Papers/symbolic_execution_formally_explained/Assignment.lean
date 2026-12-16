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

/-- Section 4. Compute the pre-state expression for a term following an assignment.
At a read of the field being written, compare the substituted receiver to the original
target receiver. Both the target receiver and the right-hand side use the old heap. -/
@[expose] def Term.subst (t : Term) (h : Location) (e : Term) : Term :=
  match t with
  | .nil => .nil
  | .bool b => .bool b
  | .var y =>
    match h with
    | .var x => if y = x then e else .var y
    | .field _ _ => .var y
  | .read b g =>
    let a := b.subst h e
    match h with
    | .var _ => .read a g
    | .field c f => if g = f then .ite (.eq a c) e (.read a g) else .read a g
  | .app op args => .app op fun i => (args i).subst h e
  | .eq a b => .eq (a.subst h e) (b.subst h e)
  | .neg a => .neg (a.subst h e)
  | .conj a b => .conj (a.subst h e) (b.subst h e)
  | .ite g a b => .ite (g.subst h e) (a.subst h e) (b.subst h e)

variable {s s' : State} {h : Location} {e : Term}

/-- The conditions in the concrete assignment rule are necessary and sufficient for a step. -/
theorem assign_iff (s : State) (h : Location) (e : Term) :
    (∃ s', Assign s h e s') ↔ h.term.eval s ≠ none ∧ e.eval s ≠ none := by
  constructor
  · rintro ⟨_, step⟩
    cases step with
    | var he => exact ⟨by simp [Location.term, Term.eval], by simp [he]⟩
    | field ha he => simp [Location.term, Term.eval, ha, State.read, he]
  · rintro ⟨hh, he⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp he
    cases h with
    | var x => exact ⟨_, .var hv⟩
    | field a f =>
      cases ha : a.eval s with
      | none => simp [Location.term, Term.eval, ha] at hh
      | some w =>
        cases w with
        | ref o => exact ⟨_, .field ha hv⟩
        | _ => simp [Location.term, Term.eval, ha, State.read] at hh

/-- Assignment can only store references to already allocated objects. -/
theorem assign_consistent (step : Assign s h e s') (hs : Consistent s) : Consistent s' := by
  cases step with
  | @var x _ v he =>
    refine ⟨fun y => ?_, hs.2⟩
    change Valid s (if y = x then v else s.vars y)
    split
    · exact eval_valid hs e he
    · exact hs.1 y
  | @field a f _ o v _ he =>
    refine ⟨hs.1, fun p hp g => ?_⟩
    change Valid s (if p = o ∧ g = f then v else s.fields p g)
    split
    · exact eval_valid hs e he
    · exact hs.2 p hp g

/-- Lemma 4.4 for assignment to a variable or field. Under the rule's definedness
premises, substitution also preserves failure of the subsequent expression. -/
theorem eval_subst (step : Assign s h e s') (t : Term) :
    (t.subst h e).eval s = t.eval s' := by
  induction t with
  | nil | bool => rfl
  | var y =>
    cases step with
    | @var x _ v he =>
      by_cases eq : y = x <;> simp [Term.subst, Term.eval, State.setVar, eq, he]
    | field => rfl
  | app op args ih =>
    simp only [Term.subst, Term.eval]
    exact congrArg op.apply (funext ih)
  | eq a b i j | conj a b i j => simp only [Term.subst, Term.eval, i, j]
  | neg b i => simp only [Term.subst, Term.eval, i]
  | ite g a b k i j => simp only [Term.subst, Term.eval, k, i, j]
  | read a g ih =>
    cases step with
    | var =>
      simp only [Term.subst, Term.eval, ih]
      rfl
    | @field c f _ o v hc he =>
      by_cases fg : g = f
      · subst g
        simp only [Term.subst, ↓reduceIte, Term.eval, ih, hc, he]
        cases a.eval (s.setField o f v) with
        | none => rfl
        | some w =>
          cases w with
          | nil | data => rfl
          | ref p =>
            by_cases eq : p = o
            · subst p
              simp [State.read, State.setField, select, Value.asBool]
            · simp [State.read, State.setField, eq, select, Value.asBool]
      · simp only [Term.subst, ite_eq_right fg, Term.eval, ih]
        cases a.eval (s.setField o f v) with
        | none => rfl
        | some w => cases w <;> simp [State.read, State.setField, fg]

/-- The old value of every field is nil. Names 0 and 1 alias the same object.
After writing 0.f := 0, both reads in 1.f.f alias the written field. -/
theorem nested_alias :
    let s : State := ⟨fun _ => .ref (0, 0), [(0, 0)], fun _ _ => .nil⟩
    let t : Term := .read (.read (.var 1) 0) 0
    Consistent s ∧ t.eval s = none ∧
      (t.subst (.field (.var 0) 0) (.var 0)).eval s = some (.ref (0, 0)) := by
  intro s t
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · intro x o h
    cases h
    exact List.mem_cons_self
  · intro o _ f p h
    contradiction
  · have step : Assign s (.field (.var 0) 0) (.var 0) (s.setField (0, 0) 0 (.ref (0, 0))) :=
      .field rfl rfl
    rw [eval_subst step]
    rfl

end Papers.symbolic_execution_formally_explained.Heap
