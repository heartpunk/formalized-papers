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

public import Papers.symbolic_execution_formally_explained.Traces

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- Syntactic domain of the object-creation substitution on p. 630. Each occurrence
of x must be the immediate receiver of a field read or a direct operand of equality.
This tests the expression as given. Rewriting conditionals into this form is separate. -/
@[expose] def Normal (x : Nat) : Term → Prop
  | .nil | .bool _ => True
  | .var y => y ≠ x
  | .read a _ => a = .var x ∨ Normal x a
  | .app _ args => ∀ i, Normal x (args i)
  | .eq a b => (a = .var x ∨ Normal x a) ∧ (b = .var x ∨ Normal x b)
  | .neg b => Normal x b
  | .conj a b => Normal x a ∧ Normal x b
  | .ite g a b => Normal x g ∧ Normal x a ∧ Normal x b

variable {m : Policy} {x : Nat} {t r u : Term} {ρ : List Action}

/-- Every derivation respects the restriction on occurrences of x. -/
theorem NewSub.normal (d : NewSub m x t r) : Normal x t := by
  induction d with
  | nil | bool => trivial
  | var h => exact h
  | here => exact .inl rfl
  | read _ _ ih => exact .inr ih
  | same => exact ⟨.inl rfl, .inl rfl⟩
  | left _ ih => exact ⟨.inl rfl, .inr ih⟩
  | right _ ih => exact ⟨.inr ih, .inl rfl⟩
  | eq _ _ ia ib => exact ⟨.inr ia, .inr ib⟩
  | neg _ ih => exact ih
  | conj _ _ ia ib => exact ⟨ia, ib⟩
  | ite _ _ _ ig ia ib => exact ⟨ig, ia, ib⟩
  | app _ _ ih => exact ih

/-- There is no substitution clause for the bare variable x. -/
theorem NewSub.no_self (d : NewSub m x (.var x) r) : False :=
  d.normal rfl

private theorem arguments {n : Nat} {R : Fin n → Term → Prop}
    (h : ∀ i, ∃ v, R i v) : ∃ f : Fin n → Term, ∀ i, R i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := h 0
    obtain ⟨f, hf⟩ := ih (R := fun i => R i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases (motive := fun _ => Term) v f, fun i =>
      Fin.cases hv (fun j => hf j) i⟩

/-- Both policies are defined on exactly the same syntax. The cases for mixed
equalities require that substitution be defined on the other operand too. -/
theorem normal_iff (m : Policy) (x : Nat) (t : Term) :
    Normal x t ↔ ∃ r, NewSub m x t r := by
  refine ⟨?_, fun ⟨_, d⟩ => d.normal⟩
  intro h
  induction t with
  | nil => exact ⟨_, .nil⟩
  | bool b => exact ⟨_, .bool b⟩
  | var y => exact ⟨_, .var h⟩
  | read a f ih =>
    rcases h with rfl | ha
    · exact ⟨_, .here f⟩
    · obtain ⟨_, d⟩ := ih ha
      exact ⟨_, .read f d⟩
  | app p args ih =>
    obtain ⟨_, d⟩ := arguments (R := fun i => NewSub m x (args i)) (fun i => ih i (h i))
    exact ⟨_, .app p d⟩
  | eq a b ia ib =>
    rcases h with ⟨rfl | ha, rfl | hb⟩
    · exact ⟨_, .same⟩
    · obtain ⟨_, d⟩ := ib hb
      exact ⟨_, .left d⟩
    · obtain ⟨_, d⟩ := ia ha
      exact ⟨_, .right d⟩
    · obtain ⟨_, da⟩ := ia ha
      obtain ⟨_, db⟩ := ib hb
      exact ⟨_, .eq da db⟩
  | neg b ih =>
    obtain ⟨_, d⟩ := ih h
    exact ⟨_, .neg d⟩
  | conj a b ia ib =>
    obtain ⟨_, da⟩ := ia h.1
    obtain ⟨_, db⟩ := ib h.2
    exact ⟨_, .conj da db⟩
  | ite g a b ig ia ib =>
    obtain ⟨_, dg⟩ := ig h.1
    obtain ⟨_, da⟩ := ia h.2.1
    obtain ⟨_, db⟩ := ib h.2.2
    exact ⟨_, .ite dg da db⟩

/-- For a fixed policy, object-creation substitution has at most one result.
The special read and equality clauses cannot overlap their recursive counterparts. -/
theorem NewSub.functional (d : NewSub m x t r) (e : NewSub m x t u) : r = u := by
  induction d generalizing u with
  | nil | bool | var => cases e; rfl
  | here =>
    cases e with
    | here => rfl
    | read _ bad => exact bad.no_self.elim
  | read _ h ih =>
    cases e with
    | here => exact h.no_self.elim
    | read _ ha => rw [ih ha]
  | same =>
    cases e with
    | same => rfl
    | left bad | right bad | eq bad _ => exact bad.no_self.elim
  | left h ih =>
    cases e with
    | same | right => exact h.no_self.elim
    | eq bad _ => exact bad.no_self.elim
    | left ha => rw [ih ha]
  | right h ih =>
    cases e with
    | same | left => exact h.no_self.elim
    | eq _ bad => exact bad.no_self.elim
    | right ha => rw [ih ha]
  | eq ha hb ia ib =>
    cases e with
    | same | left => exact ha.no_self.elim
    | right => exact hb.no_self.elim
    | eq a b => rw [ia a, ib b]
  | neg _ ih =>
    cases e with
    | neg h => rw [ih h]
  | conj _ _ ia ib =>
    cases e with
    | conj a b => rw [ia a, ib b]
  | ite _ _ _ ig ia ib =>
    cases e with
    | ite g a b => rw [ig g, ia a, ib b]
  | app p _ ih =>
    cases e with
    | app _ h => exact congrArg (Term.app p) (funext fun i => ih i (h i))

/-- The graph of Definition 4.2 determines a unique formula whenever it is defined. -/
theorem Path.functional (d : Path m ρ r) (e : Path m ρ u) : r = u := by
  induction d generalizing u with
  | done => cases e; rfl
  | test _ _ ih =>
    cases e with
    | test _ h => rw [ih h]
  | assign _ _ _ ih =>
    cases e with
    | assign _ _ h => rw [ih h]
  | alloc _ _ sub ih =>
    cases e with
    | alloc _ h other =>
      cases ih h
      exact sub.functional other

/-- At an allocation the only extra syntactic check is on the path of the suffix. -/
theorem alloc_path_iff (m : Policy) (ρ : List Action) (x c : Nat) :
    (∃ r, Path m (.alloc x c :: ρ) r) ↔ ∃ p, Path m ρ p ∧ Normal x p := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | alloc _ tail sub => exact ⟨_, tail, sub.normal⟩
  · rintro ⟨p, tail, ok⟩
    obtain ⟨_, sub⟩ := (normal_iff m x p).mp ok
    exact ⟨_, .alloc c tail sub⟩

end Papers.symbolic_execution_formally_explained.Heap
