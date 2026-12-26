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
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Functionality

/-! # Computing Definition 4.2 without silently normalizing strict conditionals -/

public section

namespace Papers.symbolic_execution_formally_explained.Heap

private def bare (x : Nat) (t : Term) : Decidable (t = .var x) := by
  cases t with
  | var y =>
    exact if h : y = x then isTrue (by rw [h]) else isFalse (fun e => h (Term.var.inj e))
  | _ => exact isFalse nofun

private def domain (x : Nat) (t : Term) : Decidable (Normal x t) :=
  match t with
  | .nil | .bool _ => isTrue trivial
  | .var y => inferInstanceAs (Decidable (y ≠ x))
  | .read a _ =>
    letI := bare x a
    letI := domain x a
    inferInstanceAs (Decidable (a = .var x ∨ Normal x a))
  | .app _ args =>
    letI : ∀ i, Decidable (Normal x (args i)) := fun i => domain x (args i)
    inferInstanceAs (Decidable (∀ i, Normal x (args i)))
  | .eq a b =>
    letI := bare x a
    letI := bare x b
    letI := domain x a
    letI := domain x b
    inferInstanceAs (Decidable ((a = .var x ∨ Normal x a) ∧ (b = .var x ∨ Normal x b)))
  | .neg a => domain x a
  | .conj a b =>
    letI := domain x a
    letI := domain x b
    inferInstanceAs (Decidable (Normal x a ∧ Normal x b))
  | .ite g a b =>
    letI := domain x g
    letI := domain x a
    letI := domain x b
    inferInstanceAs (Decidable (Normal x g ∧ Normal x a ∧ Normal x b))

private def residual (m : Policy) (x : Nat) : Term → Term
  | .nil => .nil
  | .bool b => .bool b
  | .var y => .var y
  | .read a f =>
    letI := bare x a
    if a = .var x then .nil else .read (residual m x a) f
  | .app p args => .app p fun i => residual m x (args i)
  | .eq a b =>
    letI := bare x a
    letI := bare x b
    if a = .var x then
      if b = .var x then .bool true else m.different (residual m x b)
    else if b = .var x then m.different (residual m x a)
    else .eq (residual m x a) (residual m x b)
  | .neg a => .neg (residual m x a)
  | .conj a b => .conj (residual m x a) (residual m x b)
  | .ite g a b => .ite (residual m x g) (residual m x a) (residual m x b)

variable {m : Policy} {x : Nat} {t r : Term} {ρ : List Action}

private theorem other (h : NewSub m x t r) : t ≠ .var x := by
  rintro rfl
  exact h.no_self

private theorem result (h : NewSub m x t r) : residual m x t = r := by
  induction h with
  | nil | var | bool => rfl
  | here | same => simp [residual]
  | read _ h ih | left h ih | right h ih => simp [residual, other h, ih]
  | eq a b ia ib => simp [residual, other a, other b, ia, ib]
  | neg _ ih => rw [residual, ih]
  | conj _ _ ia ib => rw [residual, ia, ib]
  | ite _ _ _ ig ia ib => rw [residual, ig, ia, ib]
  | app _ _ ih => rw [residual, funext ih]

/-- The p. 630 substitution. Even discarded operands must be in its domain. -/
def substituteNew (m : Policy) (x : Nat) (t : Term) : Option Term :=
  letI := domain x t
  if Normal x t then some (residual m x t) else none

theorem substituteNew_iff : substituteNew m x t = some r ↔ NewSub m x t r := by
  unfold substituteNew
  split
  · rename_i h
    obtain ⟨u, hu⟩ := (normal_iff m x t).mp h
    rw [result hu, Option.some.injEq]
    exact ⟨fun e => e ▸ hu, fun d => hu.functional d⟩
  · rename_i h
    exact iff_of_false nofun fun d => h d.normal

/-- Work backwards through all actions, returning none on an undefined substitution. -/
@[expose] def calculate (m : Policy) : List Action → Option Term
  | [] => some (.bool true)
  | .test b :: rest => (calculate m rest).map fun p => .conj p b
  | .assign h e :: rest => (calculate m rest).map fun p =>
    .conj (p.subst h e) (.conj h.term.delta e.delta)
  | .alloc y _ :: rest => (calculate m rest).bind (substituteNew m y)

/-- Exact graph of the calculator on every trace and for either policy. -/
theorem calculate_iff : calculate m ρ = some r ↔ Path m ρ r := by
  constructor
  · induction ρ generalizing r with
    | nil =>
      simp only [calculate, Option.some.injEq]
      rintro rfl
      exact .done
    | cons a ρ ih =>
      cases a with
      | test b =>
        simp only [calculate, Option.map_eq_some_iff]
        rintro ⟨p, hp, rfl⟩
        exact .test b (ih hp)
      | assign h e =>
        simp only [calculate, Option.map_eq_some_iff]
        rintro ⟨p, hp, rfl⟩
        exact .assign h e (ih hp)
      | alloc y c =>
        simp only [calculate, Option.bind_eq_some_iff]
        rintro ⟨p, hp, hr⟩
        exact .alloc c (ih hp) (substituteNew_iff.mp hr)
  · intro h
    induction h with
    | done => rfl
    | test _ _ ih | assign _ _ _ ih => simp only [calculate, ih, Option.map_some]
    | alloc _ _ d ih => simpa only [calculate, ih, Option.bind_some] using substituteNew_iff.mpr d

/-- A defined checked calculation decides the execution criterion in Theorem 4.5. -/
theorem calculated_checked {s : State} (hs : Consistent s) (typing : Sorted s ρ)
    (h : calculate .checked ρ = some r) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s r :=
  checked_iff (calculate_iff.mp h) hs typing

/-- Undefinedness is detected exactly, with no fallback truth value. -/
theorem calculate_none : calculate m ρ = none ↔ ¬ ∃ p, Path m ρ p := by
  simp only [← calculate_iff]
  cases calculate m ρ <;> simp

end Papers.symbolic_execution_formally_explained.Heap
