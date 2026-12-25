module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted adaptation checks the termination
convention and extensions. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Arrays

/-! # The value-level predicate in §3 versus §7, p. 13

The update witnesses come from the review for @jtheory
(https://github.com/heartpunk/formalized-papers/pull/6#issuecomment-7823975539).
The read argument uses a literal and the printed bound, without replacing it by membership.
-/

public section

namespace Papers.arxiv_2606_21698.Arrays

/-- A partial integer-valued function on the naturals, with no density assumption. -/
abbrev ArrayMap := Nat → Option Int

/-- The two summands of the value domain in §7. -/
abbrev Value := Int ⊕ ArrayMap

/-- The graph of finite cardinality. This does not manufacture an integer for infinite maps. -/
@[expose] def Size (a : ArrayMap) (n : Nat) : Prop :=
  ∃ xs : List Nat, xs.Nodup ∧ xs.length = n ∧ ∀ i, i ∈ xs ↔ (a i).isSome = true

/-- The printed lookup is partial. A negative index is outside the domain. -/
@[expose] def lookup (a : ArrayMap) (i : Int) : Option Int :=
  if 0 ≤ i then a i.toNat else none

/-- Functional update for any natural index, as in ε, before checking δ. -/
@[expose] def updateAt (a : ArrayMap) (i : Nat) (z : Int) : ArrayMap :=
  fun j => if j = i then some z else a j

/-- A singleton can miss an in-bounds index and contain an out-of-bounds one. -/
theorem sparse :
    ∃ a : ArrayMap, Size a 1 ∧ (0 : Nat) < 1 ∧ lookup a 0 = none ∧
      ¬ (1 : Nat) < 1 ∧ lookup a 1 = some 7 := by
  let a : ArrayMap := fun i => if i = 1 then some 7 else none
  refine ⟨a, ⟨[1], by simp, rfl, ?_⟩, by decide, rfl, by decide, rfl⟩
  intro i
  by_cases h : i = 1 <;> simp [a, h]

/-- Clause (i) for the integer constants. -/
@[expose] def Constants (δ : Value → Bool) : Prop := ∀ z, δ (.inl z) = true

/-- Clause (ii) on literal indices, retaining δ on the argument.
A total interpretation of lookup is supplied to state the obligation. -/
@[expose] def Reads (δ : Value → Bool) (read : ArrayMap → Int → Value) : Prop :=
  ∀ a n i, Size a n →
    (δ (read a i) = true ↔ 0 ≤ i ∧ i < (n : Int) ∧ δ (.inl i) = true)

/-- Clause (iii) on nonnegative literal indices and integer literal right-hand sides. -/
@[expose] def Updates (δ : Value → Bool) : Prop :=
  ∀ a n (i : Nat) z, Size a n →
    (δ (.inr (updateAt a i z)) = true ↔ i < n ∧ δ (.inl i) = true ∧ δ (.inl z) = true)

/-- Clause (iv) for an ordinary operation on arguments in the expression domain.
The two contradictions below do not depend on how this clause overlaps special cases. -/
@[expose] def Ordinary (δ : Value → Bool) {n : Nat} (f : (Fin n → Value) → Value)
    (xs : Fin n → Value) : Prop :=
  δ (f xs) = true ↔ ∀ i, δ (xs i) = true

/-- No value predicate meets even this fragment of clauses (i) and (iii). -/
theorem no_delta (δ : Value → Bool) : ¬ (Constants δ ∧ Updates δ) := by
  rintro ⟨lit, h⟩
  let a : ArrayMap := fun i => if i = 0 then some 1 else none
  let b := updateAt a 1 0
  have ha : Size a 1 := by
    refine ⟨[0], by simp, rfl, fun i => ?_⟩
    by_cases hi : i = 0 <;> simp [a, hi]
  have hb : Size b 2 := by
    refine ⟨[0, 1], by simp, rfl, fun i => ?_⟩
    by_cases hi : i = 1 <;> by_cases hj : i = 0 <;> simp [b, updateAt, a, hi, hj]
  have same : updateAt a 1 7 = updateAt b 1 7 := by
    funext i
    by_cases hi : i = 1 <;> simp [b, updateAt, hi]
  have good := (h b 2 1 7 hb).mpr ⟨by decide, lit _, lit _⟩
  rw [← same] at good
  exact (Nat.lt_irrefl 1) ((h a 1 1 7 ha).mp good).1

/-- Any integer result on a bounds failure collides with the constant of that value.
This is conditional on the result sort, and applies even to dense finite arrays. -/
theorem no_delta_read (δ : Value → Bool) (read : ArrayMap → Int → Value)
    (bad : ∃ a n i z, Size a n ∧ ¬ (0 ≤ i ∧ i < (n : Int)) ∧ read a i = .inl z) :
    ¬ (Constants δ ∧ Reads δ read) := by
  rintro ⟨lit, h⟩
  obtain ⟨a, n, i, z, size, outside, value⟩ := bad
  have ok := h a n i size
  rw [value] at ok
  obtain ⟨lo, hi, _⟩ := ok.mp (lit z)
  exact outside ⟨lo, hi⟩

/-- In particular every total integer fallback already fails on the empty array. -/
theorem integer_fallback (δ : Value → Bool) (fallback : ArrayMap → Int → Int) :
    ¬ (Constants δ ∧ Reads δ (fun a i => .inl ((lookup a i).getD (fallback a i)))) := by
  apply no_delta_read
  exact ⟨fun _ => none, 0, 0, fallback (fun _ => none) 0,
    ⟨[], by simp, rfl, fun _ => by simp⟩, by decide, rfl⟩

variable {L : Language}

/-- Apply the actual unary predicate symbol to an expression in the proposed language. -/
@[expose] def deltaTest (ops : Operators L) (e : Expr L.ar L.X) : Condition L :=
  .atom ops.delta.val fun _ => e

/-- No implementation of ε on the literal update fragment can realize (i) and (iii).
The state family ranges over array inputs. Even arbitrary representations of values
suffice, since the contradiction uses only preservation of equality. -/
theorem no_update_instance (ops : Operators L) (a : L.X) (lit : Int → Expr L.ar L.X)
    (encode : Value → L.V) (state : ArrayMap → State L)
    (numbers : ∀ m z, (lit z).eval L.alg (state m) = encode (.inl z))
    (writes : ∀ m (i : Nat) z,
      (write ops a (lit i) (lit z)).eval L.alg (state m) = encode (.inr (updateAt m i z))) :
    ¬ ((∀ m z, truth (state m) (deltaTest ops (lit z)) = true) ∧
      ∀ m n (i : Nat) z, Size m n →
        (truth (state m) (deltaTest ops (write ops a (lit i) (lit z))) = true ↔
          i < n ∧ truth (state m) (deltaTest ops (lit i)) = true ∧
            truth (state m) (deltaTest ops (lit z)) = true)) := by
  rintro ⟨constants, updates⟩
  apply no_delta (fun v => L.pred ops.delta.val fun _ => encode v)
  constructor
  · intro z
    have h := constants (fun _ => none) z
    simp only [truth, deltaTest, Formula.eval, numbers] at h
    exact h
  · intro m n i z size
    have h := updates m n i z size
    simp only [truth, deltaTest, Formula.eval, numbers, writes] at h
    exact h

/-- The guard actually used by the array assignment cannot reject a failed lookup
that evaluates like an integer literal accepted under (i). No update semantics needed. -/
theorem guard_collision [DecidableEq L.X] (ops : Operators L) (a : L.X)
    (idx rhs literal : Expr L.ar L.X) (s : State L)
    (same : (Expr.app ops.read.val (fun i => if i.val = 0 then .var a else idx)).eval L.alg s =
      literal.eval L.alg s)
    (ok : truth s (deltaTest ops literal) = true) :
    truth s (assignment ops a idx rhs).guard = true := by
  change L.pred ops.delta.val (fun _ =>
    (Expr.app ops.read.val (fun i => if i.val = 0 then .var a else idx)).eval L.alg s) = true
  rw [same]
  exact ok

end Papers.arxiv_2606_21698.Arrays
