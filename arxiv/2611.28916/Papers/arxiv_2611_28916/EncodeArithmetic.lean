module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
arithmetic encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeOps
public import Papers.arxiv_2611_28916.SMTDecode

/-! # Ground arithmetic at native sorts (Appendix C.3)

On representable inputs the raw target term, together with its stated
guard, must give the same result as the normalized operator in `Packet.out`.
At a zero divisor the target term may have any value. The source fails.
-/

public section

namespace Papers.arxiv_2611_28916.Enc

open SMT

variable {R : Type} (B : Reals R) (D : Decl)

/-- The guard is exact and the raw ground term decodes to the source result. -/
@[expose] def GuardedRead (t : Ty) (g : Ground R) (guard : Prop) (r : Option V) : Prop :=
  (r.isSome ↔ guard) ∧ ∀ v, r = some v ↔ guard ∧ Reads B D t g v

/-- Agreement transfers directly to the encoder circuit when both input packets
have passed their earlier side conditions. -/
theorem GuardedRead.binary {A : Model} {ρ : Valuation} {p q : Packet} {x y : V}
    {op : Binary} {g : Ground R} {guard : Prop}
    (hp : (p.out D A ρ).read = some x) (hq : (q.out D A ρ).read = some y)
    (h : GuardedRead B D op.output g guard (op.eval x y)) :
    (Passes D A ρ (.binary op p q) ↔ guard) ∧
    ∀ v, ((Packet.binary op p q).out D A ρ).read = some v ↔ guard ∧ Reads B D op.output g v := by
  rw [passes_iff, Packet.out, hp, hq, Out.read_partial]
  change ((Out.partialAt A op.output (op.eval x y)).pass ↔ guard) ∧ _
  refine ⟨?_, h.2⟩
  rw [← h.1]
  cases op.eval x y <;> simp [Out.partialAt]

/-- On a passing branch it is enough to supply one read of the ground term. -/
theorem guarded_success {t : Ty} {g : Ground R} {v : V} {guard : Prop}
    (hg : guard) (hv : Reads B D t g v) : GuardedRead B D t g guard (some v) := by
  refine ⟨by simp [hg], ?_⟩
  intro w
  constructor
  · rintro h
    cases h
    exact ⟨hg, hv⟩
  · rintro ⟨_, hw⟩
    rw [← hv.erase_eq, ← hw.erase_eq]

/-- The integer result of adding two encoded naturals is representable. -/
theorem ground_add (n m : Nat) :
    GuardedRead B D .nat (.int (↑n + ↑m)) True (Binary.eval .add (.nat n) (.nat m)) := by
  rw [← Int.natCast_add]
  exact guarded_success B D trivial .nat

/-- Integer comparison reflects the natural order. -/
theorem ground_lt (n m : Nat) :
    GuardedRead B D .bool (.bool (decide ((n : Int) < (m : Int)))) True
      (Binary.eval .lt (.nat n) (.nat m)) := by
  have h : ((n : Int) < (m : Int)) = (n < m) := propext (by omega)
  simp only [h]
  exact guarded_success B D trivial .bool

/-- Appendix C.3's integer conditional implements saturating subtraction. -/
theorem ground_sub (n m : Nat) :
    GuardedRead B D .nat (.int (if (n : Int) - m < 0 then 0 else (n : Int) - m))
      True (Binary.eval .sub (.nat n) (.nat m)) := by
  have e : (if (n : Int) - m < 0 then 0 else (n : Int) - m) = ↑(n - m) := by
    split <;> omega
  rw [e]
  exact guarded_success B D trivial .nat

/-- Integer division with an arbitrary totalization at zero, under the printed guard. -/
theorem ground_div (n m : Nat) (arbitrary : Int) :
    GuardedRead B D .nat (.int (if (m : Int) = 0 then arbitrary else (n : Int) / m))
      ((m : Int) ≠ 0) (Binary.eval .div (.nat n) (.nat m)) := by
  by_cases h : m = 0
  · simp [GuardedRead, Binary.eval, h]
  · have hn : (m : Int) ≠ 0 := by omega
    rw [ite_eq_right hn, ← Int.natCast_ediv, Binary.eval, ite_eq_right h]
    exact guarded_success B D hn .nat

/-- Remainder has the same guard. Its value at zero is also unconstrained. -/
theorem ground_mod (n m : Nat) (arbitrary : Int) :
    GuardedRead B D .nat (.int (if (m : Int) = 0 then arbitrary else (n : Int) % m))
      ((m : Int) ≠ 0) (Binary.eval .mod (.nat n) (.nat m)) := by
  by_cases h : m = 0
  · simp [GuardedRead, Binary.eval, h]
  · have hn : (m : Int) ≠ 0 := by omega
    rw [ite_eq_right hn, ← Int.natCast_emod, Binary.eval, ite_eq_right h]
    exact guarded_success B D hn .nat

variable {p q : Rat} (hp : 0 < p) (hq : 0 < q)

/-- Real addition needs no extra guard on positive rational arguments. -/
theorem ground_radd [Add R] (cast_add : ∀ x y, B.cast (x + y) = B.cast x + B.cast y) :
    GuardedRead B D .rat (.real (B.cast p + B.cast q)) True
      (Binary.eval .radd (.rat p hp) (.rat q hq)) := by
  have h : 0 < p + q := by grind
  rw [← cast_add, Binary.eval, positive, dite_eq_left h]
  exact guarded_success B D trivial .rat

/-- Real subtraction is defined at Rat+ exactly when the second operand is smaller.
There is no saturation here, including on equal inputs. -/
theorem ground_rsub [Sub R] [LT R]
    (cast_sub : ∀ x y, B.cast (x - y) = B.cast x - B.cast y)
    (cast_lt : ∀ x y, B.cast x < B.cast y ↔ x < y) :
    GuardedRead B D .rat (.real (B.cast p - B.cast q)) (B.cast q < B.cast p)
      (Binary.eval .rsub (.rat p hp) (.rat q hq)) := by
  rw [← cast_sub, cast_lt, Rat.lt_iff_sub_pos, Binary.eval, positive]
  split
  · exact guarded_success B D (by assumption) .rat
  · rename_i hn
    simp [GuardedRead, hn]

/-- Real multiplication of two positive rationals always lands in Rat+. -/
theorem ground_rmul [Mul R] (cast_mul : ∀ x y, B.cast (x * y) = B.cast x * B.cast y) :
    GuardedRead B D .rat (.real (B.cast p * B.cast q)) True
      (Binary.eval .rmul (.rat p hp) (.rat q hq)) := by
  rw [← cast_mul, Binary.eval, positive, dite_eq_left (Rat.mul_pos hp hq)]
  exact guarded_success B D trivial .rat

/-- The denominator is already strictly positive in the Rat+ division case. -/
theorem ground_rdiv [Div R]
    (cast_div : ∀ x y, 0 < y → B.cast (x / y) = B.cast x / B.cast y) :
    GuardedRead B D .rat (.real (B.cast p / B.cast q)) True
      (Binary.eval .rdiv (.rat p hp) (.rat q hq)) := by
  have h : 0 < p / q := by
    rw [Rat.div_def]
    exact Rat.mul_pos hp (Rat.inv_pos.mpr hq)
  rw [← cast_div _ _ hq, Binary.eval, positive, dite_eq_left h]
  exact guarded_success B D trivial .rat

end Papers.arxiv_2611_28916.Enc
