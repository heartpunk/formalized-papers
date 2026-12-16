module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation formalizes the mathematical definitions and proofs.
Provided without warranties or author endorsement. See README.md for details.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeTarget

public section

namespace Papers.arxiv_2611_28916.Enc.Native

/-! ## Appendix C.3, native operations at representable inputs

The SMT integer carrier is Int, with Euclidean division and remainder away
from zero. For a zero divisor, arbitrary values may be supplied independently
for div and mod. Only the guarded projection is compared with a source result.
Sequence elements are normalized Val payloads. Rational calculations take
place on the rational image in Real, where arithmetic and order agree.
-/

/-- Decode a native Int at the Nat sort. Negative payloads are outside the image. -/
@[expose] def natPayload (z : Int) : U :=
  if z < 0 then .extra z.natAbs else .rep (.nat z.toNat)

/-- An integer result and its Boolean side condition. -/
@[expose] def natOut (z : Int) (guard : Bool) : Out := ⟨natPayload z, guard⟩

/-- Decode after embedding a source natural. -/
theorem nat_read (n : Nat) : (natOut n true).read = some (.nat n) := by
  have hn : ¬ (n : Int) < 0 := by omega
  simp [natOut, natPayload, Out.read, hn]

/-- The integer sum of embedded naturals agrees with Nat addition. -/
theorem add (n m : Nat) :
    (natOut ((n : Int) + m) true).read = Binary.add.eval (.nat n) (.nat m) := by
  rw [← Int.natCast_add, nat_read, Binary.eval]

/-- Integer comparison on embedded numbers agrees with the source Boolean. -/
theorem lt (n m : Nat) :
    (Out.truth (decide ((n : Int) < m))).read = Binary.lt.eval (.nat n) (.nat m) := by
  simp [Binary.eval, Out.read_truth]

/-- Natural subtraction uses the target integer difference clamped by ite. -/
theorem sub (n m : Nat) :
    (natOut (if (n : Int) - m < 0 then 0 else (n : Int) - m) true).read =
      Binary.sub.eval (.nat n) (.nat m) := by
  have cast : (if (n : Int) - m < 0 then 0 else (n : Int) - m) = ↑(n - m) := by
    split <;> omega
  rw [cast, nat_read, Binary.eval]

/-- A total interpretation of div, parameterized by the values at zero. -/
@[expose] def totalDiv (zero : Int → Int) (a b : Int) : Int :=
  if b = 0 then zero a else a / b

/-- The values of mod at zero are unconstrained independently of div. -/
@[expose] def totalMod (zero : Int → Int) (a b : Int) : Int :=
  if b = 0 then zero a else a % b

/-- The guard rejects zero even if the total div interpretation returns a natural. -/
theorem div (zero : Int → Int) (n m : Nat) :
    (natOut (totalDiv zero n m) (decide ((m : Int) ≠ 0))).read =
      Binary.div.eval (.nat n) (.nat m) := by
  by_cases hm : m = 0
  · subst m
    simp [Binary.eval, natOut, Out.read]
  · have h : (m : Int) ≠ 0 := by omega
    simp only [totalDiv, ite_eq_right h, ← Int.natCast_ediv, Binary.eval, ite_eq_right hm]
    rw [decide_eq_true h, nat_read]

/-- The same nonzero guard is required for the remainder. -/
theorem mod (zero : Int → Int) (n m : Nat) :
    (natOut (totalMod zero n m) (decide ((m : Int) ≠ 0))).read =
      Binary.mod.eval (.nat n) (.nat m) := by
  by_cases hm : m = 0
  · subst m
    simp [Binary.eval, natOut, Out.read]
  · have h : (m : Int) ≠ 0 := by omega
    simp only [totalMod, ite_eq_right h, ← Int.natCast_emod, Binary.eval, ite_eq_right hm]
    rw [decide_eq_true h, nat_read]

/-- The seq.contains relation is containment of a contiguous subsequence. -/
@[expose] def contains (xs ys : List U) : Prop := ∃ l r, xs = l ++ (ys ++ r)

/-- The singleton case of seq.contains turns into source membership. -/
theorem unit_iff (xs : List V) (v : V) : contains (xs.map U.rep) [.rep v] ↔ v ∈ xs := by
  change (∃ l r, xs.map U.rep = l ++ .rep v :: r) ↔ v ∈ xs
  rw [← List.mem_iff_append]
  simp

/-- Boolean test of the actual encoded containment query. -/
@[expose] noncomputable def member (xs : List V) (v : V) : Out :=
  open Classical in Out.truth (decide (contains (xs.map U.rep) [.rep v]))

/-- Encoding membership does not require any ordering or uniqueness of elements. -/
theorem mem (xs : List V) (v : V) :
    (member xs v).read = Binary.mem.eval v (.list xs) := by
  simp [member, unit_iff, Out.read_truth, Binary.eval]

/-- The length query is a nonnegative integer. -/
theorem length (xs : List V) :
    (natOut ((xs.map U.rep).length : Int) true).read = Unary.length.eval (.list xs) := by
  rw [nat_read, List.length_map, Unary.eval]

/-- The unit concatenated with the tail is the normalized encoding of a cons. -/
theorem cons (x : V) (xs : List V) :
    ∃ ys, Binary.cons.eval x (.list xs) = some (.list ys) ∧
      ys.map U.rep = [U.rep x] ++ xs.map U.rep :=
  ⟨x :: xs, rfl, rfl⟩

/-- A native real in the rational image can be read as Rat+ precisely when positive. -/
@[expose] def ratPayload (q : Rat) : U :=
  if h : 0 < q then .rep (.rat q h) else .extra 0

/-- On rational inputs, the explicit guard q < p is equivalent to positivity
of the native difference. Unlike natural subtraction, equal inputs fail. -/
theorem rsub (p q : Rat) (hp : 0 < p) (hq : 0 < q) :
    Out.read ⟨ratPayload (p - q), decide (q < p)⟩ =
      Binary.rsub.eval (.rat p hp) (.rat q hq) := by
  have guard : 0 < p - q ↔ q < p := by
    rw [← Rat.add_lt_add_right (c := q), Rat.zero_add, Rat.sub_add_cancel]
  by_cases h : q < p
  · simp [Out.read, ratPayload, Binary.eval, positive, h, guard.mpr h]
  · simp [Out.read, Binary.eval, positive, h, mt guard.mp h]

/-- The normalized primitive equalities above can be used directly at every
binary node after the operand packets have produced their guarded values. -/
theorem packet_binary {D : Decl} {A : Model} {ρ : Valuation} {l r : Packet}
    {x y : V} (op : Binary) (hl : (l.out D A ρ).read = some x)
    (hr : (r.out D A ρ).read = some y) :
    ((Packet.binary op l r).out D A ρ).read = op.eval x y := by
  rw [Packet.out, Out.read_partial, hl, hr]
  rfl

/-- In particular the result at a division node agrees with the guarded SMT
interpretation for every choice of values at division by zero. -/
theorem packet_div {D : Decl} {A : Model} {ρ : Valuation} {l r : Packet}
    {n m : Nat} (zero : Int → Int) (hl : (l.out D A ρ).read = some (.nat n))
    (hr : (r.out D A ρ).read = some (.nat m)) :
    ((Packet.binary .div l r).out D A ρ).read =
      (natOut (totalDiv zero n m) (decide ((m : Int) ≠ 0))).read :=
  (packet_binary .div hl hr).trans (div zero n m).symm

end Papers.arxiv_2611_28916.Enc.Native
