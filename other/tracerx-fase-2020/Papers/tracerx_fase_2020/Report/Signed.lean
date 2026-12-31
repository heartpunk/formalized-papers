module

/- Jaffar, Maghareh, Godboley and Ha, arXiv:2012.00556v1, Fig. 4 and
the paragraph immediately before §5.2 (p. 12). Original Lean mathematics,
MIT OR Apache-2.0. The report's x denotes the values assigned to κ. -/
public import Std

@[expose] public section
namespace Papers.tracerx_fase_2020.Report.Signed

/-- Run the sign assignments for the supplied bits and sum their values. -/
def total : List Bool → Int
  | [] => 0
  | b :: bs => (if b then 1 else -1) + total bs

/-- The p. 12 displayed predicate on a prefix sum at depth i. -/
def printed (n i : Nat) (s : Int) : Prop :=
  -(n : Int) + i ≤ s ∧ s ≤ (n : Int) - i

/-- Prefix reading of the universal coverage assertion, with unrestricted bits. -/
def printedCoverage : Prop :=
  ∀ n i : Nat, i ≤ n → ∀ bs : List Bool, bs.length = i → printed n i (total bs)

/-- Every possible remaining sequence must satisfy the final assertion. -/
def safe (n i : Nat) (s : Int) : Prop :=
  ∀ tail : List Bool, tail.length = n - i →
    -(n : Int) ≤ s + total tail ∧ s + total tail ≤ n

theorem prefix_bound (bs : List Bool) :
    -(bs.length : Int) ≤ total bs ∧ total bs ≤ bs.length := by
  induction bs with
  | nil => simp [total]
  | cons b bs ih => cases b <;> simp [total] <;> omega

theorem extremes (k : Nat) :
    total (List.replicate k true) = k ∧ total (List.replicate k false) = -(k : Int) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp [List.replicate_succ, total, ih] <;> omega

/-- Exact range of depths at which the printed test covers every prefix. -/
theorem printed_iff (n i : Nat) :
    (∀ bs : List Bool, bs.length = i → printed n i (total bs)) ↔ i + i ≤ n := by
  constructor
  · intro all
    have h := all (List.replicate i true) (by simp)
    rw [(extremes i).1] at h
    unfold printed at h
    omega
  · intro le bs len
    have h := prefix_bound bs
    unfold printed
    omega

theorem coverage_fails : ¬ printedCoverage := by
  intro h
  have bad := (printed_iff 3 2).mp (h 3 2 (by decide))
  omega

/-- Corrected condition for arbitrary current sums, including unreachable
ones. Necessity uses both constant suffixes, which are legal without Pre. -/
theorem safe_iff (n i : Nat) (depth : i ≤ n) (s : Int) :
    safe n i s ↔ -(i : Int) ≤ s ∧ s ≤ i := by
  constructor
  · intro h
    have lo := h (List.replicate (n - i) false) (by simp)
    have hi := h (List.replicate (n - i) true) (by simp)
    rw [(extremes _).2] at lo
    rw [(extremes _).1] at hi
    omega
  · intro h tail len
    have b := prefix_bound tail
    omega

theorem prefix_safe (n : Nat) (bs : List Bool) (depth : bs.length ≤ n) :
    safe n bs.length (total bs) :=
  (safe_iff n bs.length depth _).mpr (prefix_bound bs)

/-- Both extreme length-two prefixes fail the test. Either could be
encountered second. Every one-bit completion of either prefix is safe. -/
theorem two_misses :
    total [true,true] = 2 ∧ ¬ printed 3 2 (total [true,true]) ∧
    safe 3 2 (total [true,true]) ∧ ¬ printed 3 2 (total [false,false]) ∧
    safe 3 2 (total [false,false]) := by
  exact ⟨rfl, by unfold printed; decide, prefix_safe 3 [true,true] (by decide),
    by unfold printed; decide, prefix_safe 3 [false,false] (by decide)⟩

end Papers.tracerx_fase_2020.Report.Signed
