module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Defer
public import Papers.katamaran.Machine

public section

namespace Papers.katamaran

/-!
Fig. 6 and §§3.6–3.7. The reduced arithmetic verification condition is sufficient
even for the unoptimized symbolic interpreter. The proof uses no hypothesis about
the behavior of the recursive call other than its contract inside the generator.
-/

namespace SumMaxLen

/-- The nested product ((sum, maximum), length). -/
abbrev Result := (Int × Int) × Int

/-- The sum is bounded by max times length, with nonnegative length. -/
@[expose] def good (x : Result) : Prop := x.1.1 ≤ x.1.2 * x.2 ∧ 0 ≤ x.2

/-- A single recursive function, with the list itself as argument pattern. -/
@[expose] def spec : Contract Empty (List Int) Result where
  scope := List Int
  pattern := .var
  req := []
  pre := []
  witness := Unit
  ens := [.pred good (.app (fun x => x.2.1) .var)]
  post := []

/-- Signature with no spatial predicates or external functions. -/
@[expose] def lang : Language := ⟨Unit, Empty, fun _ => List Int, fun _ => Result, fun _ => spec⟩

/-- List constructor view for the generic sum branches. -/
@[expose] def view : List Int → Unit ⊕ (Int × List Int)
  | [] => .inl ()
  | y :: ys => .inr (y, ys)

/-- Register layout after the recursive call. -/
abbrev Locals := (List Int × Int × List Int) × Result

/-- Test whether the incoming head is larger than the current maximum. -/
@[expose] def larger (s : Locals) : Bool := decide (s.2.1.2 < s.1.2.1)

/-- Compute the updated tuple, selecting the larger of the two candidates. -/
@[expose] def update (takeHead : Bool) (s : Locals) : Result :=
  ((s.2.1.1 + s.1.2.1, if takeHead then s.1.2.1 else s.2.1.2), s.2.2 + 1)

/-- Fig. 6 with tuple patterns expanded into projections. -/
@[expose] def body : Exp lang (List Int) Result :=
  .split (.app view .var) (.ret (.lit ((0, 0), 0)))
    (.letE (.call () (.app (fun s => s.2.2) .var))
      (.ite (.app larger .var) (.ret (.app (update true) .var))
        (.ret (.app (update false) .var))))

/-- §3.7 arithmetic residue after constructor simplification. -/
@[expose] def reduced : Prop :=
  ∀ (y : Int) (_ : List Int) (l s m : Int), s ≤ m * l → 0 ≤ l →
    (m < y → s + y ≤ y * (l + 1) ∧ 0 ≤ l + 1 ∧ True) ∧
    (m ≥ y → s + y ≤ m * (l + 1) ∧ 0 ≤ l + 1 ∧ True)

/-- Both branches follow by distributivity and monotonicity, also for negative heads. -/
theorem arithmetic : reduced := by
  intro y _ l s m hs hl
  constructor
  · intro h
    have mul := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) hl
    rw [Int.mul_add, Int.mul_one]
    exact ⟨by omega, by omega, trivial⟩
  · intro h
    rw [Int.mul_add, Int.mul_one]
    exact ⟨by omega, by omega, trivial⟩

/-- Fig. 13's nested result pattern, retaining the two existential match steps. -/
@[expose] def resultCheck (x : Result) : Prop :=
  ∃ sm l, (sm, l) = x ∧ ∃ s m, (s, m) = sm ∧ s ≤ m * l ∧ 0 ≤ l ∧ True

/-- Tuple elimination gives the same condition as projections. -/
theorem resultCheck_iff (x : Result) : resultCheck x ↔ good x := by
  constructor
  · rintro ⟨sm, l, rfl, s, m, rfl, hs, hl, _⟩
    exact ⟨hs, hl⟩
  · rintro ⟨hs, hl⟩
    exact ⟨x.1, x.2, rfl, x.1.1, x.1.2, rfl, hs, hl, trivial⟩

/-- Fig. 13 retains the angelic input pattern and both layers of product matching. -/
@[expose] def printedShallow : Prop :=
  ∀ xs : List Int, true = true →
    ([] = xs → resultCheck ((0, 0), 0)) ∧
    (∀ y ys, y :: ys = xs → ∃ ys', ys' = ys ∧ true = true ∧
      ∀ (sml : Result) sm l, (sm, l) = sml →
      ∀ s m, (s, m) = sm → s ≤ m * l → 0 ≤ l →
      ∀ sm' l', (sm', l') = sml → ∀ s' m', (s', m') = sm' →
        (m' < y → resultCheck ((s' + y, y), l' + 1)) ∧
        (m' ≥ y → resultCheck ((s' + y, m'), l' + 1)))

/-- The reduced condition discharges Fig. 13 with the actual tail as witness. -/
theorem printed_of_reduced (hc : reduced) : printedShallow := by
  intro xs _
  constructor
  · intro _
    rw [resultCheck_iff]
    exact ⟨by decide, by decide⟩
  · intro y ys _
    refine ⟨ys, rfl, rfl, ?_⟩
    rintro _ _ l rfl s m rfl hs hl sm' l' he s' m' rfl
    obtain ⟨hsm, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsm
    simpa [resultCheck_iff, good] using hc _ ys _ _ _ hs hl



/-- Carry the arithmetic residue into the actual generator via the pure-fragment
lifting theorem. This keeps all fresh quantifiers and matching constraints. -/
theorem symbolic_of_reduced (hc : reduced) : (VC Pointwise.defer spec body).sat () := by
  apply Deferred.defer_valid (fun _ => rfl) _ rfl
  intro xs _
  constructor
  · intro _ _
    exact ⟨(), (holds_one _ _).mpr (show good ((0, 0), 0) from ⟨by decide, by decide⟩),
      trivial⟩
  · rintro ⟨y, ys⟩ _
    refine ⟨ys, rfl, holds_nil _, ?_⟩
    change ∀ v z, Holds (ys, v, z) spec.ens → _
    rintro ⟨⟨s, m⟩, l⟩ _ hv
    have goodResult : good ((s, m), l) := (holds_one _ _).mp hv
    have h := hc y ys l s m goodResult.1 goodResult.2
    constructor
    · intro hlt
      have hb : decide (m < y) = true := hlt
      have hp := h.1 (of_decide_eq_true hb)
      exact ⟨(), (holds_one _ _).mpr (show good ((s + y, y), l + 1) from
        ⟨hp.1, hp.2.1⟩), trivial⟩
    · intro hge
      have hb : decide (m < y) = false := hge
      have hp := h.2 (Int.le_of_not_gt (of_decide_eq_false hb))
      exact ⟨(), (holds_one _ _).mpr (show good ((s + y, m), l + 1) from
        ⟨hp.1, hp.2.1⟩), trivial⟩

/-- The actual recursive program, with no external primitives. -/
@[expose] def program : Program lang Unit Unit :=
  (fun _ => some body, fun _ _ _ _ _ => False)

/-- All functions discharge their verification obligations. -/
theorem verified : Verified program Pointwise.defer := by
  intro f e he
  have h : some body = some e := he
  cases h
  exact symbolic_of_reduced arithmetic

/-- End-to-end example from §6.1 and v3 test/SumMaxLen.v. -/
theorem summaxlen_adequacy (xs : List Int) (v : Result)
    (run : ∃ n, Steps program n
      (.run (.call () (.lit xs)) () ((), ()) .halt)
      (.done v () ((), ()) .halt)) : good v := by
  obtain ⟨z, hz⟩ := adequacy_closed Pointwise.defer_ok verified (fun _ => ⟨body, rfl⟩)
    () ⟨rfl, rfl⟩ xs () () () () () () v (holds_nil _) run
  exact (holds_one _ _).mp hz

/-- Concrete reduction, checking the calling convention and both return frames. -/
theorem nil_reduces :
    Steps program 5 (.run (.call () (.lit [])) () ((), ()) .halt)
      (.done ((0, 0), 0) () ((), ()) .halt) := by
  refine .more (.call _ _ _ _ _ body rfl) ?_
  refine .more (.left _ _ _ _ _ _ () rfl) ?_
  exact .more (.ret _ _ _ _) (.more (.drop _ _ _ _) (.more (.restore _ _ _ _ _) (.refl _)))

end SumMaxLen

end Papers.katamaran
