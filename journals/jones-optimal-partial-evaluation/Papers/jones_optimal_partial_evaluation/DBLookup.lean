module

public import Papers.jones_optimal_partial_evaluation.ChurchAffine

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Affine.DB
open A Mode

/-- The selector for the newest binding. -/
@[expose] def fst := lam one (app (var one 0) (lam many (lam one (var many 1))))

/-- The selector for the remaining environment. -/
@[expose] def snd := lam one (app (var one 0) (lam one (lam one (var one 0))))

/-- Variable lookup of Figure 13. -/
@[expose] def lookup : Nat → A
  | 0 => fst
  | i+1 => lam one (app (lookup i) (app snd (var one 0)))

/-- The empty environment and the environment extension under a new source lambda. -/
@[expose] def stack : Nat → A
  | 0 => ident
  | n+1 => lam one (app (app (var one 0) (var many 1)) (lift 0 (lift 0 (stack n))))

theorem stack_value (n : Nat) : ∃ b, stack n = lam one b := by
  cases n <;> exact ⟨_, rfl⟩

theorem lookup_value (n : Nat) : ∃ b, lookup n = lam one b := by
  cases n <;> exact ⟨_, rfl⟩

theorem lookup_lift (n k : Nat) : lift k (lookup n) = lookup n := by
  induction n generalizing k with
  | zero => simp [lookup, lift, fst]
  | succ n ih =>
    have hs : lift (k+1) snd = snd := by simp [snd, lift]
    simp [lookup, lift, ih, hs]

theorem lookup_plug (n k : Nat) (x : A) : plug k x (lookup n) = lookup n := by
  have h := cancel (lookup n) x k
  rwa [lookup_lift] at h

theorem lookup_mark (n : Nat) (env : List Mode) : mark env (erase (lookup n)) = lookup n := by
  have free (j k : Nat) : uses k (erase (lookup j)) = 0 := by
    induction j generalizing k with
    | zero =>
      simp only [lookup, fst, uses, erase]
      repeat' first | rfl | omega | split | simp only [Nat.mul_zero, Nat.add_zero]
    | succ j ih =>
      have hs : uses (k+1) (erase snd) = 0 := by
        simp only [snd, uses, erase, Nat.zero_ne_add_one, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      simp only [lookup, erase, uses, ih, hs, Nat.zero_ne_add_one, ↓reduceIte,
        Nat.mul_zero, Nat.add_zero]
  induction n generalizing env with
  | zero => rfl
  | succ n ih =>
    have e : uses 0 (erase (app (lookup n) (app snd (var one 0)))) = 1 := by
      simp [erase, uses, free, snd]
    change mark env (.lam (erase (app (lookup n) (app snd (var one 0))))) = _
    rw [mark, e]
    change lam one (app (mark (one :: env) (erase (lookup n))) (app snd (var one 0))) = _
    rw [ih]
    rfl

theorem lift_red {a b} (h : Red a b) (k : Nat) : Red (lift k a) (lift k b) := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact (s.parallel.lifted k).serial.trans ih

private theorem head (n : Nat) : Red (app fst (stack (n+1))) (var many 0) := by
  refine .cons (.affine _ _) (.cons (.affine _ _) ?_)
  change Red (app (app (lam many (lam one (var many 1))) (var many 0))
    (plug 0 (lam many (lam one (var many 1))) (lift 0 (lift 0 (stack n))))) _
  rw [cancel]
  exact .cons (.left (.variableArg _ _)) (.oneStep (.affine _ _))

private theorem tail (n : Nat) : Red (app snd (stack (n+1))) (lift 0 (stack n)) := by
  refine .cons (.affine _ _) (.cons (.affine _ _) ?_)
  change Red (app (app (lam one (lam one (var one 0))) (var many 0))
    (plug 0 (lam one (lam one (var one 0))) (lift 0 (lift 0 (stack n))))) _
  rw [cancel]
  exact .cons (.left (.affine _ _)) (.oneStep (.affine _ _))

/-- C.3, Lemma C.1. -/
theorem lookup_correct {i n : Nat} (h : i < n) : Red (app (lookup i) (stack n)) (var many i) := by
  induction i generalizing n with
  | zero => cases n with
    | zero => exfalso; omega
    | succ n => exact head n
  | succ i ih =>
    cases n with
    | zero => exfalso; omega
    | succ n =>
      refine .cons (.affine _ _) ?_
      change Red (app (plug 0 (stack (n+1)) (lookup i)) (app snd (stack (n+1)))) _
      rw [lookup_plug]
      have t := lift_red (ih (n := n) (by omega)) 0
      simp only [lift, lookup_lift, Nat.not_lt_zero, ↓reduceIte] at t
      exact ((tail n).map (app _) SSR.right).trans t

end Affine.DB

end Papers.jones_optimal_partial_evaluation
