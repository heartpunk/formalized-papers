module

public import Papers.jones_optimal_partial_evaluation.Search
public import Papers.jones_optimal_partial_evaluation.DBInterpreter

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

namespace Affine
open DB

theorem scoped_ground {e : Term} {n} (h : Scoped n e) (i : Nat) (hi : n ≤ i) :
    uses i e = 0 := by
  induction e generalizing n i with
  | var j =>
    change j < n at h
    simp only [uses, show j ≠ i by omega, ↓reduceIte]
  | lam b ih => simp only [uses, ih (n := n+1) h (i+1) (by omega), Nat.mul_zero]
  | app _ _ ih jh => simp only [uses, ih h.1 i hi, jh h.2 i hi, Nat.add_zero]

theorem ground_scoped {e : Term} {n} (h : ∀ i, n ≤ i → uses i e = 0) :
    Scoped n e := by
  induction e generalizing n with
  | var j =>
    change j < n
    apply Nat.lt_of_not_ge
    intro ge
    have bad := h j ge
    simp [uses] at bad
  | lam b ih =>
    apply ih (n := n+1)
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have u := h i (by omega)
      simp only [uses] at u
      omega
  | app f x ih jh =>
    simp only [uses, Nat.add_eq_zero_iff] at h
    exact ⟨ih (fun i hi => (h i hi).1), jh (fun i hi => (h i hi).2)⟩

theorem scoped_shift {n e} (h : Scoped n e) (k : Nat) : Scoped (n+1) (shift k e) := by
  induction e generalizing n k with
  | var i =>
    change i < n at h
    simp only [shift, Scoped]
    split <;> omega
  | lam _ ih => exact ih (n := n+1) h (k+1)
  | app _ _ ih jh => exact ⟨ih h.1 k, jh h.2 k⟩

theorem scoped_scott {n e} (h : Scoped n e) : Scoped n (Scott.rep e) := by
  induction e generalizing n with
  | var i => exact ⟨show 2 < n+3 by omega, Nat.add_lt_add_right h 3⟩
  | lam b ih =>
    have z : Scoped n (.lam (Scott.rep b)) := ih (n := n+1) h
    exact ⟨show 1 < n+3 by omega, scoped_shift (scoped_shift (scoped_shift z 0) 1) 2⟩
  | app f x ih jh =>
    exact ⟨⟨show 0 < n+3 by omega, scoped_shift (scoped_shift (scoped_shift (ih h.1) 0) 1) 2⟩,
      scoped_shift (scoped_shift (scoped_shift (jh h.2) 0) 1) 2⟩

theorem scoped_lookup (i n : Nat) : Scoped n (erase (lookup i)) := by
  induction i generalizing n with
  | zero => exact ⟨show 0 < n+1 by omega, show 1 < n+3 by omega⟩
  | succ i ih =>
    exact ⟨ih (n+1), ⟨⟨show 0 < n+2 by omega, show 0 < n+4 by omega⟩,
      show 0 < n+1 by omega⟩⟩

theorem scoped_db (e : Term) : Scoped 3 (DB.pre e) := by
  induction e with
  | var i => exact ⟨by simp [Scoped], scoped_lookup i 3⟩
  | lam _ ih => exact ⟨by simp [Scoped], ih⟩
  | app _ _ ih jh => exact ⟨⟨by simp [Scoped], ih⟩, jh⟩

theorem scott_ground {p} (h : Ground p) : Ground (.app (erase Scott.msint) (Scott.rep p)) := by
  have u : Scoped 0 (erase Scott.msint) := by
    simp only [Scott.msint, Scott.body, Scott.fixpoint, Scott.partner, Scott.absCase,
      Scott.appCase, ident, erase, Scoped]
    decide
  have z : Scoped 0 (.app (erase Scott.msint) (Scott.rep p)) :=
    ⟨u, scoped_scott (ground_scoped (fun i _ => h i))⟩
  exact fun i => scoped_ground z i (Nat.zero_le _)

theorem db_ground (p : Term) : Ground (.app (erase dbint) (DB.rep p)) := by
  have u : Scoped 0 (erase dbint) := by
    simp only [dbint, dbVar, dbAbs, dbApp, ident, erase, Scoped]
    decide
  have z : Scoped 0 (.app (erase dbint) (DB.rep p)) := ⟨u, scoped_db p⟩
  exact fun i => scoped_ground z i (Nat.zero_le _)

/-- Theorem 5.6 cost conclusion for every residual actually returned. -/
theorem scott_cost {p d t} (hp : Ground p) (hd : Ground d)
    (h : Residual (erase Scott.msint) (Scott.rep p) t) :
    NoSlowerCBV (.app t d) (.app p d) :=
  bridge (scott_ground hp) hd (Scott.strong p) h

/-- Theorem 5.8 cost conclusion for every residual actually returned. -/
theorem db_cost {p d t} (hp : Ground p) (hd : Ground d)
    (h : Residual (erase dbint) (DB.rep p) t) :
    NoSlowerCBV (.app t d) (.app p d) :=
  bridge (db_ground p) hd (DB.strong p (ground_scoped (fun i _ => hp i))) h

end Affine

end Papers.jones_optimal_partial_evaluation
