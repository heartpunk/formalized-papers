module

public import Papers.jones_optimal_partial_evaluation.Preservation
public import Papers.jones_optimal_partial_evaluation.Runs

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
open Mode A

variable {g : List Nat} {a x y v : A} {m : Mode} {i j k : Nat}

theorem Trace.value {n b} (p : Trace (lam n a) k (lam m b)) :
    k = 0 ∧ lam n a = lam m b := by
  cases p with
  | done => exact ⟨rfl, rfl⟩
  | step h _ => cases h

private theorem fresh (ng : k ∉ g) : k+1 ∉ g.map Nat.succ := by
  intro h
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h
  exact ng (Nat.succ.inj e ▸ hi)

private theorem unused {s} (h : WF g s a) (ng : k ∉ g) (ns : s ≠ some k) (x y : A) :
    plug k x a = plug k y a := by
  induction h generalizing k x y with
  | @ordinary _ _ z e =>
    have ne : z ≠ k := by intro eq; subst z; exact ng e
    simp [plug, ne]
  | affine =>
    simp only [Option.some.injEq, ne_eq] at ns
    simp [plug, ns]
  | apply p _ _ ih jh =>
    cases p with
    | left => simp only [plug, ih ng ns x y, jh ng (by simp) x y]
    | right => simp only [plug, ih ng (by simp) x y, jh ng ns x y]
  | unlimited _ ih =>
    simp only [plug]
    rw [ih (k := k+1)
      (by simp only [List.mem_cons, Nat.succ_ne_zero, false_or]; exact fresh ng)
      (by simp) (lift 0 x) (lift 0 y)]
  | linear _ ih =>
    simp only [plug]
    rw [ih (k := k+1) (fresh ng) (by intro eq; cases eq) (lift 0 x) (lift 0 y)]

/-- B.7 and B.8 together. No unlimited context restriction is needed if k is fresh. -/
theorem delay {r : Mode} (h : WF g (some k) a) (ng : k ∉ g)
    (p : Trace x j (lam r y)) (q : Trace (plug k (lam r y) a) i (lam m v)) :
    ∃ n, n ≤ j+i ∧ Trace (plug k x a) n (lam m v) := by
  generalize hs : some k = s at h
  induction h generalizing i m v with
  | @ordinary _ _ z e =>
    have ne : z ≠ k := by intro eq; subst z; exact ng e
    refine ⟨i, Nat.le_add_left _ _, ?_⟩
    simpa [plug, ne] using q
  | affine =>
    cases hs
    simp only [plug, Nat.lt_irrefl, ↓reduceIte] at q ⊢
    obtain ⟨_, eq⟩ := q.value
    rw [← eq]
    exact ⟨j, Nat.le_add_right _ _, p⟩
  | unlimited e =>
    refine ⟨i, Nat.le_add_left _ _, ?_⟩
    simp only [plug] at q ⊢
    rw [unused (k := k+1) e
      (by simp only [List.mem_cons, Nat.succ_ne_zero, false_or]; exact fresh ng)
      (by simp) (lift 0 x) (lift 0 (lam r y))]
    exact q
  | linear e =>
    refine ⟨i, Nat.le_add_left _ _, ?_⟩
    simp only [plug] at q ⊢
    rw [unused (k := k+1) e (fresh ng) (by intro eq; cases eq) (lift 0 x) (lift 0 (lam r y))]
    exact q
  | apply split f z ih jh =>
    obtain ⟨_, _, _, _, _, _, _, l, t, u, eq⟩ := decompose.mp q
    cases split with
    | left =>
      obtain ⟨_, hn, w⟩ := ih ng l hs
      rw [unused z ng (by simp) (lam r y) x] at t
      exact ⟨_, by omega, combine w t u⟩
    | right =>
      obtain ⟨_, hn, w⟩ := jh ng t hs
      rw [unused f ng (by simp) (lam r y) x] at l
      exact ⟨_, by omega, combine l w u⟩

/-- B.9. In the variable case the substituted redex can become a value redex. -/
theorem SSR.subst_value {b} (h : SSR a b) (k : Nat) (m : Mode) (x : A) :
    SSR (plug k (lam m x) a) (plug k (lam m x) b) := by
  induction h generalizing k x with
  | value =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    exact .value _ _ _
  | left _ ih => exact .left (ih k x)
  | right _ ih => exact .right (ih k x)
  | affine =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    exact .affine _ _
  | variableArg b i =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    simp only [plug]
    split <;> try split
    all_goals first | exact .variableArg _ _ | exact .value _ _ _
  | under _ ih => exact .under (ih (k+1) _)

/-- B.10 follows by parallel replacement and serialization. -/
theorem SSR.subst_arg (h : SSR x y) (k : Nat) (a : A) :
    Red (plug k x a) (plug k y a) := (h.parallel.replace a k).serial

end Affine

end Papers.jones_optimal_partial_evaluation
