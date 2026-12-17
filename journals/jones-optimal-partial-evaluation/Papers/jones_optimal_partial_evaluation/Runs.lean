module

public import Papers.jones_optimal_partial_evaluation.Affine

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
open A Mode

/-- Figure 7 runs retain the actual result, as required by Theorem 4.5. -/
inductive Trace : A → Nat → A → Prop where
  | done (e) : Trace e 0 e
  | step {e f v n} : Eval e f → Trace f n v → Trace e (n+1) v

variable {a b f x v : A} {n i j k : Nat} {m : Mode}

theorem trace_cost (e : A) (n : Nat) : Cost e n ↔ ∃ m b, Trace e n (lam m b) := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨_, _, .done _⟩
    | step h _ ih =>
      obtain ⟨_, _, t⟩ := ih
      exact ⟨_, _, .step h t⟩
  · rintro ⟨m, b, h⟩
    generalize hv : lam m b = v at h
    induction h with
    | done => cases hv; exact .done _ _
    | step h _ ih => exact .step h (ih hv)

theorem Trace.trans (p : Trace a i b) (q : Trace b j v) : Trace a (i+j) v := by
  induction p with
  | done => simpa using q
  | step s _ ih => rw [Nat.succ_add]; exact .step s (ih q)

theorem Trace.map (p : Trace a i b) (u : A → A)
    (h : ∀ {x y}, Eval x y → Eval (u x) (u y)) : Trace (u a) i (u b) := by
  induction p with
  | done => exact .done _
  | step s _ ih => exact .step (h s) ih

theorem combine {l : Mode} {y : A} (p : Trace f i (lam m b))
    (q : Trace x j (lam l y)) (r : Trace (plug 0 (lam l y) b) k v) :
    Trace (app f x) (i+j+k+1) v := by
  rw [show i+j+k+1 = i+(j+(k+1)) by omega]
  exact (p.map (fun t => app t x) Eval.left).trans
    ((q.map (app (lam m b)) Eval.right).trans (.step (.contract _ _ _ _) r))

/-- B.1. The three subcosts are exact, including one beta contraction. -/
theorem decompose : Trace (app f x) n (lam m v) ↔
    ∃ i j k l b r y, Trace f i (lam l b) ∧ Trace x j (lam r y) ∧
      Trace (plug 0 (lam r y) b) k (lam m v) ∧ n = i+j+k+1 := by
  constructor
  · intro h
    induction n generalizing f x with
    | zero => cases h
    | succ n ih =>
      cases h with
      | step s t =>
        cases s with
        | contract => exact ⟨0, 0, n, _, _, _, _, .done _, .done _, t, by omega⟩
        | left s =>
          obtain ⟨i, j, k, _, _, _, _, p, q, r, e⟩ := ih t
          exact ⟨i+1, j, k, _, _, _, _, .step s p, q, r, by omega⟩
        | right s =>
          obtain ⟨i, j, k, _, _, _, _, p, q, r, e⟩ := ih t
          exact ⟨i, j+1, k, _, _, _, _, p, .step s q, r, by omega⟩
  · rintro ⟨_, _, _, _, _, _, _, p, q, r, rfl⟩
    exact combine p q r

end Affine

end Papers.jones_optimal_partial_evaluation
