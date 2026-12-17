module

public import Papers.jones_optimal_partial_evaluation.Reordering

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

variable {a b v : A} {m : Mode} {i : Nat}

/-- B.12, with the weak step moved to the front using B.13. -/
theorem value_or_front (ha : Closed a) (r : Red a (lam m v)) :
    (∃ l u, a = lam l u) ∨ ∃ p t, Weak p a t ∧ Red t (lam m v) := by
  generalize e : lam m v = c at r
  induction r with
  | refl => exact .inl ⟨_, _, e.symm⟩
  | cons s t ih =>
    rcases ih (ha.step s) e with ⟨_, _, rfl⟩ | ⟨_, _, w, k⟩
    · rcases toValue ha s with ⟨_, w⟩ | ⟨_, rfl, _⟩
      · exact .inr ⟨_, _, w, t⟩
      · exact .inl ⟨_, _, rfl⟩
    · obtain ⟨_, _, h, z⟩ := postpone ha s w
      exact .inr ⟨_, _, h, z.trans k⟩

/-- Progress for closed well-formed terms. -/
theorem progress (h : WF [] none a) : (∃ l u, a = lam l u) ∨ ∃ b, Eval a b := by
  induction a with
  | var =>
    cases h with
    | ordinary e => cases e
  | lam => exact .inl ⟨_, _, rfl⟩
  | app f x ih jh =>
    have parts : WF [] none f ∧ WF [] none x := by
      cases h with
      | apply p u v => cases p <;> exact ⟨u, v⟩
    rcases ih parts.1 with ⟨_, _, rfl⟩ | ⟨_, s⟩
    · rcases jh parts.2 with ⟨_, _, rfl⟩ | ⟨_, t⟩
      · exact .inr ⟨_, .contract _ _ _ _⟩
      · exact .inr ⟨_, .right t⟩
    · exact .inr ⟨_, .left s⟩

theorem Red.wf (h : Red a b) (w : WF [] none a) : WF [] none b := by
  induction h with
  | refl => exact w
  | cons s _ ih => exact ih (preservation w s)

theorem Trace.counted {j} (t : Trace a j b) : Counted a j b := by
  induction t with
  | done => exact .done _
  | step s _ ih =>
    obtain ⟨_, w⟩ := s.weak
    exact .weak w ih

theorem Prefix.red {j q} (t : Prefix q a j b) : Red a b := by
  induction t with
  | done => exact .refl _
  | step s _ ih => exact .cons s.ssr ih

private theorem bounded (h : WF [] none a) (fuel : Nat) :
    (∃ j l u, Trace a j (lam l u)) ∨ ∃ b, Trace a fuel b := by
  induction fuel generalizing a with
  | zero => exact .inr ⟨_, .done _⟩
  | succ n ih =>
    rcases progress h with ⟨_, _, rfl⟩ | ⟨_, s⟩
    · exact .inl ⟨_, _, _, .done _⟩
    obtain ⟨_, w⟩ := s.weak
    rcases ih (preservation h w.ssr) with ⟨_, _, _, t⟩ | ⟨_, t⟩
    · exact .inl ⟨_, _, _, .step s t⟩
    · exact .inr ⟨_, .step s t⟩

/-- B.18. Searching for i+1 steps suffices, since such a prefix contradicts B.16. -/
theorem termination_run (h : WF [] none a) (r : Red a b) (t : Trace a i (lam m v)) :
    ∃ j l u, Trace b j (lam l u) := by
  rcases bounded (r.wf h) (i+1) with done | ⟨_, run⟩
  · exact done
  obtain ⟨_, z⟩ := r.counted
  obtain ⟨_, _, _, le, pre, _⟩ := rearrange h (z.append run.counted) t
  obtain ⟨_, bound, _⟩ := pre.bound h t
  exfalso
  omega

/-- Theorem 4.5, following the sequence of Figure 23. -/
theorem safety (h : WF [] none a) (r : Red a b) (t : Trace a i (lam m v)) :
    ∃ j l u, j ≤ i ∧ Trace b j (lam l u) ∧ Red (lam m v) (lam l u) := by
  obtain ⟨j, l, u, run⟩ := termination_run h r t
  obtain ⟨_, z⟩ := r.counted
  obtain ⟨_, _, _, le, pre, tail⟩ := rearrange h (z.append run.counted) t
  obtain ⟨_, _, rfl⟩ := tail.value (pre.red.wf h).closed
  obtain ⟨bound, eq⟩ := pre.result h t
  exact ⟨j, l, u, by omega, run, eq ▸ tail.red⟩

/-- B.18. -/
theorem termination (h : WF [] none a) (r : Red a b) (t : Cost a i) :
    ∃ j, Cost b j := by
  obtain ⟨_, _, run⟩ := (trace_cost _ _).mp t
  obtain ⟨_, _, _, _, tr, _⟩ := safety h r run
  exact ⟨_, (trace_cost _ _).mpr ⟨_, _, tr⟩⟩

/-- Repair of 4.6 using the premise needed to apply Theorem 4.5. -/
theorem safe_app {x} (h : WF [] none (app a x)) (r : Red a b)
    (t : Cost (app a x) i) : ∃ j, j ≤ i ∧ Cost (app b x) j := by
  obtain ⟨_, _, run⟩ := (trace_cost _ _).mp t
  obtain ⟨_, _, _, le, tr, _⟩ := safety h (r.map (fun f => app f x) SSR.left) run
  exact ⟨_, le, (trace_cost _ _).mpr ⟨_, _, tr⟩⟩

end Affine

end Papers.jones_optimal_partial_evaluation
