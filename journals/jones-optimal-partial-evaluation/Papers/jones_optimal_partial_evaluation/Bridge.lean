module

public import Papers.jones_optimal_partial_evaluation.ChurchStrong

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

/-- Section 5 partial specialization, with an actual reduction to an irreducible tree. -/
@[expose] def Residual (f x t : Term) :=
  ∃ a, Normalizes (.app f x) a ∧ erase a = t

theorem normal_unique {a b e} (he : Ground e) (ha : Normalizes e a) (hb : Normalizes e b) :
    a = b :=
  unique ⟨_, (annotate_wf he).closed (fun _ => many)⟩ ha.1 hb.1 ha.2 hb.2

/- Adapted from the checks in PR #16, issuecomment-7823832648 (@jtheory). -/
/-- `⟨⟩;⟨⟩ ⊢ e` is enough. The argument only has to be closed. Its annotation is
irrelevant because CBV cost ignores annotations (Lemma 5.1). -/
theorem cor46_intended {e e' x : A} {i : Nat} (he : WF [] none e) (r : Red e e')
    (hx : Ground (erase x)) (t : Cost (app e x) i) :
    ∃ j, j ≤ i ∧ Cost (app e' x) j := by
  have t' : Cost (app e (annotate (erase x))) i := by
    apply (cost_iff _ _).mpr
    simpa only [erase, erase_annotate] using (cost_iff _ _).mp t
  obtain ⟨j, hj, c⟩ := safe_app (.apply (.left none) he (annotate_wf hx)) r t'
  refine ⟨j, hj, (cost_iff _ _).mpr ?_⟩
  simpa only [erase, erase_annotate] using (cost_iff _ _).mp c

/-- Page 41 argument for closed source and input, with NF represented by its graph. -/
theorem bridge {u q p d t : Term} (h : Ground (.app u q)) (hd : Ground d)
    (s : Specializes (.app u q) p) (hn : Residual u q t) :
    NoSlowerCBV (.app t d) (.app p d) := by
  obtain ⟨a, ra, rfl⟩ := s
  obtain ⟨b, ⟨rb, nb⟩, rfl⟩ := hn
  have wf := annotate_wf h
  obtain ⟨z, az, bz⟩ := confluent ⟨_, wf.closed (fun _ => many)⟩ ra rb
  have ab : Red a b := by
    generalize z.raw = c at az bz
    cases bz with
    | refl => exact az
    | cons step _ => exact (nb _ step).elim
  intro n run
  have start : Cost (.app a (annotate d)) n := by
    apply (cost_iff _ _).mpr
    simpa only [erase, erase_annotate] using run
  obtain ⟨j, hj, r⟩ := cor46_intended (ra.wf wf) ab (by rwa [erase_annotate]) start
  refine ⟨j, hj, ?_⟩
  simpa only [erase, erase_annotate] using (cost_iff _ _).mp r

private theorem pre_closed (p : Term) (i k : Nat) (h : uses (i+k) p = 0) :
    uses (i+k+2) (Church.pre k p) = 0 := by
  induction p generalizing k with
  | var j =>
    simp only [uses, Church.pre] at *
    repeat' first | omega | split at h | split
  | lam a ih =>
    have e : uses (i+(k+1)) a = 0 := by
      change uses (i+k+1) a = 0
      simp only [uses] at h
      omega
    have g := ih (k+1) e
    rw [show i+(k+1)+2 = i+k+2+1 by omega] at g
    simp only [Church.pre, uses, g, show k+1 ≠ i+k+2 by omega, ↓reduceIte, Nat.mul_zero]
  | app a b ih jh =>
    simp only [uses] at h
    simp [Church.pre, call, uses, ih k (by omega), jh k (by omega), show k ≠ i+k+2 by omega]

theorem church_ground {p} (h : Ground p) : Ground (.app Church.u (Church.rep p)) := by
  intro i
  have e := pre_closed p i 0 (h i)
  simp only [Nat.add_zero] at e
  simp only [Church.u, Church.rep, Church.ident, call, uses, e, Nat.zero_ne_add_one,
    ↓reduceIte, Nat.add_zero, Nat.mul_zero]

/-- Closed-input cost consequence of 5.4. This makes no claim that mix terminates. -/
theorem church_cost {p d t} (hp : Ground p) (hd : Ground d)
    (h : Residual Church.u (Church.rep p) t) :
    NoSlowerCBV (.app t d) (.app p d) :=
  bridge (church_ground hp) hd (church_strong p) h

end Affine

end Papers.jones_optimal_partial_evaluation
