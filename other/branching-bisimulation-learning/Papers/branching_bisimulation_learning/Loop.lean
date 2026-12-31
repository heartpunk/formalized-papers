module

/- Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
Branching Bisimulation Learning, CAV 2025, pp. 161–184.
https://doi.org/10.1007/978-3-031-98685-7_8
© The Authors 2025, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.branching_bisimulation_learning.Quotient

@[expose] public section

namespace Papers.branching_bisimulation_learning

variable {S Θ H : Type} {k m : Nat}

/-- Equation 12 on one pair. -/
def accepts (σ : S → Fin k → S) (f : S → Fin m) (r : S → S → Nat)
    (z : S × S) : Bool :=
  decide (f z.1 = f z.2 → ∀ i, (∃ j, f (σ z.1 i) = f (σ z.2 j)) ∨
    (f z.1 = f (σ z.1 i) ∧ r (σ z.1 i) (σ z.1 i) < r z.1 z.1) ∨
    ∃ j, f z.2 = f (σ z.2 j) ∧ r (σ z.1 i) (σ z.2 j) < r (σ z.1 i) z.2)

theorem accepts_iff (σ : S → Fin k → S) (f : S → Fin m) (r : S → S → Nat)
    (s t : S) : accepts σ f r (s,t) ↔
      (f s = f t → psi σ (fun x y => f x = f y) r s t) :=
  decide_eq_true_iff

/-- Figure 3, parameterized by a solver for equation 12 and a counterexample
search for equation 14. Fuel bounds iterations only, never the validity domain. -/
def loop (learn : List (S × S) → Option (Θ × H)) (verify : Θ × H → Option (S × S)) :
    Nat → List (S × S) → Option (Θ × H)
  | 0, _ => none
  | n+1, samples => match learn samples with
    | none => none
    | some params => match verify params with
      | none => some params
      | some pair => loop learn verify n (pair :: samples)

/-- No assumption about the learner is needed for soundness. -/
theorem checked (learn : List (S × S) → Option (Θ × H))
    (verify : Θ × H → Option (S × S)) (fuel : Nat) (samples : List (S × S))
    (p : Θ × H) (h : loop learn verify fuel samples = some p) : verify p = none := by
  induction fuel generalizing samples with
  | zero => contradiction
  | succ n ih =>
    rw [loop] at h
    cases hl : learn samples with
    | none => simp [hl] at h
    | some q =>
      cases hv : verify q with
      | none => simp [hl, hv] at h; exact h ▸ hv
      | some z => exact ih (z :: samples) (by simpa [hl, hv] using h)

/-- Successful synthesis yields Definition 4 when absence of a counterexample
really excludes violations over the entire state space. -/
theorem sound (σ : S → Fin k → S) (f : Θ → S → Fin m) (r : H → S → S → Nat)
    {obs : S → S → Prop} (labels : ∀ θ s t, f θ s = f θ t → obs s t)
    (learn : List (S × S) → Option (Θ × H)) (verify : Θ × H → Option (S × S))
    (complete : ∀ p, verify p = none → ∀ s t, accepts σ (f p.1) (r p.2) (s,t))
    (fuel : Nat) (samples : List (S × S)) (p : Θ × H)
    (ok : loop learn verify fuel samples = some p) :
    Bisim (edgeOf σ) (fun s t => f p.1 s = f p.1 t) obs :=
  corollaryOne f r labels p.1 p.2 fun s t =>
    (accepts_iff _ _ _ s t).mp (complete p (checked learn verify fuel samples p ok) s t)

/-- Solve the learner query by enumeration over a supplied finite parameter list. -/
def search (σ : S → Fin k → S) (f : Θ → S → Fin m) (r : H → S → S → Nat)
    (params : List (Θ × H)) (samples : List (S × S)) : Option (Θ × H) :=
  params.find? fun p => samples.all (accepts σ (f p.1) (r p.2))

/-- The verifier search over a list can certify an infinite system only
if a separate argument proves the list catches every invalid candidate. -/
def challenge (σ : S → Fin k → S) (f : Θ → S → Fin m) (r : H → S → S → Nat)
    (pairs : List (S × S)) (p : Θ × H) : Option (S × S) :=
  pairs.find? fun z => !(accepts σ (f p.1) (r p.2) z)

/-- A counterexample to a fitted candidate must be fresh. -/
theorem fresh (σ : S → Fin k → S) (f : Θ → S → Fin m) (r : H → S → S → Nat)
    (params : List (Θ × H)) (samples pairs : List (S × S)) (p : Θ × H) (z : S × S)
    (fit : search σ f r params samples = some p)
    (bad : challenge σ f r pairs p = some z) : z ∉ samples := by
  intro mem
  unfold search at fit
  unfold challenge at bad
  have all := List.find?_some fit
  have good := List.all_eq_true.mp all z mem
  have fail := List.find?_some bad
  simp [good] at fail
end Papers.branching_bisimulation_learning
