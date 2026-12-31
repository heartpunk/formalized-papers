module

/- Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
Branching Bisimulation Learning, CAV 2025, pp. 161–184.
https://doi.org/10.1007/978-3-031-98685-7_8
© The Authors 2025, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.branching_bisimulation_learning.Learning

@[expose] public section

namespace Papers.branching_bisimulation_learning

variable {S : Type} {k m : Nat}

/-- Definition 6, with class indices fixed independently of parameters. -/
inductive Tree (Θ S : Type) (m : Nat) where
  | leaf (c : Fin m)
  | node (test : Θ → S → Bool) (yes no : Tree Θ S m)

/-- A true test descends left. -/
def Tree.run {Θ : Type} (tree : Tree Θ S m) (θ : Θ) (s : S) : Fin m :=
  match tree with
  | .leaf c => c
  | .node test yes no => if test θ s then yes.run θ s else no.run θ s

/-- Only inhabited fibers denote classes in Definition 3. -/
def ClassOf (f : S → Fin m) := {c : Fin m // ∃ s, f s = c}

/-- Initial quotient classes, also equation 18. -/
def initial (f : S → Fin m) (I : S → Prop) (c : Fin m) : Prop :=
  ∃ s, f s = c ∧ I s

/-- Definition 3 on class names. Restrict to inhabited names for the quotient. -/
def abstractStep (edge : S → S → Prop) (f : S → Fin m) (c d : Fin m) : Prop :=
  if c = d then ∀ s, f s = c → ∃ t, edge s t ∧ f t = c
  else ∃ s t, f s = c ∧ edge s t ∧ f t = d

/-- Query semantics, equations 16–17. A self-loop requires unsatisfiability. -/
def query (σ : S → Fin k → S) (f : S → Fin m) (c d : Fin m) : Prop :=
  if c = d then ¬ ∃ s, f s = c ∧ ∀ i, f (σ s i) ≠ c
  else ∃ s, f s = c ∧ ∃ i, f (σ s i) = d

/-- Exact extraction for every pair, including the divergence-sensitive case. -/
theorem extraction (σ : S → Fin k → S) (f : S → Fin m) (c d : Fin m) :
    query σ f c d ↔ abstractStep (edgeOf σ) f c d := by
  unfold query abstractStep
  by_cases eq : c = d
  · rw [ite_eq_left eq, ite_eq_left eq]
    constructor
    · intro no s hs
      by_cases hit : ∃ i, f (σ s i) = c
      · obtain ⟨i, hi⟩ := hit
        exact ⟨_, ⟨i, rfl⟩, hi⟩
      exact False.elim (no ⟨s, hs, fun i h => hit ⟨i, h⟩⟩)
    rintro h ⟨s, hs, bad⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h s hs
    exact bad i hi
  rw [ite_eq_right eq, ite_eq_right eq]
  constructor
  · rintro ⟨s, hs, i, hi⟩
    exact ⟨s, _, hs, ⟨i, rfl⟩, hi⟩
  rintro ⟨s, _, hs, ⟨i, rfl⟩, hi⟩
  exact ⟨s, hs, i, hi⟩
end Papers.branching_bisimulation_learning
