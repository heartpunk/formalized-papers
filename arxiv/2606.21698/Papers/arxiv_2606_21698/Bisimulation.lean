module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic SOS
and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Semantics
public import Papers.arxiv_2606_21698.Products

public section

namespace Papers.arxiv_2606_21698

variable {L : Language} {D : Specification L} {v : State L}

/-- A tuple in the premise product witnesses that every child can step.
This also applies to derivations with unsatisfiable path conditions. -/
theorem symbolic_enabled {p : Program L} {σ : Store L} {φ : Condition L} {y : Symbolic L}
    (h : symbolic D p σ φ y) : Enabled p := by
  induction p generalizing y with
  | stop => exact False.elim h
  | node f args ih =>
    rw [symbolic] at h
    obtain ⟨_, _, hs, _⟩ := h
    exact fun i => ih i (hs i)

/-- A feasible outcome identifies the concrete rule and all premise outcomes.
No feasibility assumption on the input is needed in this direction. -/
theorem symbolic_correct (D : Specification L) (p : Program L) (σ : Store L) (φ : Condition L)
    (v : State L) (y : Symbolic L) (step : symbolic D p σ φ y) (hy : Feasible v y) :
    truth v φ = true ∧ concrete D p (after L.alg v σ) (symbolic_enabled step) = realize v y := by
  induction p generalizing y with
  | stop => exact False.elim step
  | node f args ih =>
    unfold symbolic at step
    obtain ⟨out, b, h, rfl⟩ := step
    obtain ⟨hφ, rfl, valid⟩ := (feasible_rule D f args σ φ out b v).mp hy
    have matched := funext fun i => (ih i (out i) (h i) (valid i)).2
    rw [concrete, matched, realize_rule]
    exact ⟨hφ, rfl⟩

/-- Match each premise at the same input, then choose the trigger evaluated by the
concrete machine. Only a finite tuple of witnesses is needed. -/
theorem symbolic_complete (D : Specification L) (p : Program L) (σ : Store L)
    (φ : Condition L) (v : State L) (hp : Enabled p) (hφ : truth v φ = true) :
    ∃ y, symbolic D p σ φ y ∧ Feasible v y ∧
      realize v y = concrete D p (after L.alg v σ) hp := by
  induction p with
  | stop => exact False.elim hp
  | node f args ih =>
    obtain ⟨out, h⟩ := choose_fin (fun i y => symbolic D (args i) σ φ y ∧ Feasible v y ∧
      realize v y = concrete D (args i) (after L.alg v σ) (hp i)) (fun i => ih i (hp i))
    let b := truth (after L.alg v σ) (D.guard f)
    refine ⟨applySymbolic D f args σ φ out b, ?_, ?_, ?_⟩
    · rw [symbolic]
      exact ⟨out, b, fun i => (h i).1, rfl⟩
    · exact (feasible_rule D f args σ φ out b v).mpr ⟨hφ, rfl, fun i => (h i).2.1⟩
    · rw [realize_rule, concrete, funext fun i => (h i).2.2]

variable {x y : Symbolic L} {c : Concrete L}

/-- A feasible symbolic step realizes a concrete step and preserves input feasibility. -/
theorem step_correct (h : SStep D x y) (hy : Feasible v y) :
    Feasible v x ∧ CStep D (realize v x) (realize v y) := by
  obtain ⟨hx, matchStep⟩ := symbolic_correct D x.prog x.store x.pc v y h hy
  exact ⟨hx, symbolic_enabled h, matchStep⟩

/-- Every concrete step lifts from each feasible representation of its input. -/
theorem step_complete (hx : Feasible v x) (h : CStep D (realize v x) c) :
    ∃ y, SStep D x y ∧ Feasible v y ∧ realize v y = c := by
  obtain ⟨hp, rfl⟩ := h
  exact symbolic_complete D x.prog x.store x.pc v hp hx

/-- Definition 8 for arbitrary concrete and symbolic systems. The relation concerns the
programs, while the initial valuation mediates between the two stores at both ends. -/
@[expose] def Syncrete (C : Concrete L → Concrete L → Prop)
    (S : Symbolic L → Symbolic L → Prop)
    (R : Program L → Program L → Prop) : Prop :=
  ∀ (v : State L) (x : Symbolic L) (p : Program L), Feasible v x → R p x.prog →
    (∀ d, C ⟨p, after L.alg v x.store⟩ d →
      ∃ z, S x z ∧ d.store = after L.alg v z.store ∧ R d.prog z.prog ∧ Feasible v z) ∧
    (∀ z, S x z → Feasible v z →
      ∃ q, C ⟨p, after L.alg v x.store⟩ ⟨q, after L.alg v z.store⟩ ∧ R q z.prog)

/-- Theorem 1. Identity is a syncrete bisimulation, including at termination. -/
theorem identity_bisimulation (D : Specification L) : Syncrete (CStep D) (SStep D) Eq := by
  intro v x p hx hp
  subst p
  constructor
  · intro d hd
    obtain ⟨z, step, hz, rfl⟩ := step_complete hx hd
    exact ⟨z, step, rfl, rfl, hz⟩
  · intro z step hz
    exact ⟨z.prog, (step_correct step hz).2, rfl⟩

end Papers.arxiv_2606_21698
