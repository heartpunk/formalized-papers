module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Recursion

public section

namespace Papers.symbolic_execution_formally_explained.Recursion

variable {L : Signature} {G U P : Type}

/-- The action V • Δ of §3 evaluates the local substitution in each suspended frame,
using the same initial valuation throughout. It preserves all return continuations. -/
@[expose] def realizeStack (v : G ⊕ U → L.V)
    (stack : List ((U → Expr L (G ⊕ U)) × Code L G U P)) :
    List ((U → L.V) × Code L G U P) :=
  stack.map fun frame => (denote v frame.1, frame.2)

/-- Realize both the entire stack and the shared global store. -/
@[expose] def realize (v : G ⊕ U → L.V) (x : Symbolic L G U P) : Concrete L G U P :=
  ⟨realizeStack v x.stack, denote v x.globals⟩

/-- A caller passes values for all parameters, evaluated before entering the callee. -/
theorem actuals (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U))
    (τ args : U → Expr L (G ⊕ U)) :
    denote v (fun i => (args i).subst (Sum.elim σ τ)) =
      fun i => (args i).eval (Sum.elim (denote v σ) (denote v τ)) :=
  funext fun i => (substitution v σ τ (args i)).symm

private theorem positive (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U))
    (τ : U → Expr L (G ⊕ U)) (φ b : Cond L (G ⊕ U)) :
    (Cond.conj φ (b.subst (Sum.elim σ τ))).eval v = true ↔
      φ.eval v = true ∧ b.eval (Sum.elim (denote v σ) (denote v τ)) = true := by
  rw [guard_substitution, Cond.eval, Bool.and_eq_true]

private theorem negative (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U))
    (τ : U → Expr L (G ⊕ U)) (φ b : Cond L (G ⊕ U)) :
    (Cond.conj φ (.neg (b.subst (Sum.elim σ τ)))).eval v = true ↔
      φ.eval v = true ∧ b.eval (Sum.elim (denote v σ) (denote v τ)) = false := by
  rw [guard_substitution, Cond.eval, Cond.eval, Bool.and_eq_true, Bool.not_eq_true']

variable [DecidableEq G] [DecidableEq U]
variable {D : Decl L G U P} {v : G ⊕ U → L.V} {x y : Symbolic L G U P} {c : Concrete L G U P}

/-- A feasible symbolic step has a feasible predecessor and realizes a concrete step. -/
theorem step_correct (step : SStep D x y) (h : y.pc.eval v = true) :
    x.pc.eval v = true ∧ CStep D (realize v x) (realize v y) := by
  cases step with
  | @setG τ k rest σ φ a e =>
    refine ⟨h, ?_⟩
    simp only [realize, realizeStack, List.map_cons, (assignment v σ τ e).1]
    exact .setG
  | @setL τ k rest σ φ u e =>
    refine ⟨h, ?_⟩
    simp only [realize, realizeStack, List.map_cons, (assignment v σ τ e).2]
    exact .setL
  | call =>
    refine ⟨h, ?_⟩
    simp only [realize, realizeStack, List.map_cons, actuals]
    exact .call
  | ret => exact ⟨h, .ret⟩
  | @branchT τ k rest σ φ b yes no =>
    obtain ⟨valid, hg⟩ := (positive v σ τ φ b).mp h
    exact ⟨valid, .branchT hg⟩
  | @branchF τ k rest σ φ b yes no =>
    obtain ⟨valid, hg⟩ := (negative v σ τ φ b).mp h
    exact ⟨valid, .branchF hg⟩
  | @loopT τ k rest σ φ b body =>
    obtain ⟨valid, hg⟩ := (positive v σ τ φ b).mp h
    exact ⟨valid, .loopT hg⟩
  | @loopF τ k rest σ φ b body =>
    obtain ⟨valid, hg⟩ := (negative v σ τ φ b).mp h
    exact ⟨valid, .loopF hg⟩

/-- Each concrete step from the realization lifts to a feasible symbolic successor. -/
theorem step_complete (h : x.pc.eval v = true) (step : CStep D (realize v x) c) :
    ∃ z, SStep D x z ∧ z.pc.eval v = true ∧ realize v z = c := by
  obtain ⟨stack, σ, φ⟩ := x
  cases stack with
  | nil => cases step
  | cons frame rest =>
    obtain ⟨τ, k⟩ := frame
    change CStep D ⟨(denote v τ, k) :: realizeStack v rest, denote v σ⟩ c at step
    cases step with
    | @setG _ _ _ _ a e =>
      refine ⟨_, .setG, h, ?_⟩
      simp only [realize, realizeStack, List.map_cons, (assignment v σ τ e).1]
    | @setL _ _ _ _ u e =>
      refine ⟨_, .setL, h, ?_⟩
      simp only [realize, realizeStack, List.map_cons, (assignment v σ τ e).2]
    | call =>
      refine ⟨_, .call, h, ?_⟩
      simp only [realize, realizeStack, List.map_cons, actuals]
    | ret => exact ⟨_, .ret, h, rfl⟩
    | branchT hg => exact ⟨_, .branchT, (positive v σ τ φ _).mpr ⟨h, hg⟩, rfl⟩
    | branchF hg => exact ⟨_, .branchF, (negative v σ τ φ _).mpr ⟨h, hg⟩, rfl⟩
    | loopT hg => exact ⟨_, .loopT, (positive v σ τ φ _).mpr ⟨h, hg⟩, rfl⟩
    | loopF hg => exact ⟨_, .loopF, (negative v σ τ φ _).mpr ⟨h, hg⟩, rfl⟩

/-- Correctness from any starting configuration, including a return to an empty stack. -/
theorem realize_run (run : Star (SStep D) x y) (last : y.pc.eval v = true) :
    Star (CStep D) (realize v x) (realize v y) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨h, cstep⟩ := step_correct step last
    exact .tail (ih h) cstep

/-- Completeness from any feasible starting configuration, including an empty final stack. -/
theorem lift_run (h : x.pc.eval v = true) (run : Star (CStep D) (realize v x) c) :
    ∃ z, Star (SStep D) x z ∧ z.pc.eval v = true ∧ realize v z = c := by
  induction run with
  | refl => exact ⟨x, .refl _, h, rfl⟩
  | tail _ step ih =>
    obtain ⟨y, prefixRun, hy, rfl⟩ := ih
    obtain ⟨z, sstep, hz, eq⟩ := step_complete hy step
    exact ⟨z, .tail prefixRun sstep, hz, eq⟩

/-- Theorem 3.5. An initial valuation satisfying the final condition recovers all frames.
The correspondence itself works even when the main statement mentions local variables. -/
theorem correctness (g : G → L.V) (l : U → L.V) {s k : Code L G U P}
    {τ : U → Expr L (G ⊕ U)} {rest : List ((U → Expr L (G ⊕ U)) × Code L G U P)}
    {σ : G → Expr L (G ⊕ U)} {φ : Cond L (G ⊕ U)}
    (run : Star (SStep D) (initial s) ⟨(τ, k) :: rest, σ, φ⟩)
    (last : φ.eval (Sum.elim g l) = true) :
    Star (CStep D) (start s g l)
      ⟨(denote (Sum.elim g l) τ, k) :: realizeStack (Sum.elim g l) rest,
       denote (Sum.elim g l) σ⟩ :=
  realize_run run last

/-- Theorem 3.6. The symbolic path witnesses the active local values, every suspended
frame and the final global valuation. No restriction on the initial code is necessary. -/
theorem completeness {g g' : G → L.V} {l l' : U → L.V} {s k : Code L G U P}
    {rest : List ((U → L.V) × Code L G U P)}
    (run : Star (CStep D) (start s g l) ⟨(l', k) :: rest, g'⟩) :
    let v := Sum.elim g l
    ∃ τ stack σ φ, Star (SStep D) (initial s) ⟨(τ, k) :: stack, σ, φ⟩ ∧
      φ.eval v = true ∧ rest = realizeStack v stack ∧
      l' = denote v τ ∧ g' = denote v σ := by
  intro v
  obtain ⟨⟨stack, σ, φ⟩, sym, valid, matched⟩ :=
    lift_run (x := initial s) (v := v) (D := D) rfl run
  cases stack with
  | nil => simp [realize, realizeStack] at matched
  | cons frame tail =>
    obtain ⟨τ, k'⟩ := frame
    simp only [realize, realizeStack, List.map_cons, Concrete.mk.injEq, List.cons.injEq,
      Prod.mk.injEq] at matched
    obtain ⟨⟨⟨hτ, rfl⟩, ht⟩, hσ⟩ := matched
    exact ⟨τ, tail, σ, φ, sym, valid, ht.symm, hτ.symm, hσ.symm⟩

end Papers.symbolic_execution_formally_explained.Recursion
