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

public import Papers.symbolic_execution_formally_explained.Expressions

public section

namespace Papers.symbolic_execution_formally_explained.Basic

/-- The three possible heads A of a nonempty statement A ; S in Section 2.
Branch bodies and continuations are lists, with the empty list denoting termination. -/
inductive Head (L : Signature) (X : Type) where
  | assign (x : X) (e : Expr L X)
  | choice (b : Cond L X) (yes no : List (Head L X))
  | loop (b : Cond L X) (body : List (Head L X))

/-- Sequential composition is list concatenation. -/
abbrev Program (L : Signature) (X : Type) := List (Head L X)

/-- Concrete configurations contain the program still to be executed and its valuation. -/
structure Concrete (L : Signature) (X : Type) where
  /-- Remaining program. -/
  code : Program L X
  /-- Current valuation. -/
  store : X → L.V

/-- Symbolic configurations carry a substitution and a path condition on the initial store. -/
structure Symbolic (L : Signature) (X : Type) where
  /-- Remaining program. -/
  code : Program L X
  /-- Terms over the original variables. -/
  store : X → Expr L X
  /-- Constraints on input values. -/
  pc : Cond L X

variable {L : Signature} {X : Type}

/-- Interpret a symbolic configuration in the initial valuation. -/
@[expose] def realize (v : X → L.V) (s : Symbolic L X) : Concrete L X :=
  ⟨s.code, after v s.store⟩

/-- Initially every variable denotes itself and there are no constraints. -/
@[expose] def initial (p : Program L X) : Symbolic L X := ⟨p, .var, .top⟩

variable [DecidableEq X]

/-- Section 2. Concrete assignment evaluates its expression in the old store.
Choice and iteration inspect the current value of the guard. -/
inductive CStep : Concrete L X → Concrete L X → Prop where
  | assign {x e p v} :
      CStep ⟨.assign x e :: p, v⟩ ⟨p, update v x (e.eval v)⟩
  | yes {b a d p v} (h : b.eval v = true) :
      CStep ⟨.choice b a d :: p, v⟩ ⟨a ++ p, v⟩
  | no {b a d p v} (h : b.eval v = false) :
      CStep ⟨.choice b a d :: p, v⟩ ⟨d ++ p, v⟩
  | enter {b a p v} (h : b.eval v = true) :
      CStep ⟨.loop b a :: p, v⟩ ⟨a ++ .loop b a :: p, v⟩
  | exit {b a p v} (h : b.eval v = false) :
      CStep ⟨.loop b a :: p, v⟩ ⟨p, v⟩

/-- Section 2. Symbolic assignment substitutes before updating. The two branches of
each control construct record the substituted guard or its negation. -/
inductive SStep : Symbolic L X → Symbolic L X → Prop where
  | assign {x e p σ φ} :
      SStep ⟨.assign x e :: p, σ, φ⟩ ⟨p, update σ x (e.subst σ), φ⟩
  | yes {b a d p σ φ} :
      SStep ⟨.choice b a d :: p, σ, φ⟩ ⟨a ++ p, σ, .conj φ (b.subst σ)⟩
  | no {b a d p σ φ} :
      SStep ⟨.choice b a d :: p, σ, φ⟩ ⟨d ++ p, σ, .conj φ (.neg (b.subst σ))⟩
  | enter {b a p σ φ} :
      SStep ⟨.loop b a :: p, σ, φ⟩ ⟨a ++ .loop b a :: p, σ, .conj φ (b.subst σ)⟩
  | exit {b a p σ φ} :
      SStep ⟨.loop b a :: p, σ, φ⟩ ⟨p, σ, .conj φ (.neg (b.subst σ))⟩

variable {v : X → L.V} {s t : Symbolic L X} {c : Concrete L X}

/-- Realize the final step and recover satisfaction of its starting condition. -/
theorem step_correct (step : SStep s t) (h : t.pc.eval v = true) :
    s.pc.eval v = true ∧ CStep (realize v s) (realize v t) := by
  cases step with
  | assign =>
    simp only [realize, assignment]
    exact ⟨h, .assign⟩
  | yes | no | enter | exit =>
    simp only [Cond.eval, Bool.and_eq_true, Bool.not_eq_true', ← cond_after] at h
    exact ⟨h.1, by constructor <;> exact h.2⟩

/-- Every concrete step lifts to a symbolic step preserving input feasibility. -/
theorem step_complete (step : CStep (realize v s) c) (h : s.pc.eval v = true) :
    ∃ t, SStep s t ∧ t.pc.eval v = true ∧ c = realize v t := by
  obtain ⟨p, σ, φ⟩ := s
  change CStep ⟨p, after v σ⟩ c at step
  change φ.eval v = true at h
  cases step with
  | assign => exact ⟨_, .assign, h, by simp only [realize, assignment]⟩
  | yes hb => exact ⟨_, .yes, by simp only [Cond.eval, ← cond_after, hb, h, Bool.and_self], rfl⟩
  | no hb => exact ⟨_, .no, by simp only [Cond.eval, ← cond_after, hb, h, Bool.not_false,
      Bool.and_self], rfl⟩
  | enter hb => exact ⟨_, .enter, by simp only [Cond.eval, ← cond_after, hb, h, Bool.and_self], rfl⟩
  | exit hb => exact ⟨_, .exit, by simp only [Cond.eval, ← cond_after, hb, h, Bool.not_false,
      Bool.and_self], rfl⟩

/-- Correctness with an arbitrary starting substitution and path condition. -/
theorem steps_correct (run : Star SStep s t) (h : t.pc.eval v = true) :
    Star CStep (realize v s) (realize v t) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨valid, last⟩ := step_correct step h
    exact .tail (ih valid) last

/-- Completeness with an arbitrary feasible symbolic start. -/
theorem steps_complete (run : Star CStep (realize v s) c) (h : s.pc.eval v = true) :
    ∃ t, Star SStep s t ∧ t.pc.eval v = true ∧ c = realize v t := by
  induction run with
  | refl => exact ⟨s, .refl _, h, rfl⟩
  | tail _ step ih =>
    obtain ⟨t, path, valid, rfl⟩ := ih
    obtain ⟨u, last, final, eq⟩ := step_complete step valid
    exact ⟨u, .tail path last, final, eq⟩

/-- Theorem 2.3. Each input satisfying the final symbolic condition reaches the
same remaining program with exactly the values represented by the final substitution. -/
theorem correctness (p q : Program L X) (v : X → L.V) (σ : X → Expr L X) (φ : Cond L X)
    (run : Star SStep (initial p) ⟨q, σ, φ⟩) (h : φ.eval v = true) :
    Star CStep (Concrete.mk p v) ⟨q, after v σ⟩ :=
  steps_correct (v := v) run h

/-- Theorem 2.4. Every reachable concrete configuration has a symbolic representation
whose path condition holds in the original valuation. -/
theorem completeness (p q : Program L X) (v w : X → L.V)
    (run : Star CStep (Concrete.mk p v) ⟨q, w⟩) :
    ∃ σ φ, Star SStep (initial p) ⟨q, σ, φ⟩ ∧ φ.eval v = true ∧ w = after v σ := by
  obtain ⟨⟨r, σ, φ⟩, path, h, eq⟩ := steps_complete (s := initial p) (v := v) run rfl
  cases eq
  exact ⟨σ, φ, path, h, rfl⟩

/-- The postcondition test on p. 635 for the basic language. Quantifying
over every terminating symbolic path gives partial correctness for every
terminating concrete execution, without requiring a finite exploration. -/
theorem postcondition (p : Program L X) (ψ : Cond L X) :
    (∀ v w, Star CStep (Concrete.mk p v) ⟨[], w⟩ → ψ.eval w = true) ↔
    (∀ σ φ, Star SStep (initial p) ⟨[], σ, φ⟩ →
      ∀ v, φ.eval v = true → (ψ.subst σ).eval v = true) := by
  constructor
  · intro valid σ φ run v feasible
    rw [← cond_after]
    exact valid v _ (correctness p [] v σ φ run feasible)
  · intro valid v w run
    obtain ⟨σ, φ, path, feasible, rfl⟩ := completeness p [] v w run
    rw [cond_after]
    exact valid σ φ path v feasible

namespace Witness

/-- Our instance for exercising the Section 2 loop rules. Each Boolean is a constant,
and the single predicate tests the value of its argument. -/
abbrev flags : Signature where
  V := Bool
  F := Bool
  ar := fun _ => 0
  op := fun c _ => c
  P := Unit
  pa := fun _ => 1
  test := fun _ v => v 0

/-- Read the only variable as a Boolean guard. -/
@[expose] def guard : Cond flags Unit := .atom () fun _ => .var ()

/-- The program while x do x := false. -/
@[expose] def program : Program flags Unit :=
  [.loop guard [.assign () (.app false Fin.elim0)]]

/-- After the assignment the substitution sends the variable to the constant false. -/
@[expose] def cleared : Unit → Expr flags Unit :=
  update .var () ((Expr.app (L := flags) false Fin.elim0).subst .var)

/-- This path takes the body once and then leaves the loop. -/
@[expose] def once : Cond flags Unit :=
  .conj (.conj .top (guard.subst .var)) (.neg (guard.subst cleared))

/-- Both guard occurrences use the substitution in force when the guard is tested. -/
theorem symbolic_loop : Star SStep (initial program) ⟨[], cleared, once⟩ :=
  .tail (.tail (.tail (.refl _) .enter) .assign) .exit

/-- Exactly the initially true inputs satisfy the condition for one iteration. -/
theorem once_iff (v : Unit → Bool) : once.eval v = true ↔ v () = true := by
  change ((true && v ()) && !false) = true ↔ _
  simp

/-- Realize this path at a satisfying input. -/
theorem concrete_loop :
    Star CStep (Concrete.mk program fun _ => true) ⟨[], fun _ => false⟩ := by
  have h := correctness program [] (fun _ => true) cleared once symbolic_loop rfl
  have eq : after (fun _ => true) cleared = fun _ => false := by
    funext x
    cases x
    rfl
  rwa [eq] at h

end Witness

end Papers.symbolic_execution_formally_explained.Basic
