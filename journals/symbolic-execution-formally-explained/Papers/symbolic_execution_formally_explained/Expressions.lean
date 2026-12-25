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

public section

namespace Papers.symbolic_execution_formally_explained

/-- Section 2. Named operators with total interpretations, including nullary constants.
Tests have Boolean results. Boolean combinations of tests are represented by `Cond`. -/
structure Signature where
  /-- The domain of values. -/
  V : Type
  /-- Symbols of the value-producing operations. -/
  F : Type
  /-- Number of operands of each operation. -/
  ar : F → Nat
  /-- Interpretation of each operation. -/
  op : (f : F) → (Fin (ar f) → V) → V
  /-- Symbols of the primitive tests. -/
  P : Type
  /-- Number of operands of each test. -/
  pa : P → Nat
  /-- Interpretation of each test. -/
  test : (p : P) → (Fin (pa p) → V) → Bool

/-- Value expressions over the variables X. The signature fixes each argument count. -/
inductive Expr (L : Signature) (X : Type) where
  | var (x : X)
  | app (f : L.F) (args : Fin (L.ar f) → Expr L X)

/-- Boolean expressions, used for both program guards and symbolic path conditions. -/
inductive Cond (L : Signature) (X : Type) where
  | top
  | atom (p : L.P) (args : Fin (L.pa p) → Expr L X)
  | neg (b : Cond L X)
  | conj (a b : Cond L X)

variable {L : Signature} {X A : Type}

/-- Evaluate a term in a valuation. -/
@[expose] def Expr.eval : Expr L X → (X → L.V) → L.V
  | .var x, v => v x
  | .app f args, v => L.op f fun i => (args i).eval v

/-- Apply a simultaneous substitution once at the leaves. -/
@[expose] def Expr.subst : Expr L X → (X → Expr L X) → Expr L X
  | .var x, σ => σ x
  | .app f args, σ => .app f fun i => (args i).subst σ

/-- Evaluate a Boolean expression in a valuation. -/
@[expose] def Cond.eval : Cond L X → (X → L.V) → Bool
  | .top, _ => true
  | .atom p args, v => L.test p fun i => (args i).eval v
  | .neg b, v => !(b.eval v)
  | .conj a b, v => a.eval v && b.eval v

/-- Simultaneous substitution in a Boolean expression. -/
@[expose] def Cond.subst : Cond L X → (X → Expr L X) → Cond L X
  | .top, _ => .top
  | .atom p args, σ => .atom p fun i => (args i).subst σ
  | .neg b, σ => .neg (b.subst σ)
  | .conj a b, σ => .conj (a.subst σ) (b.subst σ)

/-- The valuation V ∘ σ of Section 2. -/
@[expose] def after (v : X → L.V) (σ : X → Expr L X) : X → L.V :=
  fun x => (σ x).eval v

/-- Lemma 2.1. Evaluation in V ∘ σ agrees with evaluating the substituted term in V. -/
theorem eval_after (v : X → L.V) (σ : X → Expr L X) (e : Expr L X) :
    e.eval (after v σ) = (e.subst σ).eval v := by
  induction e with
  | var => rfl
  | app f args ih =>
    simp only [Expr.eval, Expr.subst]
    exact congrArg (L.op f) (funext ih)

/-- Lemma 2.1 for the Boolean expressions tested by choice and iteration. -/
theorem cond_after (v : X → L.V) (σ : X → Expr L X) (b : Cond L X) :
    b.eval (after v σ) = (b.subst σ).eval v := by
  induction b with
  | top => rfl
  | atom p args =>
    simp only [Cond.eval, Cond.subst]
    exact congrArg (L.test p) (funext fun i => eval_after v σ (args i))
  | neg b ih => exact congrArg Bool.not ih
  | conj a b i j => simp only [Cond.eval, Cond.subst, i, j]

/-- Updating at x leaves all other variables untouched. -/
@[expose] def update [DecidableEq X] (g : X → A) (x : X) (a : A) : X → A :=
  fun y => if y = x then a else g y

/-- Corollary 2.2. Assignment agrees in every component of the resulting store. -/
theorem assignment [DecidableEq X] (v : X → L.V) (σ : X → Expr L X) (x : X)
    (e : Expr L X) :
    after v (update σ x (e.subst σ)) = update (after v σ) x (e.eval (after v σ)) := by
  funext y
  rw [eval_after]
  unfold after update
  by_cases h : y = x <;> simp only [h, ↓reduceIte]

/-- Finite computations, including zero steps. Induction exposes the last step. -/
inductive Star {A : Type _} (R : A → A → Prop) : A → A → Prop where
  | refl (x : A) : Star R x x
  | tail {x y z : A} (steps : Star R x y) (step : R y z) : Star R x z

end Papers.symbolic_execution_formally_explained
