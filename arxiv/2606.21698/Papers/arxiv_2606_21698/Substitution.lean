module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes state and
meta-substitution, including Lemmas 1 and 2. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.arxiv_2606_21698

variable {Op X Y V : Type} {ar : Op → Nat}

/-- Section 3. An interpretation of each operation on a tuple of its given arity. -/
abbrev Algebra {O : Type} (arity : O → Nat) (A : Type) :=
  (o : O) → (Fin (arity o) → A) → A

/-- Free expressions over variables in X. Nullary symbols represent constants. -/
inductive Expr {O : Type} (arity : O → Nat) (X : Type) where
  | var (x : X)
  | app (o : O) (args : Fin (arity o) → Expr arity X)

/-- Evaluate an expression by extending a valuation on its leaves. -/
@[expose] def Expr.eval (a : Algebra ar V) (s : X → V) : Expr ar X → V
  | .var x => s x
  | .app o args => a o fun i => (args i).eval a s

/-- Simultaneously replace each leaf by an expression over the new variable set. -/
@[expose] def Expr.subst (σ : X → Expr ar Y) : Expr ar X → Expr ar Y
  | .var x => σ x
  | .app o args => .app o fun i => (args i).subst σ

/-- Definition 5. Interpret a symbolic state as a concrete state transformer. -/
@[expose] def after (a : Algebra ar V) (s : Y → V) (σ : X → Expr ar Y) : X → V :=
  fun x => (σ x).eval a s

/-- Lemma 1(i), allowing the two variable sets to differ for use in Lemma 2. -/
theorem eval_after (a : Algebra ar V) (s : Y → V) (σ : X → Expr ar Y) (t : Expr ar X) :
    Expr.eval a (after a s σ) t = Expr.eval a s (Expr.subst σ t) := by
  induction t with
  | var => rfl
  | app o args ih =>
    simp only [Expr.eval, Expr.subst]
    exact congrArg (a o) (funext ih)

variable {Pred Logic : Type} {pa : Pred → Nat} {la : Logic → Nat}

/-- Section 3. Atomic predicates applied to terms, closed under truth-table operations. -/
inductive Formula {O P L : Type} (arity : O → Nat) (predArity : P → Nat)
    (logicArity : L → Nat) (X : Type) where
  | atom (p : P) (args : Fin (predArity p) → Expr arity X)
  | op (l : L) (args : Fin (logicArity l) → Formula arity predArity logicArity X)

/-- Interpret a predicate on the tuple of values computed for its arguments. -/
abbrev Predicates {P : Type} (arity : P → Nat) (A : Type) :=
  (p : P) → (Fin (arity p) → A) → Bool

/-- Two-valued semantics for arbitrary predicates and logical operators. -/
@[expose] def Formula.eval (a : Algebra ar V) (r : Predicates pa V)
    (l : Algebra la Bool) (s : X → V) : Formula ar pa la X → Bool
  | .atom p args => r p fun i => (args i).eval a s
  | .op o args => l o fun i => (args i).eval a r l s

/-- Substitute in the expressions at the leaves of a Boolean formula. -/
@[expose] def Formula.subst (σ : X → Expr ar Y) : Formula ar pa la X → Formula ar pa la Y
  | .atom p args => .atom p fun i => (args i).subst σ
  | .op o args => .op o fun i => (args i).subst σ

/-- Evaluation after substitution preserves the entire Boolean truth value. -/
theorem formula_eval_after (a : Algebra ar V) (r : Predicates pa V) (l : Algebra la Bool)
    (s : Y → V) (σ : X → Expr ar Y) (b : Formula ar pa la X) :
    b.eval a r l (after a s σ) = (b.subst σ).eval a r l s := by
  induction b with
  | atom p args =>
    simp only [Formula.eval, Formula.subst]
    exact congrArg (r p) (funext fun i => eval_after a s σ (args i))
  | op o args ih =>
    simp only [Formula.eval, Formula.subst]
    exact congrArg (l o) (funext ih)

/-- Lemma 1(ii). The state after σ satisfies b iff the input satisfies σ(b). -/
theorem satisfies_after (a : Algebra ar V) (r : Predicates pa V) (l : Algebra la Bool)
    (s : X → V) (σ : X → Expr ar X) (b : Formula ar pa la X) :
    b.eval a r l (after a s σ) = true ↔ (b.subst σ).eval a r l s = true := by
  rw [formula_eval_after]

end Papers.arxiv_2606_21698
