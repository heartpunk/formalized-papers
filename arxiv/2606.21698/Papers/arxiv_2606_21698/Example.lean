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

public import Papers.arxiv_2606_21698.MetaSubstitution

/-! # Symbolic states as concrete state transformers and meta-substitution for assignment -/

public section

namespace Papers.arxiv_2606_21698.Example

/-- Both examples use the same two program variables. -/
inductive Var where
  | x
  | y

/-- The fragment of integer arithmetic used in the examples. -/
inductive Op where
  | lit (n : Int)
  | mul
  | sub

/-- Literals are nullary. Multiplication and subtraction are binary. -/
@[expose] def arity : Op → Nat
  | .lit _ => 0
  | .mul | .sub => 2

/-- Interpret the operations over the integers. -/
@[expose] def integers : Algebra arity Int
  | .lit n, _ => n
  | .mul, args => args (0 : Fin 2) * args (1 : Fin 2)
  | .sub, args => args (0 : Fin 2) - args (1 : Fin 2)

/-- The expression `2 * x`. -/
@[expose] def doubleX : Expr arity Var :=
  .app .mul fun i : Fin 2 => if i.val = 0 then .app (.lit 2) Fin.elim0 else .var .x

/-- Form `0 - e` over either program variables or pairs with a state meta-variable. -/
@[expose] def negate {X : Type} (e : Expr arity X) : Expr arity X :=
  .app .sub fun i : Fin 2 => if i.val = 0 then .app (.lit 0) Fin.elim0 else e

/-- The symbolic state copies the original value of `x` to `y`. -/
@[expose] def symbolic : Var → Expr arity Var
  | .x => doubleX
  | .y => .var .x

/-- The initial state of the examples. -/
@[expose] def initial : Var → Int
  | .x => 21
  | .y => 0

/-- The concrete state just before the assignment. -/
@[expose] def transformed : Var → Int
  | .x => 42
  | .y => 21

/-- The two updates are simultaneous for every input state. -/
theorem transform (s : Var → Int) :
    after integers s symbolic .x = 2 * s .x ∧ after integers s symbolic .y = s .x :=
  ⟨rfl, rfl⟩

/-- The symbolic state sends `(21, 0)` to `(42, 21)`. -/
theorem transform_initial : after integers initial symbolic = transformed := by
  funext v
  cases v <;> rfl

private theorem subst_negate {X : Type} (σ : X → Expr arity Var) (e : Expr arity X) :
    Expr.subst σ (negate e) = negate (Expr.subst σ e) := by
  simp only [negate, Expr.subst]
  apply congrArg (@Expr.app Op arity Var .sub)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply congrArg (@Expr.app Op arity Var (.lit 0))
    funext k
    exact Fin.elim0 k
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl

/-- The Substitution Lemma evaluates the right-hand side of the assignment as `0 - 2 * x`. -/
theorem eval_negation :
    Expr.eval integers (after integers initial symbolic) (negate (.var .x)) = -42 :=
  calc
    _ = Expr.eval integers initial (Expr.subst symbolic (negate (.var .x))) :=
      eval_after integers initial symbolic _
    _ = Expr.eval integers initial (negate doubleX) :=
      congrArg (Expr.eval integers initial) (subst_negate symbolic (.var .x))
    _ = -42 := rfl

/-- The output of the assignment axiom for `x := 0 - x`, with one state meta-variable. -/
@[expose] def assignment : Var → Expr arity (Unit × Var)
  | .x => negate (.var ((), .x))
  | .y => .var ((), .y)

/-- The premise of Lemma 2 applies to the unique state meta-variable. -/
theorem assignment_occurs : OccursIn () assignment :=
  ⟨.y, .y, rfl⟩

/-- The Meta-Substitution Lemma relates both outputs, including the unchanged variable `y`. -/
theorem assignment_outputs :
    let ψ := fun _ : Unit => transformed
    let θ := fun _ : Unit => symbolic
    let s' := concreteOutput integers ψ assignment
    let σ' := symbolicOutput θ assignment
    s' .x = -42 ∧ s' .y = 21 ∧ σ' .x = negate doubleX ∧ σ' .y = .var .x ∧
      after integers initial σ' = s' := by
  intro ψ θ s' σ'
  exact ⟨rfl, rfl, subst_negate (fun p : Unit × Var => θ p.1 p.2) (.var ((), .x)), rfl,
    meta_substitution integers initial ψ θ assignment (fun _ _ => transform_initial)⟩

/-- Exercise Lemma 1(ii) with a test that changes truth value, namely `¬(x < 42)`. -/
theorem guard_changes :
    let unary := fun _ : Unit => 1
    let test : Predicates unary Int := fun _ args => decide (args 0 < 42)
    let logic : Algebra unary Bool := fun _ args => !(args 0)
    let b : Formula arity unary unary Var :=
      .op () fun _ => .atom () fun _ => .var .x
    b.eval integers test logic initial = false ∧
      (b.subst symbolic).eval integers test logic initial = true := by
  intro unary test logic b
  exact ⟨rfl, (satisfies_after integers test logic initial symbolic b).mp rfl⟩

end Papers.arxiv_2606_21698.Example
