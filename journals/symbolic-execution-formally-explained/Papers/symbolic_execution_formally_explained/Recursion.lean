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

namespace Papers.symbolic_execution_formally_explained.Recursion

/-- Section 3. Global and local variables are tagged to keep their names disjoint.
A call supplies exactly one argument per formal parameter. Sequencing is list append. -/
inductive Cmd (L : Signature) (G U P : Type) where
  | setG (x : G) (e : Expr L (G ⊕ U))
  | setL (u : U) (e : Expr L (G ⊕ U))
  | call (p : P) (args : U → Expr L (G ⊕ U))
  | branch (b : Cond L (G ⊕ U)) (yes no : List (Cmd L G U P))
  | loop (b : Cond L (G ⊕ U)) (body : List (Cmd L G U P))

/-- Empty code denotes the empty statement ε. -/
abbrev Code (L : Signature) (G U P : Type) := List (Cmd L G U P)

/-- Each procedure name has a unique body. Calls in a body may refer to any procedure. -/
abbrev Decl (L : Signature) (G U P : Type) := P → Code L G U P

/-- Section 3 symbolic configuration. Each suspended caller retains its own substitution. -/
structure Symbolic (L : Signature) (G U P : Type) where
  /-- The active frame is at the head. -/
  stack : List ((U → Expr L (G ⊕ U)) × Code L G U P)
  /-- The global substitution is shared across calls. -/
  globals : G → Expr L (G ⊕ U)
  /-- The condition on the initial valuation. -/
  pc : Cond L (G ⊕ U)

/-- Section 3 concrete configuration, with an independent valuation per activation. -/
structure Concrete (L : Signature) (G U P : Type) where
  /-- Frames carry local values and the remaining code. -/
  stack : List ((U → L.V) × Code L G U P)
  /-- The global values survive procedure returns. -/
  globals : G → L.V

variable {L : Signature} {G U P : Type}

/-- The main closure starts with identity on local names, even if none occur in its code. -/
@[expose] def initial (s : Code L G U P) : Symbolic L G U P :=
  ⟨[(fun u => .var (.inr u), s)], fun x => .var (.inl x), .top⟩

/-- Start in a given global and local valuation. -/
@[expose] def start (s : Code L G U P) (g : G → L.V) (l : U → L.V) : Concrete L G U P :=
  ⟨[(l, s)], g⟩

/-- Interpret an environment (global, local or formal arguments) at the initial valuation. -/
@[expose] def denote {X : Type} (v : G ⊕ U → L.V) (σ : X → Expr L (G ⊕ U)) : X → L.V :=
  fun x => (σ x).eval v

/-- Lemma 3.3. Both parts of the environment must be used to evaluate an expression. -/
theorem substitution (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U))
    (τ : U → Expr L (G ⊕ U)) (e : Expr L (G ⊕ U)) :
    e.eval (Sum.elim (denote v σ) (denote v τ)) = (e.subst (Sum.elim σ τ)).eval v := by
  rw [← eval_after]
  apply congrArg e.eval
  funext i
  cases i <;> rfl

/-- The Boolean instance of Lemma 3.3 for choice and iteration. -/
theorem guard_substitution (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U))
    (τ : U → Expr L (G ⊕ U)) (b : Cond L (G ⊕ U)) :
    b.eval (Sum.elim (denote v σ) (denote v τ)) = (b.subst (Sum.elim σ τ)).eval v := by
  rw [← cond_after]
  apply congrArg b.eval
  funext i
  cases i <;> rfl

private theorem denote_update {X : Type} [DecidableEq X] (v : G ⊕ U → L.V)
    (σ : X → Expr L (G ⊕ U)) (x : X) (a : Expr L (G ⊕ U)) :
    denote v (update σ x a) = update (denote v σ) x (a.eval v) := by
  funext y
  by_cases h : y = x <;> simp [update, h, denote]

variable [DecidableEq G] [DecidableEq U]

/-- Corollary 3.4. Both updates use the union for the right-hand side, and then modify
only the indicated component. -/
theorem assignment (v : G ⊕ U → L.V) (σ : G → Expr L (G ⊕ U)) (τ : U → Expr L (G ⊕ U))
    (e : Expr L (G ⊕ U)) :
    let value := e.eval (Sum.elim (denote v σ) (denote v τ))
    (∀ x, denote v (update σ x (e.subst (Sum.elim σ τ))) = update (denote v σ) x value) ∧
    (∀ u, denote v (update τ u (e.subst (Sum.elim σ τ))) = update (denote v τ) u value) := by
  dsimp only
  rw [substitution]
  exact ⟨fun x => denote_update v σ x _, fun u => denote_update v τ u _⟩

/-- Symbolic execution of recursive programs. Calls substitute all actual arguments
simultaneously in the caller's environment. Return discards exactly the top frame. -/
inductive SStep (D : Decl L G U P) : Symbolic L G U P → Symbolic L G U P → Prop where
  | setG {τ k rest σ φ x e} :
      SStep D ⟨(τ, .setG x e :: k) :: rest, σ, φ⟩
        ⟨(τ, k) :: rest, update σ x (e.subst (Sum.elim σ τ)), φ⟩
  | setL {τ k rest σ φ u e} :
      SStep D ⟨(τ, .setL u e :: k) :: rest, σ, φ⟩
        ⟨(update τ u (e.subst (Sum.elim σ τ)), k) :: rest, σ, φ⟩
  | call {τ k rest σ φ p args} :
      SStep D ⟨(τ, .call p args :: k) :: rest, σ, φ⟩
        ⟨(fun i => (args i).subst (Sum.elim σ τ), D p) :: (τ, k) :: rest, σ, φ⟩
  | ret {τ rest σ φ} :
      SStep D ⟨(τ, []) :: rest, σ, φ⟩ ⟨rest, σ, φ⟩
  | branchT {τ k rest σ φ b yes no} :
      SStep D ⟨(τ, .branch b yes no :: k) :: rest, σ, φ⟩
        ⟨(τ, yes ++ k) :: rest, σ, .conj φ (b.subst (Sum.elim σ τ))⟩
  | branchF {τ k rest σ φ b yes no} :
      SStep D ⟨(τ, .branch b yes no :: k) :: rest, σ, φ⟩
        ⟨(τ, no ++ k) :: rest, σ, .conj φ (.neg (b.subst (Sum.elim σ τ)))⟩
  | loopT {τ k rest σ φ b body} :
      SStep D ⟨(τ, .loop b body :: k) :: rest, σ, φ⟩
        ⟨(τ, body ++ .loop b body :: k) :: rest, σ, .conj φ (b.subst (Sum.elim σ τ))⟩
  | loopF {τ k rest σ φ b body} :
      SStep D ⟨(τ, .loop b body :: k) :: rest, σ, φ⟩
        ⟨(τ, k) :: rest, σ, .conj φ (.neg (b.subst (Sum.elim σ τ)))⟩

/-- Concrete counterpart of the rules in §3. Choice keeps the concrete locals: the
symbol τ printed on the right of those two rules is read as the unchanged valuation. -/
inductive CStep (D : Decl L G U P) : Concrete L G U P → Concrete L G U P → Prop where
  | setG {l k rest g x e} :
      CStep D ⟨(l, .setG x e :: k) :: rest, g⟩
        ⟨(l, k) :: rest, update g x (e.eval (Sum.elim g l))⟩
  | setL {l k rest g u e} :
      CStep D ⟨(l, .setL u e :: k) :: rest, g⟩
        ⟨(update l u (e.eval (Sum.elim g l)), k) :: rest, g⟩
  | call {l k rest g p args} :
      CStep D ⟨(l, .call p args :: k) :: rest, g⟩
        ⟨(fun i => (args i).eval (Sum.elim g l), D p) :: (l, k) :: rest, g⟩
  | ret {l rest g} : CStep D ⟨(l, []) :: rest, g⟩ ⟨rest, g⟩
  | branchT {l k rest g b yes no} (h : b.eval (Sum.elim g l) = true) :
      CStep D ⟨(l, .branch b yes no :: k) :: rest, g⟩ ⟨(l, yes ++ k) :: rest, g⟩
  | branchF {l k rest g b yes no} (h : b.eval (Sum.elim g l) = false) :
      CStep D ⟨(l, .branch b yes no :: k) :: rest, g⟩ ⟨(l, no ++ k) :: rest, g⟩
  | loopT {l k rest g b body} (h : b.eval (Sum.elim g l) = true) :
      CStep D ⟨(l, .loop b body :: k) :: rest, g⟩
        ⟨(l, body ++ .loop b body :: k) :: rest, g⟩
  | loopF {l k rest g b body} (h : b.eval (Sum.elim g l) = false) :
      CStep D ⟨(l, .loop b body :: k) :: rest, g⟩ ⟨(l, k) :: rest, g⟩

end Papers.symbolic_execution_formally_explained.Recursion
