module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeExpr

public section

namespace Papers.arxiv_2611_28916.Enc

/-- First-match selection with the environment in which that arm will execute. -/
inductive Chosen (θ : Env) (v : V) : List (Pattern × Expr) → Env → Expr → Prop where
  | hit {p e bs η} : Pattern.bind p θ v = some η → Chosen θ v ((p, e) :: bs) η e
  | skip {p e bs η u} : Pattern.bind p θ v = none → Chosen θ v bs η u →
      Chosen θ v ((p, e) :: bs) η u

/-- The argument is reached before the first failure, including that failure. -/
inductive Visit (D : Decl) (θ : Env) : List Expr → Expr → Prop where
  | head {x xs} : Visit D θ (x :: xs) x
  | tail {x xs e v} : eval D θ x = some v → Visit D θ xs e → Visit D θ (x :: xs) e

/-- Direct dependencies of an expression on the logical function environment.
Only evaluated operands contribute dependencies, including a potentially failing
operand of a test. Only the selected arm of a match contributes dependencies. -/
inductive Uses (D : Decl) : Env → Expr → String → List V → Prop where
  | call {θ f es vs} : es.mapM (eval D θ) = some vs → Uses D θ (.app f es) f vs
  | un {θ op e f vs} : Uses D θ e f vs → Uses D θ (.un op e) f vs
  | left {θ op e a f vs} : Uses D θ e f vs → Uses D θ (.bin op e a) f vs
  | right {θ op e a f vs v} : eval D θ e = some v →
      Uses D θ a f vs → Uses D θ (.bin op e a) f vs
  | test {θ e t f vs} : Uses D θ e f vs → Uses D θ (.test e t) f vs
  | tester {θ e c f vs} : Uses D θ e f vs → Uses D θ (.isCtor e c) f vs
  | app {θ g es e f vs ts t} : D.func g = some (ts, t) →
      Visit D θ es e → Uses D θ e f vs → Uses D θ (.app g es) f vs
  | ctor {θ c es e f vs ts d} : D.ctor c = some (ts, d) →
      Visit D θ es e → Uses D θ e f vs → Uses D θ (.ctor c es) f vs
  | list {θ es e f vs} : Visit D θ es e → Uses D θ e f vs → Uses D θ (.list es) f vs
  | scrut {θ e d bs f vs} : Uses D θ e f vs → Uses D θ (.matchE e d bs) f vs
  | arm {θ e d bs f vs v η a} : eval D θ e = some v → HasType D v (.adt d) →
      Chosen θ v bs η a → Uses D η a f vs → Uses D θ (.matchE e d bs) f vs

/-- Restrict the logical function assumption to the calls of this evaluation. -/
@[expose] def AgreesOn (D : Decl) (A : Model) (θ : Env) (e : Expr) : Prop :=
  ∀ f ts t vs, D.func f = some (ts, t) → Args D vs ts → Uses D θ e f vs →
    (A.pre f (vs.map U.rep) = true ↔ (D.call f vs).isSome) ∧
    ∀ v, D.call f vs = some v → A.apply f (vs.map U.rep) = U.rep v

variable {D : Decl} {A : Model} {θ η : Env} {e u : Expr}

/-- Agreement on a larger set of calls suffices for every subcomputation. -/
theorem AgreesOn.restrict (h : AgreesOn D A θ e)
    (sub : ∀ {f vs}, Uses D η u f vs → Uses D θ e f vs) : AgreesOn D A η u :=
  fun f ts t vs hf hv use => h f ts t vs hf hv (sub use)

/-- Global agreement in particular implies local agreement. -/
theorem Satisfies.localize (h : Satisfies D A) : AgreesOn D A θ e :=
  fun f ts t vs hf hv _ => h f ts t vs hf hv

end Papers.arxiv_2611_28916.Enc
