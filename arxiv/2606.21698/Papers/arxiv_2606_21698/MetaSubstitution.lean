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

public import Papers.arxiv_2606_21698.Substitution

public section

namespace Papers.arxiv_2606_21698

variable {Op X S V : Type} {ar : Op → Nat}

/-- A variable occurs at a leaf. Constants have no leaves of this kind. -/
@[expose] def Expr.occurs (x : X) : Expr ar X → Prop
  | .var y => x = y
  | .app _ args => ∃ i, (args i).occurs x

/-- Only the values assigned to variables occurring in the expression affect evaluation. -/
theorem eval_congr (a : Algebra ar V) (s t : X → V) (e : Expr ar X)
    (h : ∀ x, e.occurs x → s x = t x) : e.eval a s = e.eval a t := by
  induction e with
  | var x => exact h x rfl
  | app o args ih =>
    simp only [Expr.eval]
    apply congrArg (a o)
    exact funext fun i => ih i fun x hx => h x ⟨i, hx⟩

/-- A state meta-variable is read by some component of the rule's output. -/
@[expose] def OccursIn (b : S) (c : X → Expr ar (S × X)) : Prop :=
  ∃ x y, (c x).occurs (b, y)

/-- Definition 3 and its extension to outputs. Each leaf reads a concrete state. -/
@[expose] def concreteOutput (a : Algebra ar V) (ψ : S → X → V)
    (c : X → Expr ar (S × X)) : X → V :=
  fun x => (c x).eval a (fun p => ψ p.1 p.2)

/-- Definition 6 and its extension to outputs. Each leaf supplies a symbolic expression. -/
@[expose] def symbolicOutput (θ : S → X → Expr ar X)
    (c : X → Expr ar (S × X)) : X → Expr ar X :=
  fun x => (c x).subst (fun p => θ p.1 p.2)

/-- Lemma 2. Agreement is required only at meta-variables occurring in the output. -/
theorem meta_substitution (a : Algebra ar V) (s : X → V)
    (ψ : S → X → V) (θ : S → X → Expr ar X) (c : X → Expr ar (S × X))
    (h : ∀ b, OccursIn b c → after a s (θ b) = ψ b) :
    after a s (symbolicOutput θ c) = concreteOutput a ψ c := by
  funext x
  unfold after symbolicOutput concreteOutput
  rw [← eval_after]
  apply eval_congr
  intro p hp
  exact congrFun (h p.1 ⟨x, p.2, hp⟩) p.2

end Papers.arxiv_2606_21698
