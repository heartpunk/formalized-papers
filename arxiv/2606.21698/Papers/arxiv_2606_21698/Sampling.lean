module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the sampling
rule of §7 and its effect on stores. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Rules

/-! # Sampling from a fixed stream (§7)

Ordinary variables occupy the left summand and sample names the right. The rule reads
every component from the same input store. Its agreement with concrete execution holds
pointwise for any stream, without assumptions on a probability law or independence.
-/

public section

namespace Papers.arxiv_2606_21698.Sampling

variable {Op X V : Type} {ar : Op → Nat} [DecidableEq X]

/-- The conclusion output of the nullary sampling rule. The sole state name is the input. -/
@[expose] def output (arity : Op → Nat) (x : X) :
    X ⊕ Nat → Expr arity (Option (Fin 0) × (X ⊕ Nat))
  | .inl y => .var (none, if y = x then .inr 0 else .inl y)
  | .inr i => .var (none, .inr (i + 1))

/-- The terminating conclusion for the true trigger, in the rule format of Definition 1. -/
@[expose] def rule (L : Language) [DecidableEq L.X] (x : L.X) :
    Rule { L with X := L.X ⊕ Nat } (Fin.elim0 : Fin 0 → Bool) :=
  ⟨.var .stop, output L.ar x⟩

/-- The concrete assignment consumes the head, retains every other variable and shifts
the entire stream by one position. -/
theorem concrete_sample (a : Algebra ar V) (x : X) (s : X ⊕ Nat → V) :
    let t := concreteOutput a (inputs s Fin.elim0) (output ar x)
    t (.inl x) = s (.inr 0) ∧
    (∀ y, y ≠ x → t (.inl y) = s (.inl y)) ∧
    ∀ i, t (.inr i) = s (.inr (i + 1)) := by
  intro t
  refine ⟨?_, fun y h => ?_, fun _ => rfl⟩
  · simp only [t, concreteOutput, output, ite_true, Expr.eval, inputs]
  · simp only [t, concreteOutput, output, ite_eq_right h, Expr.eval, inputs]

/-- Symbolic sampling copies the old expression for the head, even if the stream has
already been shifted by earlier steps. -/
theorem symbolic_sample (x : X) (σ : X ⊕ Nat → Expr ar (X ⊕ Nat)) :
    let τ := symbolicOutput (inputs σ Fin.elim0) (output ar x)
    τ (.inl x) = σ (.inr 0) ∧
    (∀ y, y ≠ x → τ (.inl y) = σ (.inl y)) ∧
    ∀ i, τ (.inr i) = σ (.inr (i + 1)) := by
  intro τ
  refine ⟨?_, fun y h => ?_, fun _ => rfl⟩
  · simp only [τ, symbolicOutput, output, ite_true, Expr.subst, inputs]
  · simp only [τ, symbolicOutput, output, ite_eq_right h, Expr.subst, inputs]

/-- Lemma 2 commutes with this simultaneous update for any initial valuation and store. -/
theorem sample_agreement (a : Algebra ar V) (x : X) (s : X ⊕ Nat → V)
    (σ : X ⊕ Nat → Expr ar (X ⊕ Nat)) :
    after a s (symbolicOutput (inputs σ Fin.elim0) (output ar x)) =
      concreteOutput a (inputs (after a s σ) Fin.elim0) (output ar x) := by
  apply meta_substitution
  intro b _
  cases b with
  | none => rfl
  | some i => exact Fin.elim0 i

/-- The index convention from §7 follows for this rule when the stream names start at
`k`. A whole-language proof would also have to preserve this invariant in the other rules. -/
theorem sample_index (x : X) (σ : X ⊕ Nat → Expr ar (X ⊕ Nat)) (k : Nat)
    (h : ∀ i, σ (.inr i) = .var (.inr (k + i))) :
    let τ := symbolicOutput (inputs σ Fin.elim0) (output ar x)
    τ (.inl x) = .var (.inr k) ∧
    ∀ i, τ (.inr i) = .var (.inr (k + 1 + i)) := by
  intro τ
  obtain ⟨head, _, shift⟩ := symbolic_sample x σ
  refine ⟨head.trans (h 0), fun i => ?_⟩
  rw [Nat.succ_add]
  exact (shift i).trans (h (i + 1))

end Papers.arxiv_2606_21698.Sampling
