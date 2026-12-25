module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Effects

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Theorems 5.16, 5.19 and the initial-program reading of 5.20

We quantify over the common, trace-independent part of a reduction. Instantiating
this with Figure 5 gives the program results. Intermediate and terminal control
states include the same fresh-name supply in the two semantics.
-/

variable {X W E S : Type}

/-- Control steps emit actions but do not consult the context representation. -/
abbrev Control (X W E : Type) := X → Action W E → X → Prop

/-- Reflexive transitive closure with the action shared by the control step,
the path-condition update and the context transition. -/
inductive Run (step : Control X W E) (move : Action W E → S → S → Prop) :
    X → (W → Prop) → S → X → (W → Prop) → S → Prop where
  | refl {x φ s} : Run step move x φ s x φ s
  | snoc {x φ s y ψ t a z u} : Run step move x φ s y ψ t →
      step y a z → move a t u → Run step move x φ s z (a.refinePC ψ) u

/-- Figure 5 execution. -/
abbrev Naive (step : Control X W E) := Run step (fun a r t => t = a.update r)

/-- Figure 6 execution, optionally restricted to the finite-layer generator. -/
abbrev Search (step : Control X W E) (m : Mode) := Run step (Guided m)

/-- True initial path condition. -/
@[expose] def topPC : W → Prop := fun _ => True

/-- Definition 4.7. Abort and a stuck expression do not give final values. -/
@[expose] def Falsified (step : Control X W E) (value : X → Prop)
    (x : X) (post : RE W E) : Prop :=
  ∃ y φ r, value y ∧ Naive step x topPC .eps y φ r ∧ RE.Sat φ (r.meet post.neg)

variable {step : Control X W E} {move : Action W E → S → S → Prop}
  {x y z : X} {φ ψ χ : W → Prop} {m : Mode}
  {c d : Context W E} {r t post : RE W E} {value : X → Prop}

/-- Concatenate two finite reductions at the same full state. -/
theorem Run.trans {s v u : S} (h : Run step move x φ s y ψ v)
    (k : Run step move y ψ v z χ u) : Run step move x φ s z χ u := by
  induction k with
  | refl => exact h
  | snoc _ a b ih => exact .snoc ih a b

namespace Search

/-- Algorithmic executions are declarative executions. -/
theorem forget (h : Search step m x φ c y ψ d) : Search step .free x φ c y ψ d := by
  induction h with
  | refl => exact .refl
  | snoc _ a b ih => exact .snoc ih a b.forget

/-- Lemmas 5.14 and 5.15 lifted simultaneously along an execution. -/
theorem simulate (h : Search step m x φ c y ψ d)
    (i : Derivative c.1 post c.2) (j : Sub c.1 r) :
    Derivative d.1 post d.2 ∧ ∃ t, Naive step x φ r y ψ t ∧ Sub d.1 t := by
  induction h with
  | refl => exact ⟨i, r, .refl, j⟩
  | snoc _ a b ih =>
    obtain ⟨k, t, e, l⟩ := ih
    exact ⟨b.preserves k, _, .snoc e a rfl, b.simulates l⟩

/-- Theorem 5.16. A feasible nonnullable final state refutes the postcondition
in the naïve semantics, with precisely the same terminal control and valuation. -/
theorem sound (h : Search step m x topPC ([], post) y ψ d) (v : value y)
    (sat : Reachable ψ d.1) (hn : ¬ d.2.nu = true) : Falsified step value x post := by
  obtain ⟨i, t, k, j⟩ := h.simulate (.eps post) (r := .eps) (fun _ _ a => a)
  obtain ⟨σ, w, b, a⟩ := sat
  exact ⟨y, ψ, t, v, k, σ, w, b, j _ _ a, fun z => hn ((i.test a).mpr z)⟩

/-- A feasible safe continuation at the end supplies one at the beginning. -/
theorem possible (h : Search step m x φ c y ψ d) {σ : W} (b : ψ σ)
    (safe : ∃ w u, Accept d.1 σ w ∧ d.2.lang σ u) :
    φ σ ∧ ∃ w u, Accept c.1 σ w ∧ c.2.lang σ u := by
  induction h with
  | refl => exact ⟨b, safe⟩
  | snoc _ _ k ih =>
    obtain ⟨w, u, hw, hu⟩ := safe
    exact ih (Action.prior _ b) (k.pull hw hu)

/-- Theorem 5.20 with the conclusion about the initial program, as in its proof.
The existential is satisfiability of Φ together with Π · R_cont. -/
theorem dead (h : Search step m x topPC ([], post) y ψ c)
    (k : Search step m y ψ c z χ d) (v : value z) (sat : Reachable χ d.1)
    (none : ¬ ∃ σ w, ψ σ ∧ SeqLang (Accept c.1 σ) (c.2.lang σ) w) :
    Falsified step value x post := by
  apply sound (h.trans k) v sat
  intro hn
  obtain ⟨σ, w, b, a⟩ := sat
  obtain ⟨f, u, t, hu, ht⟩ := k.possible b ⟨w, [], a, (RE.nullable _ σ).mp hn⟩
  exact none ⟨σ, _, f, u, t, rfl, hu, ht⟩

end Search

namespace Naive

/-- The lifting argument through an arbitrary finite path. It keeps the concrete
endpoint witness, avoiding the uniform factorization premise implicit in 5.18. -/
theorem lift_word (m : Mode) (h : Naive step x φ r y ψ t) {σ : W} {w : List E}
    (hw : t.lang σ w) :
    ∃ u, r.lang σ u ∧ ∀ c : Context W E, Accept c.1 σ u → Sub c.1 r →
      ∃ d, Search step m x φ c y ψ d ∧ Accept d.1 σ w ∧ Sub d.1 t := by
  induction h generalizing w with
  | refl => exact ⟨w, hw, fun c k i => ⟨c, .refl, k, i⟩⟩
  | snoc _ a b ih =>
    cases b
    obtain ⟨u, hu, l⟩ := Guided.lift_word m hw
    obtain ⟨v, hv, j⟩ := ih hu
    refine ⟨v, hv, ?_⟩
    intro c k i
    obtain ⟨d, e, hd, kd⟩ := j c k i
    obtain ⟨f, g, hf⟩ := l d hd
    exact ⟨f, .snoc e a g, hf, g.simulates kd⟩

/-- Theorem 5.19 for both the printed semantics and the algorithmic generator.
The *whole* resulting path must be included in the *given* naïve result. -/
theorem complete (m : Mode) (h : Naive step x topPC .eps y ψ t)
    (sat : RE.Sat ψ (t.meet post.neg)) :
    ∃ d, Search step m x topPC ([], post) y ψ d ∧ Sub d.1 t ∧
      (¬ d.2.nu = true) ∧ Reachable ψ d.1 := by
  obtain ⟨σ, w, b, a, z⟩ := sat
  obtain ⟨u, hu, l⟩ := lift_word m h a
  cases hu
  obtain ⟨d, e, hd, kd⟩ := l ([], post) rfl (fun _ _ k => k)
  obtain ⟨i, _, _, _⟩ := e.simulate (.eps post) (r := .eps) (fun _ _ k => k)
  exact ⟨d, e, kd, fun n => z ((i.test hd).mp n), σ, w, b, hd⟩

end Naive

end Papers.derivative_guided_symbolic_execution
