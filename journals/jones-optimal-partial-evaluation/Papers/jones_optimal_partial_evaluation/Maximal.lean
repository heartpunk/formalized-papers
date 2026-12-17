module

public import Papers.jones_optimal_partial_evaluation.AnnotationProof

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Affine
open A Mode

/-- A variable outside the unlimited context can consume only its one available slot. -/
theorem WF.usage {g s a} (h : WF g s a) (i : Nat) (out : i ∉ g) :
    uses i (erase a) ≤ if s = some i then 1 else 0 := by
  induction h generalizing i with
  | ordinary mem =>
    simp only [erase, uses]
    split
    · subst_vars; contradiction
    · exact Nat.zero_le _
  | affine =>
    simp only [erase, uses, Option.some.injEq]
    exact Nat.le_refl _
  | apply split _ _ ih jh =>
    have l := ih i out
    have r := jh i out
    cases split <;> simp only [uses, erase, reduceCtorEq, ↓reduceIte] at * <;> omega
  | unlimited _ ih | linear _ ih =>
    have z := ih (i+1) (by simpa using out)
    simp only [erase, uses, Option.some.injEq, reduceCtorEq, Nat.zero_ne_add_one,
      ↓reduceIte] at *
    omega

/-- Number of binders marked affine. -/
@[expose] def affineCount : A → Nat
  | var _ _ => 0
  | app f x => affineCount f + affineCount x
  | lam one b => affineCount b + 1
  | lam many b => affineCount b

/-- A finite list environment with unlimited free indices. -/
@[expose] def modes (env : List Mode) : Env := fun i => env[i]?.getD many

theorem modes_cons (m : Mode) (env : List Mode) : modes (m :: env) = push m (modes env) := by
  funext i
  cases i <;> rfl

/-- Equality of the counts forces every binder choice and hence every occurrence. -/
theorem WF.maximum {g s a} (h : WF g s a) (env : List Mode) :
    affineCount a ≤ affineCount (mark env (erase a)) ∧
    (Agrees (modes env) a → affineCount (mark env (erase a)) ≤ affineCount a →
      mark env (erase a) = a) := by
  induction h generalizing env with
  | ordinary | affine =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro ok _
    cases ok with
    | var e => simp only [mark, erase]; unfold modes at e; rw [e]
  | apply _ _ _ ih jh =>
    obtain ⟨l, hl⟩ := ih env
    obtain ⟨r, hr⟩ := jh env
    simp only [erase, mark, affineCount]
    refine ⟨Nat.add_le_add l r, ?_⟩
    intro ok cost
    cases ok with
    | app f x => rw [hl f (by omega), hr x (by omega)]
  | linear w ih =>
    have le := w.usage 0 (by simp)
    simp only [↓reduceIte] at le
    obtain ⟨l, hl⟩ := ih (one :: env)
    rw [modes_cons] at hl
    simp only [erase, mark, le, ↓reduceIte, affineCount]
    refine ⟨Nat.succ_le_succ l, ?_⟩
    intro ok cost
    cases ok with | lam e => rw [hl e (Nat.le_of_succ_le_succ cost)]
  | unlimited w ih =>
    simp only [erase, mark]
    split
    · have le := (ih (one :: env)).1
      simp only [affineCount]
      exact ⟨Nat.le_succ_of_le le, fun _ c => False.elim (by omega)⟩
    · obtain ⟨l, hl⟩ := ih (many :: env)
      rw [modes_cons] at hl
      refine ⟨l, ?_⟩
      intro ok cost
      cases ok with | lam e => rw [hl e cost]

/-- Section 5, page 11, with arbitrary free variables in the unlimited context. -/
theorem unique_maximum {e} {g : List Nat} (scope : ∀ i, 0 < uses i e → i ∈ g) :
    WF g none (annotate e) ∧ erase (annotate e) = e ∧
    ∀ a, WF g none a → erase a = e →
      affineCount a ≤ affineCount (annotate e) ∧
      (affineCount (annotate e) ≤ affineCount a → annotate e = a) := by
  refine ⟨annotate_open scope, erase_annotate _, ?_⟩
  rintro a w rfl
  have ok := w.agrees (modes []) (by simp [modes]) (by simp)
  exact ⟨(w.maximum []).1, (w.maximum []).2 ok⟩

end Affine

end Papers.jones_optimal_partial_evaluation
