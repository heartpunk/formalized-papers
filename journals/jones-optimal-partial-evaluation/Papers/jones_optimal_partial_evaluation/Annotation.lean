module

public import Papers.jones_optimal_partial_evaluation.Affine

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
open Mode A

/-- Count references to index k. A nested use counts twice to disqualify that binder. -/
@[expose] def uses (k : Nat) : Term → Nat
  | .var i => if i = k then 1 else 0
  | .app f x => uses k f + uses k x
  | .lam b => 2 * uses (k+1) b

/-- Choose a mode at each binder and copy it to its occurrences. -/
@[expose] def mark (env : List Mode) : Term → A
  | .var i => var (env[i]?.getD many) i
  | .app f x => app (mark env f) (mark env x)
  | .lam b =>
    let m := if uses 0 b ≤ 1 then one else many
    lam m (mark (m :: env) b)

/-- Maximal annotation algorithm of Section 5, treating free variables as unlimited. -/
@[expose] def annotate := mark []

theorem erase_mark (env : List Mode) (e : Term) : erase (mark env e) = e := by
  induction e generalizing env <;> simp_all [erase, mark]

theorem erase_annotate (e : Term) : erase (annotate e) = e := erase_mark [] e

/-- Figure 11. -/
@[expose] def Specializes (e t : Term) := ∃ a, Red (annotate e) a ∧ erase a = t

/-- Graph of specialization-safe normalization after annotation. -/
@[expose] def Normalizes (e : Term) (a : A) :=
  Red (annotate e) a ∧ ∀ t, ¬ SSR a t

/-- Self-application abstraction. -/
@[expose] def delta : Term := .lam (.app (.var 0) (.var 0))
/-- Annotated self-application requires an unlimited binder. -/
@[expose] def deltaA := lam many (app (var many 0) (var many 0))
/-- Closed self-application with a single looping reduct. -/
@[expose] def omegaA := app deltaA deltaA

theorem omega_closed : WF [] none omegaA := by
  have w : WF [] none deltaA :=
    .unlimited (.apply (.left none) (.ordinary (by simp)) (.ordinary (by simp)))
  exact .apply (.left none) w w

private theorem delta_stuck {a} (h : SSR deltaA a) : False := by
  cases h with
  | under h => cases h with
    | left h | right h => cases h

theorem omega_only {a} (h : SSR omegaA a) : a = omegaA := by
  cases h with
  | value => rfl
  | left h | right h => exact (delta_stuck h).elim

private theorem omega_red {a b} (h : Red a b) (he : a = omegaA) : b = omegaA := by
  induction h with
  | refl => exact he
  | cons h _ ih => subst_vars; exact ih (omega_only h)

/-- Section 5, page 11. Uniqueness of normal forms cannot give total specialization. -/
theorem no_specialization : ¬ ∃ a, Normalizes (.app delta delta) a := by
  rintro ⟨a, h, n⟩
  have e := omega_red h rfl
  subst a
  exact n omegaA (.value _ _ _)

end Affine

end Papers.jones_optimal_partial_evaluation
