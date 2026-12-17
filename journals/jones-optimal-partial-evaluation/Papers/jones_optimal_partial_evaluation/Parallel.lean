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
open A Mode

/-- Nested parallel strong optimization, NP-1 through NP-6. -/
inductive Par : A → A → Prop where
  | refl (a) : Par a a
  | under {a b m} : Par a b → Par (lam m a) (lam m b)
  | both {a b c d} : Par a c → Par b d → Par (app a b) (app c d)
  | value {a b m v w} : Par a b → Par (lam m v) w →
      Par (app (lam many a) (lam m v)) (plug 0 w b)
  | variableArg {a b} (i) : Par a b →
      Par (app (lam many a) (var many i)) (plug 0 (var many i) b)
  | affine {a b x y} : Par a b → Par x y → Par (app (lam one a) x) (plug 0 y b)

/-- A.1. -/
theorem SSR.parallel {a b} (h : SSR a b) : Par a b := by
  induction h with
  | value => exact .value (.refl _) (.refl _)
  | left _ ih => exact .both ih (.refl _)
  | right _ ih => exact .both (.refl _) ih
  | affine => exact .affine (.refl _) (.refl _)
  | variableArg => exact .variableArg _ (.refl _)
  | under _ ih => exact .under ih

theorem Red.trans {a b c} (h : Red a b) (g : Red b c) : Red a c := by
  induction h with
  | refl => exact g
  | cons s _ ih => exact .cons s (ih g)

theorem Red.map {a b} (h : Red a b) (f : A → A)
    (g : ∀ {x y}, SSR x y → SSR (f x) (f y)) : Red (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (g s) ih

theorem Red.both {a b c d} (h : Red a c) (g : Red b d) : Red (app a b) (app c d) :=
  (h.map (fun x => app x b) SSR.left).trans (g.map (app c) SSR.right)

/-- A.3, used to justify that the endpoint in the NP-4 case of A.2 is a value. -/
theorem Par.invert {m a b} (h : Par (lam m a) b) :
    ∃ c, b = lam m c ∧ Par a c := by
  cases h with
  | refl => exact ⟨_, rfl, .refl _⟩
  | under h => exact ⟨_, rfl, h⟩

/-- A.2. -/
theorem Par.serial {a b} (h : Par a b) : Red a b := by
  induction h with
  | refl => exact .refl _
  | under _ ih => exact ih.map (lam _) SSR.under
  | both _ _ ih jh => exact ih.both jh
  | value _ g ih jh =>
    obtain ⟨_, rfl, _⟩ := g.invert
    exact ((ih.map (lam many) SSR.under).both jh).trans (.cons (.value _ _ _) (.refl _))
  | variableArg i _ ih =>
    exact ((ih.map (lam many) SSR.under).both (.refl _)).trans
      (.cons (.variableArg _ i) (.refl _))
  | affine _ _ ih jh =>
    exact ((ih.map (lam one) SSR.under).both jh).trans (.cons (.affine _ _) (.refl _))

end Affine

end Papers.jones_optimal_partial_evaluation
