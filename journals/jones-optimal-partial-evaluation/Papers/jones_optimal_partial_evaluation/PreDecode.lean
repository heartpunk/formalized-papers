module

public import Papers.jones_optimal_partial_evaluation.HandlerReduction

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

namespace Typed
open Affine Affine.Mode Affine.A

/-- E.1 on explicit derivations. Handler slots follow the entire local context. -/
theorem pre_decode (s : Version) {g d e t} (p : Der .repaired g d e t)
    (env : List Mode) (m : Nat) :
    ∃ a, Red (theta d.length (mark env (te (preQuote s p d.length m)))) a ∧
      erase a = te e := by
  induction p generalizing env m with
  | var h =>
    have lt := List.getElem?_eq_some_iff.mp h
    obtain ⟨hi, _⟩ := lt
    simp only [preQuote, te, mark, theta_local hi]
    exact ⟨_, .refl _, rfl⟩
  | @lam g d a e b _ p ih =>
    let l := if uses 0 (te (preQuote s p (d.length+1) m)) ≤ 1 then one else many
    obtain ⟨x, hx, ex⟩ := ih (l :: env) m
    simp only [List.length_cons] at hx
    simp only [preQuote, atTypes, te, mark, theta_app, theta5, theta_lam]
    exact ⟨lam l x, .cons (.affine _ _) (hx.map (lam l) SSR.under), congrArg Term.lam ex⟩
  | app _ _ ih jh =>
    obtain ⟨x, hx, ex⟩ := ih env m
    obtain ⟨y, hy, ey⟩ := jh env m
    simp only [preQuote, atTypes, te, mark, theta_app, theta4]
    exact ⟨app x y, .cons (.left (.affine _ _)) (hx.both hy), by rw [erase, ex, ey]⟩
  | @tabs g d k e b p ih =>
    obtain ⟨x, hx, ex⟩ := ih env (m+1)
    simp only [List.length_map] at hx
    have h := theta_closed d.length
    simp only [preQuote, te, mark, theta_app, theta3]
    refine ⟨x, ?_, ex⟩
    rw [erase_isAll]
    change Red (app (app (app (app tabsA (theta d.length pairA))
      (theta d.length ident)) (theta d.length underA)) _) x
    rw [h.1, h.2.1, h.2.2]
    exact (tabs_decode _).trans hx
  | @tapp g d e k b a p _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env m
    have h := theta_closed d.length
    simp only [preQuote, elimTerm, atTypes, te, mark, theta_app, theta2]
    refine ⟨x, ?_, ex⟩
    rw [erase_isAll]
    change Red (app (app (app tappA (theta d.length pairA)) (theta d.length ident)) _) x
    rw [h.1, h.2.1]
    exact (tapp_decode _).trans hx
  | fold _ _ _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env m
    simp only [preQuote, atTypes, te, mark, theta_app, theta1]
    exact ⟨x, .cons (.affine _ _) hx, ex⟩
  | unfold _ _ _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env m
    simp only [preQuote, atTypes, te, mark, theta_app, theta0]
    exact ⟨x, .cons (.affine _ _) hx, ex⟩
  | conv _ _ _ ih => exact ih env m

end Typed

end Papers.jones_optimal_partial_evaluation
