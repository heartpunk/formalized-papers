module

public import Papers.jones_optimal_partial_evaluation.Literal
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

/-- E.1 for Figure 16 itself, including derivations without a repaired typing proof. -/
theorem literal_decode {g d n m e t q} (p : Literal g d n m e t q)
    (env : List Mode) (size : d.length = n) :
    ∃ a, Red (theta n (mark env (te q))) a ∧ erase a = te e := by
  induction p generalizing env with
  | var h =>
    have lt := List.getElem?_eq_some_iff.mp h
    obtain ⟨hi, _⟩ := lt
    rw [size] at hi
    simp only [te, mark, theta_local hi]
    exact ⟨_, .refl _, rfl⟩
  | @lam g d n m a b e q _ p ih =>
    let l := if uses 0 (te q) ≤ 1 then one else many
    obtain ⟨x, hx, ex⟩ := ih (l :: env) (by rw [List.length_cons, size])
    simp only [atTypes, te, mark, theta_app, theta5, theta_lam]
    exact ⟨lam l x, .cons (.affine _ _) (hx.map (lam l) SSR.under), congrArg Term.lam ex⟩
  | app _ _ ih jh =>
    obtain ⟨x, hx, ex⟩ := ih env size
    obtain ⟨y, hy, ey⟩ := jh env size
    simp only [atTypes, te, mark, theta_app, theta4]
    exact ⟨app x y, .cons (.left (.affine _ _)) (hx.both hy), by rw [erase, ex, ey]⟩
  | @tabs g d n m k e b q p ih =>
    obtain ⟨x, hx, ex⟩ := ih env (by rw [List.length_map, size])
    have h := theta_closed n
    simp only [te, mark, theta_app, theta3]
    refine ⟨x, ?_, ex⟩
    rw [erase_isAll]
    change Red (app (app (app (app tabsA (theta n pairA))
      (theta n ident)) (theta n underA)) _) x
    rw [h.1, h.2.1, h.2.2]
    exact (tabs_decode _).trans hx
  | @tapp g d n m k e b a q p _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env size
    have h := theta_closed n
    simp only [atTypes, te, mark, theta_app, theta2]
    refine ⟨x, ?_, ex⟩
    rw [erase_isAll]
    change Red (app (app (app tappA (theta n pairA)) (theta n ident)) _) x
    rw [h.1, h.2.1]
    exact (tapp_decode _).trans hx
  | fold _ _ _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env size
    simp only [atTypes, te, mark, theta_app, theta1]
    exact ⟨x, .cons (.affine _ _) hx, ex⟩
  | unfold _ _ _ ih =>
    obtain ⟨x, hx, ex⟩ := ih env size
    simp only [atTypes, te, mark, theta_app, theta0]
    exact ⟨x, .cons (.affine _ _) hx, ex⟩

end Typed

end Papers.jones_optimal_partial_evaluation
