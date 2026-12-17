module

public import Papers.jones_optimal_partial_evaluation.PreDecode
public import Papers.jones_optimal_partial_evaluation.LiteralDecode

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

private theorem apply_handler (m : Mode) (b : A) {l : Mode} {a : A} :
    SSR (app (lam m b) (lam l a)) (plug 0 (lam l a) b) := by
  cases m with
  | one => exact .affine _ _
  | many => exact .value _ _ _

theorem run_handlers (a b c d e f : Mode) (q : A) :
    Red (app runA (lam a (lam b (lam c (lam d (lam e (lam f q))))))) (theta 0 q) := by
  refine .cons (.affine _ _) ?_
  refine .cons (.left (.left (.left (.left (.left (apply_handler _ _)))))) ?_
  refine .cons (.left (.left (.left (.left (apply_handler _ _))))) ?_
  refine .cons (.left (.left (.left (apply_handler _ _)))) ?_
  refine .cons (.left (.left (apply_handler _ _))) ?_
  refine .cons (.left (apply_handler _ _)) ?_
  exact .cons (apply_handler _ _) (.refl _)

private theorem six (q : Term) :
    ∃ a b c d e f, annotate (.lam (.lam (.lam (.lam (.lam (.lam q)))))) =
      lam a (lam b (lam c (lam d (lam e (lam f (mark [f,e,d,c,b,a] q)))))) := by
  simp only [annotate, mark]
  exact ⟨_, _, _, _, _, _, rfl⟩

/-- Lemma 6.3 after erasure. The two choices of evidence have identical reductions. -/
theorem interpret (s : Version) {e t} (p : Der .repaired [] [] e t) :
    Specializes (te (.app (.tapp interpreter t) (represent s p))) (te e) := by
  let q := te (preQuote s p 0 0)
  obtain ⟨a, b, c, d, u, v, h⟩ := six q
  obtain ⟨x, hx, ex⟩ := pre_decode s p [v,u,d,c,b,a] 0
  refine ⟨x, ?_, ex⟩
  change Red (app (annotate (te interpreter))
    (annotate (.lam (.lam (.lam (.lam (.lam (.lam q)))))))) x
  rw [annotate_run, h]
  exact (run_handlers _ _ _ _ _ _ _).trans hx

/-- The same reduction for every closed pre-quotation admitted by Figure 16. -/
theorem literal_interpret {e t q} (p : Literal [] [] 0 0 e t q) (third : Ty) :
    Specializes (te (.app (.tapp interpreter t) (literalWrap third q))) (te e) := by
  obtain ⟨a, b, c, d, u, v, h⟩ := six (te q)
  obtain ⟨x, hx, ex⟩ := literal_decode p [v,u,d,c,b,a] rfl
  refine ⟨x, ?_, ex⟩
  change Red (app (annotate (te interpreter))
    (annotate (.lam (.lam (.lam (.lam (.lam (.lam (te q))))))))) x
  rw [annotate_run, h]
  exact (run_handlers _ _ _ _ _ _ _).trans hx

end Typed

end Papers.jones_optimal_partial_evaluation
