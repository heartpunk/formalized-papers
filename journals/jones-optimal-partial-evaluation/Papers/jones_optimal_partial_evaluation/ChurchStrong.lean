module

public import Papers.jones_optimal_partial_evaluation.ChurchAffine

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

theorem annotate_pre (e : Term) (k : Nat) (env : List Mode) :
    ∃ a, erase a = e ∧ Quoted k a (mark env (Church.pre k e)) := by
  induction e generalizing k env with
  | var i => exact ⟨var _ i, rfl, .var _ _ _⟩
  | lam b ih =>
    simp only [Church.pre, mark]
    let m := if uses 0 (Church.pre (k+1) b) ≤ 1 then one else many
    obtain ⟨a, ea, h⟩ := ih (k+1) (m :: env)
    exact ⟨lam m a, congrArg Term.lam ea, .lam _ h⟩
  | app f x ih jh =>
    obtain ⟨a, rfl, ha⟩ := ih k env
    obtain ⟨b, rfl, hb⟩ := jh k env
    exact ⟨app a b, rfl, .app _ ha hb⟩

private theorem betaVal (m : Mode) (b : A) :
    SSR (app (lam m b) ident) (plug 0 ident b) := by
  cases m with
  | many => exact .value _ _ _
  | one => exact .affine _ _

theorem interpreted {a q} (h : Quoted 0 a q) (l m : Mode) :
    Red (app unquoteA (lam l (lam m q))) a := by
  refine .cons (.affine _ _) ?_
  change Red (app (app (lam l (lam m q)) ident) ident) a
  refine .cons (.left (betaVal _ _)) ?_
  exact .cons (betaVal _ _) (decode h)

/-- Lemma 5.3. The proof accepts open terms too. -/
theorem church_strong (e : Term) : Specializes (.app Church.u (Church.rep e)) e := by
  let b := Church.pre 0 e
  let l := if uses 0 (.lam b) ≤ 1 then one else many
  let m := if uses 0 b ≤ 1 then one else many
  obtain ⟨a, ea, h⟩ := annotate_pre e 0 [m, l]
  exact ⟨a, interpreted h l m, ea⟩

end Affine

end Papers.jones_optimal_partial_evaluation
