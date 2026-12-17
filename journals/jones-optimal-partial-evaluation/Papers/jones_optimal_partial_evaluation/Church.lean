module

public import Papers.jones_optimal_partial_evaluation.Projections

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

namespace Church
open Term

/-- Figure 4. Insert two handler binders outside the k surrounding source binders. -/
@[expose] def pre (k : Nat) : Term → Term
  | var i => var (if i < k then i else i+2)
  | lam b => app (var (k+1)) (lam (pre (k+1) b))
  | app f x => call (var k) (pre k f) (pre k x)

/-- Bind the abstraction and application handlers of the pre-quotation. -/
@[expose] def rep (e : Term) := lam (lam (pre 0 e))
/-- Identity handler used in both slots. -/
@[expose] def ident := lam (var 0)
/-- Figure 4 interpreter applying its input to the two identity handlers. -/
@[expose] def u := lam (call (var 0) ident ident)

theorem pre_normal (k : Nat) (e : Term) : Normal Beta (pre k e) := by
  induction e generalizing k with
  | var => intro t h; simp only [pre] at h; cases h
  | lam b ih =>
    intro t h
    simp only [pre] at h
    cases h with
    | left g => cases g
    | right g => cases g with
      | under h => exact ih _ _ h
  | app f x ih jh =>
    intro t h
    simp only [pre, call] at h
    cases h with
    | left g => cases g with
      | left g => cases g
      | right g => exact ih _ _ g
    | right g => exact jh _ _ g

theorem rep_normal (e : Term) : Normal Beta (rep e) := by
  intro t h
  cases h with
  | under h => cases h with
    | under h => exact pre_normal 0 e _ h

private theorem id_step (a : Term) : Beta (app ident a) a := by
  exact Beta.contract (var 0) a

private theorem liftLeft {x y} (a : Term) (h : Steps Beta x y) :
    Steps Beta (app x a) (app y a) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.left h) ih

private theorem liftRight {x y} (a : Term) (h : Steps Beta x y) :
    Steps Beta (app a x) (app a y) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.right h) ih

private theorem liftLam {x y} (h : Steps Beta x y) : Steps Beta (lam x) (lam y) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.under h) ih

private theorem chain {x y z} (h : Steps Beta x y) (g : Steps Beta y z) :
    Steps Beta x z := by
  induction h with
  | refl => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem decode (k : Nat) (e : Term) :
    Steps Beta (subst k ident (subst (k+1) ident (pre k e))) e := by
  have hi : shift 0 ident = ident := rfl
  induction e generalizing k with
  | var i =>
    by_cases h : i < k
    · simp [pre, subst, h, show i < k+1 by omega, Steps.refl]
    · simp [pre, subst, h, show ¬i+2 < k+1 by omega, show i+2 ≠ k+1 by omega,
        show ¬i+1 < k by omega, show i+1 ≠ k by omega, Steps.refl]
  | lam b ih =>
    have si : subst k ident ident = ident := by
      simp [ident, subst]
    simp only [pre, subst, hi, Nat.lt_irrefl, ↓reduceIte, si]
    exact .cons (id_step _) (liftLam (ih _))
  | app f x ih jh =>
    simp only [pre, call, subst, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
    exact .cons (.left (id_step _)) (chain (liftLeft _ (ih k)) (liftRight _ (jh k)))

theorem interprets (e : Term) : Steps Beta (app u (rep e)) e := by
  refine .cons (.contract _ _) ?_
  change Steps Beta (call (rep e) ident ident) e
  refine .cons (.left (.contract _ _)) ?_
  exact .cons (.contract _ _) (decode 0 e)

theorem selfInterpreter : SelfInterpreter rep u := fun p => (interprets p).conv

theorem u_normal : Normal Beta u := by
  intro t h
  cases h with
  | under h => cases h with
    | right h => cases h with
      | under h => cases h
    | left h => cases h with
      | left h => cases h
      | right h => cases h with
        | under h => cases h

end Church
end Papers.jones_optimal_partial_evaluation
