module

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

/-- Untyped terms modulo alpha renaming, with index zero bound most recently. -/
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving DecidableEq

open Term

/-- Raise free indices at or above the cutoff. -/
@[expose] def shift (k : Nat) : Term → Term
  | var i => var (if i < k then i else i+1)
  | lam b => lam (shift (k+1) b)
  | app f x => app (shift k f) (shift k x)

/-- Remove binder k and substitute a for its occurrences without capture. -/
@[expose] def subst (k : Nat) (a : Term) : Term → Term
  | var i => if i < k then var i else if i = k then a else var (i-1)
  | lam b => lam (subst (k+1) (shift 0 a) b)
  | app f x => app (subst k a f) (subst k a x)

/-- Full compatible beta reduction, including reduction under lambdas. -/
inductive Beta : Term → Term → Prop where
  | contract (b a) : Beta (app (lam b) a) (subst 0 a b)
  | left {f g x} : Beta f g → Beta (app f x) (app g x)
  | right {x y f} : Beta x y → Beta (app f x) (app f y)
  | under {x y} : Beta x y → Beta (lam x) (lam y)

/-- Reflexive symmetric transitive closure of beta reduction. -/
inductive Conv : Term → Term → Prop where
  | beta {s t} : Beta s t → Conv s t
  | refl (s) : Conv s s
  | symm {s t} : Conv s t → Conv t s
  | trans {s t u} : Conv s t → Conv t u → Conv s u

/-- Finite reduction sequences, including zero steps. -/
inductive Steps (r : Term → Term → Prop) : Term → Term → Prop where
  | refl (s) : Steps r s s
  | cons {s t u} : r s t → Steps r t u → Steps r s u

/-- Absence of outgoing reduction steps. -/
@[expose] def Normal (r : Term → Term → Prop) (t : Term) := ∀ u, ¬ r t u
/-- Reachability of an irreducible term. -/
@[expose] def NF (r : Term → Term → Prop) (s t : Term) := Steps r s t ∧ Normal r t

/-- Figure 3. Only abstractions are values. -/
inductive CBV : Term → Term → Prop where
  | contract (b a) : CBV (app (lam b) (lam a)) (subst 0 (lam a) b)
  | left {f g x} : CBV f g → CBV (app f x) (app g x)
  | right {x y b} : CBV x y → CBV (app (lam b) x) (app (lam b) y)

/-- Exactly n call-by-value steps with a specified endpoint. -/
inductive Run : Term → Nat → Term → Prop where
  | done (x) : Run x 0 x
  | step {x y z n} : CBV x y → Run y n z → Run x (n+1) z

/-- Definition 2.4. Divergence has no finite cost. -/
@[expose] def TimeCBV (e : Term) (n : Nat) := ∃ b, Run e n (lam b)

theorem cbv_unique {x y z} (h : CBV x y) (g : CBV x z) : y = z := by
  induction h generalizing z with
  | contract => cases g with
    | contract => rfl
    | left h | right h => cases h
  | left h ih => cases g with
    | left g => rw [ih g]
    | contract | right => cases h
  | right h ih => cases g with
    | right g => rw [ih g]
    | contract => cases h
    | left g => cases g

theorem run_unique {x a b n m} (h : Run x n (lam a)) (g : Run x m (lam b)) :
    n = m ∧ a = b := by
  generalize ha : lam a = v at h
  induction h generalizing m with
  | done =>
    cases ha
    cases g with
    | done => exact ⟨rfl, rfl⟩
    | step k _ => cases k
  | step h _ ih =>
    cases g with
    | done => cases h
    | step k r =>
      cases cbv_unique h k
      obtain ⟨e, f⟩ := ih r ha
      exact ⟨congrArg Nat.succ e, f⟩

end Papers.jones_optimal_partial_evaluation
