module

public import Papers.jones_optimal_partial_evaluation.EvidenceTyping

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
open K

/-- Substituting a type for an index preserves formation. -/
theorem Kinded.subst {g t k} (h : Kinded .repaired g t k) {d : List K} (i : Nat) (a : Ty)
    (v : ∀ j l, g[j]? = some l → Kinded .repaired d (Ty.sub i a (.var j)) l) :
    Kinded .repaired d (Ty.sub i a t) k := by
  induction h generalizing d i a with
  | var e => exact v _ _ e
  | arrow _ _ ih jh => exact .arrow (ih i a v) (jh i a v)
  | app _ _ ih jh => exact .app (ih i a v) (jh i a v)
  | lam _ ih | all _ ih =>
    first | apply Kinded.all | apply Kinded.lam
    apply ih (i+1) a.weaken
    intro j l e
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst l
      exact .var rfl
    | succ j =>
      rw [sub_succ_var]
      exact (v j _ e).weaken _
  | mu => exact .mu
  | typecase => exact .typecase

theorem Kinded.beta {k g t a l} (h : Kinded .repaired (k :: g) t l)
    (ha : Kinded .repaired g a k) : Kinded .repaired g (Ty.sub 0 a t) l := by
  apply h.subst
  intro j b e
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    subst b
    exact ha
  | succ j => exact .var e

theorem cancel_rename (t : Ty) (k : Nat) (r : Nat → Nat) (a : Ty)
    (v : ∀ i, Ty.sub k a (.var (r i)) = .var i) :
    Ty.sub k a (t.rename r) = t := by
  induction t generalizing k r a with
  | var => exact v _
  | arrow _ _ ih jh | app _ _ ih jh =>
    simp only [Ty.sub, Ty.rename, ih k r a v, jh k r a v]
  | mu | typecase => rfl
  | all _ _ ih | lam _ _ ih =>
    simp only [Ty.sub, Ty.rename]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [up, sub_succ_var, v]; rfl

theorem cancel_beneath (t : Ty) :
    Ty.sub 0 (.var 0) (t.rename (up Nat.succ)) = t := by
  apply cancel_rename
  intro i
  cases i <;> rfl

theorem all_id (k : K) (f t : Ty) :
    Equal (allTy idTy f (.all k t)) (.all k (.app f.weaken t)) :=
  .trans (.allCase _ _ _ _ _ _) (.beta star (.var 0) _)

end Typed

end Papers.jones_optimal_partial_evaluation
