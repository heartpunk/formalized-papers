module

public import Papers.jones_optimal_partial_evaluation.Typing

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

theorem up_comp (r s : Nat → Nat) : up s ∘ up r = up (s ∘ r) := by
  funext i
  cases i <;> rfl

theorem rename_comp (t : Ty) (r s : Nat → Nat) :
    (t.rename r).rename s = t.rename (s ∘ r) := by
  induction t generalizing r s <;> simp_all only [Ty.rename, up_comp, Function.comp_apply]

theorem rename_weaken (t : Ty) (r : Nat → Nat) :
    t.weaken.rename (up r) = (t.rename r).weaken := by
  simp only [Ty.weaken, rename_comp]
  rfl

theorem lift_rename (t : Ty) (n : Nat) :
    liftMany t n = t.rename (fun i => i+n) := by
  induction n with
  | zero =>
    suffices ∀ a : Ty, a = a.rename id from this t
    intro a
    have h : up id = id := by funext i; cases i <;> rfl
    induction a <;> simp only [Ty.rename, h, id_eq] <;> congr 1 <;> assumption
  | succ n ih =>
    rw [liftMany, ih, Ty.weaken, rename_comp]
    rfl

theorem sub_succ_var (k i : Nat) (a : Ty) :
    Ty.sub (k+1) a.weaken (.var (i+1)) = (Ty.sub k a (.var i)).weaken := by
  simp only [Ty.sub, Nat.succ_lt_succ_iff, Nat.succ.injEq, Nat.succ_sub_one]
  split
  · rfl
  split
  · rfl
  simp only [Ty.weaken, Ty.rename]
  congr 1
  omega

theorem rename_sub (t a : Ty) (k : Nat) (r s : Nat → Nat)
    (v : ∀ i, (Ty.sub k a (.var i)).rename r = Ty.sub k (a.rename r) (.var (s i))) :
    (Ty.sub k a t).rename r = Ty.sub k (a.rename r) (t.rename s) := by
  induction t generalizing a k r s with
  | var => exact v _
  | arrow _ _ ih jh | app _ _ ih jh =>
    simp only [Ty.sub, Ty.rename, ih a k r s v, jh a k r s v]
  | mu | typecase => rfl
  | lam _ _ ih | all _ _ ih =>
    simp only [Ty.sub, Ty.rename, ← rename_weaken]
    congr 1
    apply ih
    intro i
    cases i with
    | zero => simp only [Ty.sub, up, Ty.rename, Nat.zero_lt_succ, ↓reduceIte]
    | succ i =>
      rw [up, rename_weaken a r, sub_succ_var, sub_succ_var, rename_weaken, v]

theorem rename_beta (t a : Ty) (r : Nat → Nat) :
    (Ty.sub 0 a t).rename r = Ty.sub 0 (a.rename r) (t.rename (up r)) := by
  apply rename_sub
  intro i
  cases i <;> simp only [Ty.sub, Ty.rename, up, Nat.not_lt_zero, Nat.zero_ne_add_one,
    ↓reduceIte, Nat.succ_sub_one]

theorem Kinded.rename {s g t k} (h : Kinded s g t k) {d : List K} (r : Nat → Nat)
    (ok : ∀ i, d[r i]? = g[i]?) : Kinded s d (t.rename r) k := by
  induction h generalizing d r with
  | var e => exact .var ((ok _).trans e)
  | arrow _ _ ih jh => exact .arrow (ih r ok) (jh r ok)
  | app _ _ ih jh => exact .app (ih r ok) (jh r ok)
  | lam _ ih | all _ ih =>
    first | apply Kinded.all | apply Kinded.lam
    apply ih (up r)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ok i
  | mu => exact .mu
  | typecase => exact .typecase

theorem Kinded.weaken {s g t k} (h : Kinded s g t k) (l : K) :
    Kinded s (l :: g) t.weaken k := h.rename Nat.succ (fun _ => rfl)

theorem Equal.rename {a b} (h : Equal a b) (r : Nat → Nat) :
    Equal (a.rename r) (b.rename r) := by
  induction h generalizing r with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih _)
  | trans _ _ ih jh => exact .trans (ih _) (jh _)
  | app _ _ ih jh => exact .app (ih _) (jh _)
  | arrow _ _ ih jh => exact .arrow (ih _) (jh _)
  | lam _ ih => exact .lam (ih _)
  | all _ ih => exact .all (ih _)
  | beta => rw [rename_beta]; exact .beta _ _ _
  | arrCase => exact .arrCase _ _ _ _ _ _
  | muCase => exact .muCase _ _ _ _ _ _
  | allCase =>
    simp only [branch, Ty.rename, rename_weaken]
    exact .allCase _ _ _ _ _ _

end Typed

end Papers.jones_optimal_partial_evaluation
