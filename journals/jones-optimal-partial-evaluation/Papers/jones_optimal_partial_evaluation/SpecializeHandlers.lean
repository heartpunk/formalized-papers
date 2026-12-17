module

public import Papers.jones_optimal_partial_evaluation.QuoteContext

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

theorem cancel_shift (a b : Ty) : Ty.sub 0 a b.weaken = b := by
  apply cancel_rename
  intro i
  rfl

theorem sub_rename (t : Ty) (i j : Nat) (x y : Ty) (r s : Nat → Nat)
    (v : ∀ l, Ty.sub i x (.var (r l)) = (Ty.sub j y (.var l)).rename s) :
    Ty.sub i x (t.rename r) = (Ty.sub j y t).rename s := by
  induction t generalizing i j x y r s with
  | var => exact v _
  | app _ _ ih jh | arrow _ _ ih jh =>
    simp only [Ty.sub, Ty.rename, ih i j x y r s v, jh i j x y r s v]
  | mu | typecase => rfl
  | all _ _ ih | lam _ _ ih =>
    simp only [Ty.sub, Ty.rename]
    congr 1
    apply ih
    intro l
    cases l with
    | zero => rfl
    | succ l => rw [up, sub_succ_var, sub_succ_var, rename_weaken, v]

theorem sub_shift (k : Nat) (a b : Ty) :
    Ty.sub (k+1) a.weaken b.weaken = (Ty.sub k a b).weaken :=
  sub_rename b _ k _ a Nat.succ Nat.succ (fun i => sub_succ_var k i a)

theorem abs_at {g d a b} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (absType (.var m)))
    (ha : Kinded .repaired g a star) (hb : Kinded .repaired g b star) :
    Nonempty (Der .repaired g d (atTypes i a b)
      (.arrow (.arrow (.app (.var m) a) (.app (.var m) b)) (.app (.var m) (.arrow a b)))) := by
  let op := fun a : Ty => Ty.arrow (.arrow (.app (.var m) a)
    (.app (.var m) b)) (.app (.var m) (.arrow a b))
  have p : Nonempty (Der .repaired g d (atTypes i a b) (op (Ty.sub 0 b a.weaken))) :=
    ⟨.tapp (.tapp (.var h) ha) hb⟩
  rw [cancel_shift] at p
  exact p

theorem app_at {g d a b} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (appType (.var m)))
    (ha : Kinded .repaired g a star) (hb : Kinded .repaired g b star) :
    Nonempty (Der .repaired g d (atTypes i a b)
      (.arrow (.app (.var m) (.arrow a b)) (.arrow (.app (.var m) a) (.app (.var m) b)))) := by
  let op := fun a : Ty => Ty.arrow (.app (.var m)
    (.arrow a b)) (.arrow (.app (.var m) a) (.app (.var m) b))
  have p : Nonempty (Der .repaired g d (atTypes i a b) (op (Ty.sub 0 b a.weaken))) :=
    ⟨.tapp (.tapp (.var h) ha) hb⟩
  rw [cancel_shift] at p
  exact p

theorem fold_at {g d a b} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (recursiveType true (.var m)))
    (ha : Kinded .repaired g a functorK) (hb : Kinded .repaired g b star) :
    Nonempty (Der .repaired g d (atTypes i a b)
      (.arrow (.app (.var m) (layer a b)) (.app (.var m) (recTy a b)))) := by
  let op := fun a : Ty => Ty.arrow (.app (.var m) (layer a b))
    (.app (.var m) (recTy a b))
  have p : Nonempty (Der .repaired g d (atTypes i a b) (op (Ty.sub 0 b a.weaken))) :=
    ⟨.tapp (.tapp (.var h) ha) hb⟩
  rw [cancel_shift] at p
  exact p

theorem unfold_at {g d a b} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (recursiveType false (.var m)))
    (ha : Kinded .repaired g a functorK) (hb : Kinded .repaired g b star) :
    Nonempty (Der .repaired g d (atTypes i a b)
      (.arrow (.app (.var m) (recTy a b)) (.app (.var m) (layer a b)))) := by
  let op := fun a : Ty => Ty.arrow (.app (.var m) (recTy a b))
    (.app (.var m) (layer a b))
  have p : Nonempty (Der .repaired g d (atTypes i a b) (op (Ty.sub 0 b a.weaken))) :=
    ⟨.tapp (.tapp (.var h) ha) hb⟩
  rw [cancel_shift] at p
  exact p

theorem tabs_at {g d a} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (tabsType .repaired (.var m)))
    (ha : Kinded .repaired g a star) :
    Nonempty (Der .repaired g d (.tapp (.var i) a)
      (.arrow (isAllType .repaired a) (.arrow (stripType a) (.arrow (underTypeAt a)
        (.arrow (allTy idTy (.var m) a) (.app (.var m) a)))))) :=
  ⟨.tapp (.var h) ha⟩

theorem tapp_at {g d a b} {i : Nat} (m : Nat)
    (h : (d : List Ty)[i]? = some (tappType .repaired (.var m)))
    (ha : Kinded .repaired g a star) (hb : Kinded .repaired g b star) :
    Nonempty (Der .repaired g d (atTypes i a b)
      (.arrow (isAllType .repaired a) (.arrow (instType a b)
        (.arrow (.app (.var m) a) (.app (.var m) b))))) := by
  let op := fun a : Ty => Ty.arrow (isAllType .repaired a) (.arrow (instType a (.var 0))
    (.arrow (.app (.var (m+1)) a) (.app (.var (m+1)) (.var 0))))
  let p : Der .repaired g d (atTypes i a b) (Ty.sub 0 b (op a.weaken)) :=
    .tapp (.tapp (.var h) ha) hb
  have e : Ty.sub 0 b (op a.weaken) =
      Ty.arrow (isAllType .repaired a) (.arrow (instType a b)
        (.arrow (.app (.var m) a) (.app (.var m) b))) := by
    simp only [op, isAllType, tcType, unType, eqTy, branch, allTy, instType, liftMany,
      Ty.sub, sub_shift, cancel_shift]
    rfl
  exact ⟨e ▸ p⟩

end Typed

end Papers.jones_optimal_partial_evaluation
