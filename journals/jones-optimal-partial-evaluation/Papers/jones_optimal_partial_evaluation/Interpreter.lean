module

public import Papers.jones_optimal_partial_evaluation.Quotation
public import Papers.jones_optimal_partial_evaluation.ChurchStrong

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

/-- Figure 25 symmetry, with a type lambda for the predicate as in Eq.fw. -/
@[expose] def symmetry :=
  let pred := Ty.lam star (eqTy (.var 0) (.var 2))
  Tm.tabs star (.tabs star (.lam (eqTy (.var 1) (.var 0))
    (.app (.tapp (.var 0) pred) (.tapp reflTerm (.var 1)))))

/-- Second projection of the evidence pair, Figure 27. -/
@[expose] def unAll :=
  Tm.tabs star (.lam (isAllType .repaired (.var 0))
    (.app (.tapp (.var 0) (unType (.var 0)))
      (.lam (tcType (.var 0)) (.lam (unType (.var 0)) (.var 0)))))

/-- Figure 17 unAbs and unApp have the same body. -/
@[expose] def unArrow :=
  Tm.tabs star (.tabs star (.lam (.arrow (.var 1) (.var 0)) (.var 0)))

/-- Figure 17 unTAbs. -/
@[expose] def unTabs :=
  let a := Ty.var 0
  let result := Tm.tapp (.tapp (.app (.tapp unAll a) (.var 3)) idTy) idTy
  Tm.tabs star (.lam (isAllType .repaired a) (.lam (stripType a) (.lam (underTypeAt a)
    (.lam (allTy idTy idTy a) (.app result (.var 0))))))

/-- Figure 17 unTApp. -/
@[expose] def unTapp :=
  let a := Ty.var 1
  let proof := Tm.tapp (.app (.tapp unAll a) (.var 2)) idTy
  let reverse := Tm.app (.tapp (.tapp symmetry (allTy idTy idTy a)) a) proof
  Tm.tabs star (.tabs star (.lam (isAllType .repaired a)
    (.lam (instType a (.var 0)) (.lam a
      (.app (.tapp (.var 1) idTy) (.app (.tapp reverse idTy) (.var 0)))))))

/-- Figure 17 unFold. -/
@[expose] def unFold :=
  Tm.tabs functorK (.tabs star (.lam (layer (.var 1) (.var 0))
    (.fold (.var 1) (.var 0) (.var 0))))

/-- Figure 17 unUnfold. -/
@[expose] def unUnfold :=
  Tm.tabs functorK (.tabs star (.lam (recTy (.var 1) (.var 0))
    (.unfold (.var 1) (.var 0) (.var 0))))

/-- Figure 17 unquote. -/
@[expose] def interpreter :=
  let start := Tm.app (.app (.tapp (.var 0) idTy) unArrow) unArrow
  Tm.tabs star (.lam (expType .repaired (.var 0))
    (.app (.app (.app (.app start unTabs) unTapp) unFold) unUnfold))

/-- The two substitutions for fld on pages 48 and 53 agree after erasure. -/
theorem erase_fold_handlers : te unFold = te unUnfold := rfl

theorem erase_isAll (s : Version) (k : K) (b : Ty) :
    te (isAll s k b) = .lam (.app (.app (.var 0) Church.ident) Church.ident) := by
  cases s <;> rfl

theorem erase_inst (k : K) (t a : Ty) : te (inst k t a) = Church.ident := rfl

theorem erase_strip (k : K) : te (stripAll k) = Church.ident := rfl

theorem erase_under (k : K) (t : Ty) :
    te (underAll k t) = .lam (.lam (.app (.var 1) (.var 0))) := rfl

end Typed

end Papers.jones_optimal_partial_evaluation
