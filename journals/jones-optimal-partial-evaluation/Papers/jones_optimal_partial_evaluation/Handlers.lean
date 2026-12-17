module

public import Papers.jones_optimal_partial_evaluation.Evidence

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

/-- Figure 29 StripAll. -/
@[expose] def stripType (t : Ty) :=
  Ty.all star (.arrow (allTy idTy (.lam star (.var 1)) t.weaken) (.var 0))

/-- Figure 29 Inst. -/
@[expose] def instType (a b : Ty) :=
  Ty.all unary (.arrow (allTy idTy (.var 0) a.weaken) (.app (.var 0) b.weaken))

/-- The printed free A in UnderAll is supplied separately from the formal T. -/
@[expose] def underTypeAt (a : Ty) :=
  let b := liftMany a 2
  let f := Ty.all star (.arrow (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))
  Ty.all unary (.all unary (.arrow f
    (.arrow (allTy idTy (.var 1) b) (allTy idTy (.var 0) b))))

/-- Figure 15 abstraction handler. -/
@[expose] def absType (v : Ty) :=
  let w := liftMany v 2
  Ty.all star (.all star (.arrow (.arrow (.app w (.var 1)) (.app w (.var 0)))
    (.app w (.arrow (.var 1) (.var 0)))))

/-- Figure 15 application handler. -/
@[expose] def appType (v : Ty) :=
  let w := liftMany v 2
  Ty.all star (.all star (.arrow (.app w (.arrow (.var 1) (.var 0)))
    (.arrow (.app w (.var 1)) (.app w (.var 0)))))

/-- Type abstraction uses the artifact's bound T in UnderAll. -/
@[expose] def tabsType (s : Version) (v : Ty) :=
  let a := Ty.var 0
  Ty.all star (.arrow (isAllType s a) (.arrow (stripType a) (.arrow (underTypeAt a)
    (.arrow (allTy idTy v.weaken a) (.app v.weaken a)))))

/-- Type application. -/
@[expose] def tappType (s : Version) (v : Ty) :=
  let w := liftMany v 2
  Ty.all star (.all star (.arrow (isAllType s (.var 1)) (.arrow (instType (.var 1) (.var 0))
    (.arrow (.app w (.var 1)) (.app w (.var 0))))))

/-- Figure 15 Fold and Unfold. -/
@[expose] def recursiveType (folding : Bool) (v : Ty) :=
  let w := liftMany v 2
  let a := Ty.app w (layer (.var 1) (.var 0))
  let b := Ty.app w (recTy (.var 1) (.var 0))
  Ty.all functorK (.all star (if folding then .arrow a b else .arrow b a))

/-- Figure 15 PExp. -/
@[expose] def pExp (s : Version) (v t : Ty) :=
  Ty.arrow (absType v) (.arrow (appType v) (.arrow (tabsType s v) (.arrow (tappType s v)
    (.arrow (recursiveType true v) (.arrow (recursiveType false v) (.app v t))))))

/-- Figure 15 Exp. -/
@[expose] def expType (s : Version) (t : Ty) := Ty.all unary (pExp s (.var 0) t.weaken)

/-- Bind all six handlers and their representation family, Figure 16. -/
@[expose] def wrap (s : Version) (e : Tm) :=
  let v := Ty.var 0
  Tm.tabs unary (.lam (absType v) (.lam (appType v) (.lam (tabsType s v)
    (.lam (tappType s v) (.lam (recursiveType true v) (.lam (recursiveType false v) e))))))

theorem wrap_normal (s : Version) {e} (h : Value e) : Value (wrap s e) :=
  .tabs (.lam (.lam (.lam (.lam (.lam (.lam h))))))

end Typed

end Papers.jones_optimal_partial_evaluation
