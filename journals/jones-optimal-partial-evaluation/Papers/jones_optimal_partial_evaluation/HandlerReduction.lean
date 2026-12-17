module

public import Papers.jones_optimal_partial_evaluation.Interpreter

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

/-- Figure 28, pairing two erased reflexivity witnesses. -/
@[expose] def pairA := lam one (app (app (var one 0) ident) ident)

/-- Second projection, Figure 28. -/
@[expose] def sndA := lam one (app (var one 0) (lam one (lam one (var one 0))))

/-- Symmetry after erasure, Figure 26. -/
@[expose] def symA := lam one (app (var one 0) ident)

/-- Figure 30 underAll. The outer occurrence is below a binder. -/
@[expose] def underA := lam many (lam one (app (var many 1) (var one 0)))

/-- Figure 31, annotated by Figure 11. -/
@[expose] def tabsA :=
  lam many (lam one (lam one (lam one (app (app sndA (var many 3)) (var one 0)))))

/-- Figure 31 type application. -/
@[expose] def tappA :=
  lam many (lam many (lam one
    (app (var many 1) (app (app symA (app sndA (var many 2))) (var one 0)))))

/-- Figure 31 interpreter. -/
@[expose] def runA :=
  lam one (app (app (app (app (app (app (var one 0) ident) ident) tabsA) tappA) ident) ident)

theorem annotate_run : annotate (te interpreter) = runA := rfl

theorem project : Red (app sndA pairA) ident :=
  .cons (.affine _ _) (.cons (.affine _ _) (.cons (.left (.affine _ _))
    (.cons (.affine _ _) (.refl _))))

theorem tabs_decode (x : A) :
    Red (app (app (app (app tabsA pairA) ident) underA) x) x := by
  refine .cons (.left (.left (.left (.value _ _ _)))) ?_
  refine .cons (.left (.left (.affine _ _))) ?_
  refine .cons (.left (.affine _ _)) ?_
  refine .cons (.affine _ _) ?_
  exact (project.both (.refl x)).trans (.cons (.affine _ _) (.refl _))

theorem tapp_decode (x : A) :
    Red (app (app (app tappA pairA) ident) x) x := by
  refine .cons (.left (.left (.value _ _ _))) ?_
  refine .cons (.left (.value _ _ _)) ?_
  refine .cons (.affine _ _) ?_
  refine .cons (.affine _ _) ?_
  refine .cons (.left (.affine _ _)) ?_
  exact ((project.both (.refl ident)).both (.refl x)).trans
    (.cons (.left (.affine _ _)) (.cons (.affine _ _) (.refl _)))

/-- Substitute the six erased handlers from outside to inside (page 48). -/
@[expose] def theta (n : Nat) (q : A) :=
  plug n ident (plug (n+1) ident (plug (n+2) tappA (plug (n+3) tabsA
    (plug (n+4) ident (plug (n+5) ident q)))))

theorem theta_app (n : Nat) (a b : A) :
    theta n (app a b) = app (theta n a) (theta n b) := by simp only [theta, plug]

theorem theta_lam (n : Nat) (m : Mode) (a : A) :
    theta n (lam m a) = lam m (theta (n+1) a) := by simp only [theta, plug]; rfl

theorem theta_local {i n : Nat} (h : i < n) (m : Mode) :
    theta n (var m i) = var m i := by
  simp only [theta, plug, h, show i < n+1 by omega, show i < n+2 by omega,
    show i < n+3 by omega, show i < n+4 by omega, show i < n+5 by omega, ↓reduceIte]

theorem theta_closed (n : Nat) :
    theta n pairA = pairA ∧ theta n ident = ident ∧ theta n underA = underA := by
  simp [theta, pairA, ident, underA, plug]

theorem theta0 (n : Nat) (m : Mode) : theta n (var m n) = ident := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

theorem theta1 (n : Nat) (m : Mode) : theta n (var m (n+1)) = ident := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

theorem theta2 (n : Nat) (m : Mode) : theta n (var m (n+2)) = tappA := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

theorem theta3 (n : Nat) (m : Mode) : theta n (var m (n+3)) = tabsA := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

theorem theta4 (n : Nat) (m : Mode) : theta n (var m (n+4)) = ident := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

theorem theta5 (n : Nat) (m : Mode) : theta n (var m (n+5)) = ident := by
  simp [theta, plug, ident, tappA, tabsA, sndA, symA]

end Typed

end Papers.jones_optimal_partial_evaluation
