module

public import Papers.jones_optimal_partial_evaluation.TypedSyntax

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

/-- Printed rules and the separately approved artifact-based repairs. -/
inductive Version where
  | printed
  | repaired
  deriving DecidableEq

/-- Kind of the functor argument of mu. -/
@[expose] def functorK := arr (arr star star) (arr star star)

/-- The printed kind lacks the final scrutinee input. -/
@[expose] def caseK (v : Version) :=
  arr (arr star (arr star star)) (arr (arr star star) (arr (arr star star)
    (arr (arr functorK (arr star star))
      (match v with | .printed => star | .repaired => arr star star))))

/-- Type formation in Figure 14. -/
inductive Kinded (v : Version) : List K → Ty → K → Prop where
  | var {g i k} : g[i]? = some k → Kinded v g (.var i) k
  | arrow {g a b} : Kinded v g a star → Kinded v g b star → Kinded v g (.arrow a b) star
  | all {g k b} : Kinded v (k :: g) b star → Kinded v g (.all k b) star
  | lam {g k b l} : Kinded v (k :: g) b l → Kinded v g (.lam k b) (.arr k l)
  | app {g a b k l} : Kinded v g a (.arr k l) → Kinded v g b k → Kinded v g (.app a b) l
  | mu {g} : Kinded v g .mu (.arr functorK (.arr star star))
  | typecase {g} : Kinded v g .typecase (caseK v)

/-- Result of folding in the selected rule set. -/
@[expose] def foldType (f t : Ty) : Version → Ty
  | .printed => .app f t
  | .repaired => recTy f t

/-- The printed type elimination leaves the term unchanged. -/
@[expose] def elimTerm (e : Tm) (t : Ty) : Version → Tm
  | .printed => e
  | .repaired => .tapp e t

/-- Derivation data, since the quotation of Figure 16 recurses on the derivation. -/
inductive Der (v : Version) : List K → List Ty → Tm → Ty → Type where
  | var {g d i t} : d[i]? = some t → Der v g d (.var i) t
  | lam {g d a e b} : Kinded v g a star → Der v g (a :: d) e b →
      Der v g d (.lam a e) (.arrow a b)
  | app {g d f x a b} : Der v g d f (.arrow a b) → Der v g d x a → Der v g d (.app f x) b
  | tabs {g d k e t} : Der v (k :: g) (d.map Ty.weaken) e t → Der v g d (.tabs k e) (.all k t)
  | tapp {g d e k b a} : Der v g d e (.all k b) → Kinded v g a k →
      Der v g d (elimTerm e a v) (Ty.sub 0 a b)
  | fold {g d f t e} : Kinded v g f functorK → Kinded v g t star →
      Der v g d e (layer f t) → Der v g d (.fold f t e) (foldType f t v)
  | unfold {g d f t e} : Kinded v g f functorK → Kinded v g t star →
      Der v g d e (recTy f t) → Der v g d (.unfold f t e) (layer f t)
  | conv {g d e a b} : Der v g d e a → Equal a b → Kinded v g b star → Der v g d e b

mutual
/-- Normal terms of Figure 14. -/
inductive Value : Tm → Prop where
  | neutral {e} : Neutral e → Value e
  | lam {e a} : Value e → Value (.lam a e)
  | tabs {e k} : Value e → Value (.tabs k e)
  | fold {e f a} : Value e → Value (.fold f a e)

/-- Head variables and neutral eliminations. -/
inductive Neutral : Tm → Prop where
  | var (i) : Neutral (.var i)
  | app {f x} : Neutral f → Value x → Neutral (.app f x)
  | tapp {f a} : Neutral f → Neutral (.tapp f a)
  | unfold {f a e} : Neutral e → Neutral (.unfold f a e)
end

/-- Closed functor returning the identity type at every index. -/
@[expose] def constantF := Ty.lam (.arr star star) (.lam star (.arrow (.var 0) (.var 0)))

/-- Polymorphic identity type. -/
@[expose] def identityTy := Ty.all star (.arrow (.var 0) (.var 0))

theorem constant_kind (v : Version) : Kinded v [] constantF functorK :=
  .lam (.lam (.arrow (.var rfl) (.var rfl)))

theorem identity_kind (v : Version) : Kinded v [] identityTy star :=
  .all (.arrow (.var rfl) (.var rfl))

theorem printed_fold_ill_kinded (k : K) :
    ¬ Kinded .printed [] (foldType constantF identityTy .printed) k := by
  intro h
  cases h with
  | app f x => cases f with
    | lam _ => cases x

theorem repaired_fold_kind :
    Kinded .repaired [] (foldType constantF identityTy .repaired) star :=
  .app (.app .mu (constant_kind _)) (identity_kind _)

theorem printed_no_tapp {g d e t a} (p : Der .printed g d (.tapp e t) a) : False := by
  generalize eq : Tm.tapp e t = u at p
  induction p with
  | tapp _ _ ih => exact ih eq
  | conv _ _ _ ih => exact ih eq
  | _ => contradiction

end Typed

end Papers.jones_optimal_partial_evaluation
