module

public import Papers.jones_optimal_partial_evaluation.Quotation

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

/-- Figure 16 as a relation, without the additional conversion clause of D.5.
The two depths count local term and type binders inside the handler block. -/
inductive Literal : List K → List Ty → Nat → Nat → Tm → Ty → Tm → Prop where
  | var {g d n m i t} : d[i]? = some t → Literal g d n m (.var i) t (.var i)
  | lam {g d n m a b e q} : Kinded .printed g a star →
      Literal g (a :: d) (n+1) m e b q →
      Literal g d n m (.lam a e) (.arrow a b)
        (.app (atTypes (n+5) (insertV m a) (insertV m b))
          (.lam (.app (.var m) (insertV m a)) q))
  | app {g d n m f x a b p q} : Literal g d n m f (.arrow a b) p →
      Literal g d n m x a q → Literal g d n m (.app f x) b
        (.app (.app (atTypes (n+4) (insertV m a) (insertV m b)) p) q)
  | tabs {g d n m k e b q} : Literal (k :: g) (d.map Ty.weaken) n (m+1) e b q →
      Literal g d n m (.tabs k e) (.all k b)
        (let u := insertV (m+1) b
         Tm.app (.app (.app (.app (.tapp (.var (n+3)) (.all k u))
           (isAll .printed k u)) (stripAll k)) (underAll k u)) (.tabs k q))
  | tapp {g d n m k e b a q} : Literal g d n m e (.all k b) q → Kinded .printed g a k →
      Literal g d n m (.tapp e a) (Ty.sub 0 a b)
        (let u := insertV (m+1) b
         Tm.app (.app (.app (atTypes (n+2) (.all k u) (insertV m (Ty.sub 0 a b)))
           (isAll .printed k u)) (inst k u (insertV m a))) q)
  | fold {g d n m f t e q} : Kinded .printed g f functorK → Kinded .printed g t star →
      Literal g d n m e (layer f t) q → Literal g d n m (.fold f t e) (recTy f t)
        (.app (atTypes (n+1) (insertV m f) (insertV m t)) q)
  | unfold {g d n m f t e q} : Kinded .printed g f functorK → Kinded .printed g t star →
      Literal g d n m e (recTy f t) q → Literal g d n m (.unfold f t e) (layer f t)
        (.app (atTypes n (insertV m f) (insertV m t)) q)

/-- The input to both counterexamples is derivable using exactly the printed rules. -/
theorem literal_identity :
    Literal [] [] 0 0 (.tabs star (.lam (.var 0) (.var 0))) identityTy
      (preQuote .printed (polyId .repaired) 0 0) :=
  .tabs (.lam (.var rfl) (.var rfl))

/-- Counterexample to D.11, independent of any conversion rule. -/
theorem literal_pre_failure :
    ∃ e t q r, Literal [] [] 0 0 e t q ∧ Step q r := by
  obtain ⟨r, h⟩ := printed_pre_redex
  exact ⟨_, _, _, r, literal_identity, h⟩

/-- Leave the type of the third handler arbitrary because of Figure 29's free A. -/
@[expose] def literalWrap (third : Ty) (e : Tm) :=
  let v := Ty.var 0
  Tm.tabs unary (.lam (absType v) (.lam (appType v) (.lam third
    (.lam (tappType .printed v) (.lam (recursiveType true v) (.lam (recursiveType false v) e))))))

/-- Theorem 6.2 fails for literal application regardless of the third annotation. -/
theorem literal_quote_failure (third : Ty) :
    ∃ e t q r, Nonempty (Der .printed [] [] e t) ∧ Literal [] [] 0 0 e t q ∧
      Step (literalWrap third q) r := by
  obtain ⟨r, h⟩ := printed_pre_redex
  exact ⟨_, _, _, literalWrap third r, ⟨polyId .printed⟩, literal_identity,
    .tabs (.lam (.lam (.lam (.lam (.lam (.lam h))))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
