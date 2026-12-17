module

public import Papers.jones_optimal_partial_evaluation.Handlers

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

/-- Insert the representation family underneath m local type binders. -/
@[expose] def insertV (m : Nat) (t : Ty) :=
  t.rename (fun i => if i < m then i else i+1)

/-- Instantiate a handler at two types. -/
@[expose] def atTypes (i : Nat) (a b : Ty) := Tm.tapp (.tapp (.var i) a) b

/-- Figure 16 on explicit derivations. n counts local term variables before the handlers.
The conversion clause is supplied by the proof of D.5 on page 48. -/
@[expose] def preQuote (s : Version) {g d e t} (p : Der .repaired g d e t)
    (n m : Nat) : Tm :=
  match p with
  | @Der.var _ _ _ i _ _ => .var i
  | @Der.lam _ _ _ a _ b _ q =>
    .app (atTypes (n+5) (insertV m a) (insertV m b))
      (.lam (.app (.var m) (insertV m a)) (preQuote s q (n+1) m))
  | @Der.app _ _ _ _ _ a b f x =>
    .app (.app (atTypes (n+4) (insertV m a) (insertV m b))
      (preQuote s f n m)) (preQuote s x n m)
  | @Der.tabs _ _ _ k _ b q =>
    let u := insertV (m+1) b
    .app (.app (.app (.app (.tapp (.var (n+3)) (.all k u))
      (isAll s k u)) (stripAll k)) (underAll k u)) (.tabs k (preQuote s q n (m+1)))
  | @Der.tapp _ _ _ _ k b a q _ =>
    let u := insertV (m+1) b
    .app (.app (.app (atTypes (n+2) (.all k u) (insertV m (Ty.sub 0 a b)))
      (isAll s k u)) (inst k u (insertV m a))) (preQuote s q n m)
  | @Der.fold _ _ _ f a _ _ _ q =>
    .app (atTypes (n+1) (insertV m f) (insertV m a)) (preQuote s q n m)
  | @Der.unfold _ _ _ f a _ _ _ q =>
    .app (atTypes n (insertV m f) (insertV m a)) (preQuote s q n m)
  | .conv q _ _ => preQuote s q n m

/-- Closed quotation with a choice of evidence generator. -/
@[expose] def represent (s : Version) {e t} (p : Der .repaired [] [] e t) :=
  wrap s (preQuote s p 0 0)

/-- D.11 for direct generation of specialized evidence. -/
theorem preQuote_normal {g d e t} (p : Der .repaired g d e t) (n m : Nat) :
    Value (preQuote .repaired p n m) := by
  induction p generalizing n m with
  | var _ => exact .neutral (.var _)
  | lam _ _ ih => exact .neutral (.app (.tapp (.tapp (.var _))) (.lam (ih _ _)))
  | app _ _ ih jh =>
    exact .neutral (.app (.app (.tapp (.tapp (.var _))) (ih _ _)) (jh _ _))
  | tabs _ ih =>
    exact .neutral (.app (.app (.app (.app (.tapp (.var _)) (isAll_normal _ _))
      (strip_normal _)) (under_normal _ _)) (.tabs (ih _ _)))
  | tapp _ _ ih =>
    exact .neutral (.app (.app (.app (.tapp (.tapp (.var _))) (isAll_normal _ _))
      (inst_normal _ _ _)) (ih _ _))
  | fold _ _ _ ih | unfold _ _ _ ih =>
    exact .neutral (.app (.tapp (.tapp (.var _))) (ih _ _))
  | conv _ _ _ ih => exact ih _ _

/-- Theorem 6.2 for the artifact-backed quoter. -/
theorem represent_normal {e t} (p : Der .repaired [] [] e t) :
    Value (represent .repaired p) := wrap_normal _ (preQuote_normal p 0 0)

/-- A closed input using only rules common to both versions. -/
@[expose] def polyId (v : Version) :
    Der v [] [] (.tabs star (.lam (.var 0) (.var 0))) identityTy :=
  .tabs (.lam (.var rfl) (.var rfl))

/-- D.11 fails under literal expansion of the evidence terms. -/
theorem printed_pre_redex : ∃ e, Step (preQuote .printed (polyId .repaired) 0 0) e :=
  ⟨_, .left (.left (.left (.right (.tabs (.lam (.right (.tabs (.typeBeta _ _ _))))))))⟩

/-- The redex survives the six handler binders and type abstraction of Theorem 6.2. -/
theorem printed_quote_redex : ∃ e, Step (represent .printed (polyId .repaired)) e := by
  obtain ⟨e, h⟩ := printed_pre_redex
  exact ⟨wrap .printed e, .tabs (.lam (.lam (.lam (.lam (.lam (.lam h))))))⟩

end Typed

end Papers.jones_optimal_partial_evaluation
