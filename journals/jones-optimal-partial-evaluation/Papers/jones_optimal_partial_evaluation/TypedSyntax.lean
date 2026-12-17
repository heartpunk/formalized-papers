module

public import Papers.jones_optimal_partial_evaluation.Calculus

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

/-- Figure 14 kinds. -/
inductive K where
  | star
  | arr : K → K → K
  deriving DecidableEq

/-- Surface types with bound variables represented by indices. -/
inductive Ty where
  | var : Nat → Ty
  | arrow : Ty → Ty → Ty
  | all : K → Ty → Ty
  | lam : K → Ty → Ty
  | app : Ty → Ty → Ty
  | mu
  | typecase
  deriving DecidableEq

/-- Rename free type variables across one binder. -/
@[expose] def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

/-- Capture-avoiding renaming of type variables. -/
@[expose] def Ty.rename (r : Nat → Nat) : Ty → Ty
  | .var i => .var (r i)
  | .arrow a b => .arrow (a.rename r) (b.rename r)
  | .app a b => .app (a.rename r) (b.rename r)
  | .all k b => .all k (b.rename (up r))
  | .lam k b => .lam k (b.rename (up r))
  | .mu => .mu
  | .typecase => .typecase

/-- Weaken under a type binder. -/
@[expose] def Ty.weaken (a : Ty) := a.rename Nat.succ

/-- Remove one type binder and substitute for it. -/
@[expose] def Ty.sub (i : Nat) (x : Ty) : Ty → Ty
  | .var j => if j < i then .var j else if i = j then x else .var (j-1)
  | .arrow a b => .arrow (Ty.sub i x a) (Ty.sub i x b)
  | .app a b => .app (Ty.sub i x a) (Ty.sub i x b)
  | .all k b => .all k (Ty.sub (i+1) x.weaken b)
  | .lam k b => .lam k (Ty.sub (i+1) x.weaken b)
  | .mu => .mu
  | .typecase => .typecase

/-- Fixed point applied to a functor and its type argument. -/
@[expose] def recTy (f a : Ty) := Ty.app (.app .mu f) a

/-- One unfolding. -/
@[expose] def layer (f a : Ty) := Ty.app (.app f (.app .mu f)) a

/-- Typecase takes four handlers and the scrutinee. -/
@[expose] def branch (a b c d t : Ty) :=
  Ty.app (.app (.app (.app (.app .typecase a) b) c) d) t

/-- Type equivalence, with alpha renaming built into the index representation.
Weakening the third handler implements the printed freshness condition. -/
inductive Equal : Ty → Ty → Prop where
  | refl (a) : Equal a a
  | symm {a b} : Equal a b → Equal b a
  | trans {a b c} : Equal a b → Equal b c → Equal a c
  | arrow {a b c d} : Equal a c → Equal b d → Equal (.arrow a b) (.arrow c d)
  | all {a b k} : Equal a b → Equal (.all k a) (.all k b)
  | lam {a b k} : Equal a b → Equal (.lam k a) (.lam k b)
  | app {a b c d} : Equal a c → Equal b d → Equal (.app a b) (.app c d)
  | beta (k a b) : Equal (.app (.lam k a) b) (Ty.sub 0 b a)
  | arrCase (a b c d x y) : Equal (branch a b c d (.arrow x y)) (.app (.app a x) y)
  | muCase (a b c d x y) : Equal (branch a b c d (recTy x y)) (.app (.app d x) y)
  | allCase (a b c d k t) :
      Equal (branch a b c d (.all k t)) (.app b (.all k (.app c.weaken t)))

/-- Figure 14 term syntax. -/
inductive Tm where
  | var : Nat → Tm
  | lam : Ty → Tm → Tm
  | app : Tm → Tm → Tm
  | tabs : K → Tm → Tm
  | tapp : Tm → Ty → Tm
  | fold : Ty → Ty → Tm → Tm
  | unfold : Ty → Ty → Tm → Tm
  deriving DecidableEq

/-- Simultaneously transform all types, tracking the type-binder depth. -/
@[expose] def Tm.mapTy (f : Nat → Ty → Ty) (k : Nat) : Tm → Tm
  | .var i => .var i
  | .lam a b => .lam (f k a) (b.mapTy f k)
  | .app a b => .app (a.mapTy f k) (b.mapTy f k)
  | .tabs l b => .tabs l (b.mapTy f (k+1))
  | .tapp b a => .tapp (b.mapTy f k) (f k a)
  | .fold a b t => .fold (f k a) (f k b) (t.mapTy f k)
  | .unfold a b t => .unfold (f k a) (f k b) (t.mapTy f k)

/-- Shift term indices. Type binders do not change the term depth. -/
@[expose] def Tm.lift (k : Nat) : Tm → Tm
  | .var i => .var (if i < k then i else i+1)
  | .lam a b => .lam a (b.lift (k+1))
  | .app a b => .app (a.lift k) (b.lift k)
  | .tabs l b => .tabs l (b.lift k)
  | .tapp b a => .tapp (b.lift k) a
  | .fold a b t => .fold a b (t.lift k)
  | .unfold a b t => .unfold a b (t.lift k)

/-- Shift all free type variables in a term. -/
@[expose] def Tm.raise := Tm.mapTy (fun k => Ty.rename (fun i => if i < k then i else i+1)) 0

/-- Term substitution respects both kinds of binder. -/
@[expose] def Tm.sub (k : Nat) (x : Tm) : Tm → Tm
  | .var i => if i < k then .var i else if i = k then x else .var (i-1)
  | .lam a b => .lam a (Tm.sub (k+1) (x.lift 0) b)
  | .app a b => .app (Tm.sub k x a) (Tm.sub k x b)
  | .tabs l b => .tabs l (Tm.sub k x.raise b)
  | .tapp b a => .tapp (Tm.sub k x b) a
  | .fold a b t => .fold a b (Tm.sub k x t)
  | .unfold a b t => .unfold a b (Tm.sub k x t)

/-- Weaken a type under k new binders. -/
@[expose] def liftMany (x : Ty) : Nat → Ty
  | 0 => x
  | n+1 => (liftMany x n).weaken

/-- Type substitution into a term removes the innermost type binder. -/
@[expose] def Tm.instantiate (e : Tm) (x : Ty) :=
  e.mapTy (fun k => Ty.sub k (liftMany x k)) 0

/-- Figure 14 compatible reduction, including the unrestricted fold/unfold rule. -/
inductive Step : Tm → Tm → Prop where
  | beta (a b x) : Step (.app (.lam a b) x) (Tm.sub 0 x b)
  | typeBeta (k e a) : Step (.tapp (.tabs k e) a) (e.instantiate a)
  | cancel (f t g u e) : Step (.unfold f t (.fold g u e)) e
  | left {e r x} : Step e r → Step (.app e x) (.app r x)
  | right {e r x} : Step e r → Step (.app x e) (.app x r)
  | tapp {e r a} : Step e r → Step (.tapp e a) (.tapp r a)
  | lam {e r a} : Step e r → Step (.lam a e) (.lam a r)
  | tabs {e r k} : Step e r → Step (.tabs k e) (.tabs k r)
  | fold {e r f a} : Step e r → Step (.fold f a e) (.fold f a r)
  | unfold {e r f a} : Step e r → Step (.unfold f a e) (.unfold f a r)

/-- Definition 6.1. -/
@[expose] def te : Tm → Term
  | .var i => .var i
  | .lam _ b => .lam (te b)
  | .app f x => .app (te f) (te x)
  | .tabs _ b | .tapp b _ | .fold _ _ b | .unfold _ _ b => te b

/-- Definition 6.2. -/
@[expose] def Time (e : Tm) := TimeCBV (te e)

theorem erase_map (e : Tm) (f : Nat → Ty → Ty) (k : Nat) : te (e.mapTy f k) = te e := by
  induction e generalizing k <;> simp_all [te, Tm.mapTy]

theorem erase_lift (e : Tm) (k : Nat) : te (e.lift k) = shift k (te e) := by
  induction e generalizing k <;> simp_all [te, Tm.lift, shift]

theorem erase_sub (e x : Tm) (k : Nat) : te (Tm.sub k x e) = subst k (te x) (te e) := by
  induction e generalizing k x with
  | var => simp only [Tm.sub, te, subst]; split <;> try split
           all_goals rfl
  | _ => simp_all [Tm.sub, te, subst, Tm.raise, erase_map, erase_lift]

end Typed

end Papers.jones_optimal_partial_evaluation
