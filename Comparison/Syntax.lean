/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import King1976.Basic
import Papers.arxiv_2606_21698.WhileExamples
import Papers.symbolic_execution_formally_explained.Basic

/-! Native expression translations and syntactic layout certificates. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

/-- FAC §2 permits arbitrary total operations. Instantiate it independently at the integers. -/
inductive Op where
  | const (n : Int)
  | plus
  | times

inductive Test where
  | equals
  | less

abbrev ints : Papers.symbolic_execution_formally_explained.Signature where
  V := Int
  F := Op
  ar
    | .const _ => 0
    | .plus | .times => 2
  op
    | .const n, _ => n
    | .plus, args => args 0 + args 1
    | .times, args => args 0 * args 1
  P := Test
  pa := fun _ => 2
  test
    | .equals, args => decide (args 0 = args 1)
    | .less, args => decide (args 0 < args 1)

abbrev FE := Papers.symbolic_execution_formally_explained.Expr ints Nat
abbrev FB := Papers.symbolic_execution_formally_explained.Cond ints Nat
abbrev FC := Basic.Concrete ints Nat
abbrev IC := Concrete While.lang

def iExpr : King1976.Expr → While.Term
  | .var x => .var x
  | .lit n => While.lit n
  | .add a b => While.add (iExpr a) (iExpr b)
  | .mul a b => While.mul (iExpr a) (iExpr b)

def iCond : Cond → While.Test
  | .true => top While.lang
  | .eq a b => While.eq (iExpr a) (iExpr b)
  | .lt a b => While.lt (iExpr a) (iExpr b)
  | .and a b => conj (L := While.lang) (iCond a) (iCond b)
  | .not b => .op .neg (fun _ => iCond b)

def two {A : Type} (x y : A) (i : Fin 2) := if i.val = 0 then x else y

def fExpr : King1976.Expr → FE
  | .var x => .var x
  | .lit n => .app (.const n) Fin.elim0
  | .add a b => .app .plus (two (fExpr a) (fExpr b))
  | .mul a b => .app .times (two (fExpr a) (fExpr b))

def fCond : Cond → FB
  | .true => .top
  | .eq a b => .atom .equals (two (fExpr a) (fExpr b))
  | .lt a b => .atom .less (two (fExpr a) (fExpr b))
  | .and a b => .conj (fCond a) (fCond b)
  | .not b => .neg (fCond b)

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {x y : α} {u v : β}
    (a : x = y) (b : u = v) : f x u = f y v := by cases a; cases b; rfl

theorem evalI (v : ConcreteStore) (e : King1976.Expr) :
    (iExpr e).eval While.integers v = e.evalConcrete v := by
  induction e with
  | var | lit => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb

theorem evalF (v : ConcreteStore) (e : King1976.Expr) :
    (fExpr e).eval v = e.evalConcrete v := by
  induction e with
  | var | lit => rfl
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb

theorem guardI (v : ConcreteStore) (g : Cond) :
    truth (L := While.lang) v (iCond g) = g.evalConcrete v := by
  induction g with
  | true => rfl
  | eq a b => exact congrArg₂ (fun x y : Int => decide (x = y)) (evalI v a) (evalI v b)
  | lt a b => exact congrArg₂ (fun x y : Int => decide (x < y)) (evalI v a) (evalI v b)
  | and _ _ ha hb => exact congrArg₂ Bool.and ha hb
  | not _ h => exact congrArg Bool.not h

theorem guardF (v : ConcreteStore) (g : Cond) :
    (fCond g).eval v = g.evalConcrete v := by
  induction g with
  | true => rfl
  | eq a b => exact congrArg₂ (fun x y : Int => decide (x = y)) (evalF v a) (evalF v b)
  | lt a b => exact congrArg₂ (fun x y : Int => decide (x < y)) (evalF v a) (evalF v b)
  | and _ _ ha hb => exact congrArg₂ Bool.and ha hb
  | not _ h => exact congrArg Bool.not h

/-- A structured index for the three translations. There is no evaluator for this type.
The end of a run is represented separately, never by an extra skip transition. -/
inductive Code where
  | assign (x : Nat) (e : King1976.Expr)
  | seq (a b : Code)
  | branch (g : Cond) (a b : Code)
  | loop (g : Cond) (a : Code)

def iCode : Code → While.Stmt
  | .assign x e => While.assign x (iExpr e)
  | .seq a b => While.seq (iCode a) (iCode b)
  | .branch g a b => While.ite (iCond g) (iCode a) (iCode b)
  | .loop g a => While.loop (iCond g) (iCode a)

def fCode : Code → Basic.Program ints Nat
  | .assign x e => [.assign x (fExpr e)]
  | .seq a b => fCode a ++ fCode b
  | .branch g a b => [.choice (fCond g) (fCode a) (fCode b)]
  | .loop g a => [.loop (fCond g) (fCode a)]

/-- The two labels are the entry and continuation. Only the outermost continuation
must contain halt. The loop body jumps back to the guard, even under nested sequences. -/
inductive Layout (p : King1976.Program) : Code → Label → Label → Prop
  | assign {l x e k} (atLabel : p l = some (.assign x e k)) : Layout p (.assign x e) l k
  | seq {l m k a b} (first : Layout p a l m) (rest : Layout p b m k) :
      Layout p (.seq a b) l k
  | branch {l t u g a b k} (atLabel : p l = some (.branch g t u))
      (yes : Layout p a t k) (no : Layout p b u k) : Layout p (.branch g a b) l k
  | loop {l t g a k} (atLabel : p l = some (.branch g t k)) (body : Layout p a t l) :
      Layout p (.loop g a) l k

end Comparison
