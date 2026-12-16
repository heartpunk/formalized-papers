module

/- Source paper attribution (adapted work):
Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen,
“Compositional Correctness and Completeness for Symbolic Partial Order Reduction”,
CONCUR 2023, article 9. https://doi.org/10.4230/LIPIcs.CONCUR.2023.9
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties.
This AI-assisted adaptation gives Lean definitions, proofs and checks. No endorsement
by the authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.compositional_symbolic_por

/-- Variables as in §5.2. -/
abbrev Var := String

/-- Arithmetic expressions in Definition 2.1. -/
inductive Expr where
  | num (n : Nat)
  | var (x : Var)
  | add (a b : Expr)

/-- Boolean expressions in Definition 2.1. -/
inductive Guard where
  | yes
  | no
  | neg (b : Guard)
  | and (a b : Guard)
  | le (a b : Expr)

/-- Figure 2. Sequential and parallel composition are both binary. -/
inductive Stmt where
  | assign (x : Var) (e : Expr)
  | seq (a b : Stmt)
  | par (a b : Stmt)
  | cond (b : Guard) (yes no : Stmt)
  | loop (b : Guard) (body : Stmt)
  | skip

/-- Definition 2.2. -/
abbrev Sub := Var → Expr

/-- Definition 2.3. -/
abbrev Val := Var → Nat

variable {α : Type}

/-- A single update on a total map. -/
@[expose] def setVar (m : Var → α) (x : Var) (v : α) (y : Var) : α :=
  if y = x then v else m y

/-- Simultaneous substitution into an arithmetic expression. -/
@[expose] def Expr.sub (σ : Sub) : Expr → Expr
  | .num n => .num n
  | .var x => σ x
  | .add a b => .add (a.sub σ) (b.sub σ)

/-- Simultaneous substitution into a guard. -/
@[expose] def Guard.sub (σ : Sub) : Guard → Guard
  | .yes => .yes
  | .no => .no
  | .neg b => .neg (b.sub σ)
  | .and a b => .and (a.sub σ) (b.sub σ)
  | .le a b => .le (a.sub σ) (b.sub σ)

/-- Arithmetic evaluation. -/
@[expose] def Expr.eval (v : Val) : Expr → Nat
  | .num n => n
  | .var x => v x
  | .add a b => a.eval v + b.eval v

/-- Boolean evaluation. -/
@[expose] def Guard.eval (v : Val) : Guard → Bool
  | .yes => true
  | .no => false
  | .neg b => !(b.eval v)
  | .and a b => a.eval v && b.eval v
  | .le a b => decide (a.eval v ≤ b.eval v)

/-- The paper's composition of a valuation with a substitution. -/
@[expose] def realize (v : Val) (σ : Sub) (x : Var) : Nat := (σ x).eval v

/-- Substitution followed by evaluation computes the composition on expressions. -/
theorem Expr.eval_sub (e : Expr) (v : Val) (σ : Sub) :
    (e.sub σ).eval v = e.eval (realize v σ) := by
  induction e with
  | add a b ha hb => simp only [sub, eval, ha, hb]
  | _ => rfl

/-- The same substitution property for guards. -/
theorem Guard.eval_sub (g : Guard) (v : Val) (σ : Sub) :
    (g.sub σ).eval v = g.eval (realize v σ) := by
  induction g <;> simp_all only [sub, eval, Expr.eval_sub]

/-- The assignment case of the store correspondence. -/
theorem realize_set (v : Val) (σ : Sub) (x : Var) (e : Expr) :
    realize v (setVar σ x (e.sub σ)) =
      setVar (realize v σ) x (e.eval (realize v σ)) := by
  funext y
  by_cases h : y = x <;> simp [realize, setVar, h, Expr.eval_sub]

/-- Definitions 2.4 and 2.5. Traces grow on the right. -/
inductive Trace (α : Type) where
  | empty
  | snoc (t : Trace α) (e : α)

/-- Concatenation in chronological order. -/
@[expose] def Trace.cat (t : Trace α) : Trace α → Trace α
  | .empty => t
  | .snoc u e => .snoc (t.cat u) e

/-- A list view for permutation tests, in chronological order. -/
@[expose] def Trace.events : Trace α → List α
  | .empty => []
  | .snoc t e => t.events ++ [e]

/-- The payload of an assignment in either kind of trace. -/
structure Write where
  /-- Target variable. -/
  x : Var
  /-- Unevaluated right hand side. -/
  e : Expr

/-- Definition 2.4. Guards appear only in symbolic traces. -/
inductive Event where
  | write (w : Write)
  | test (b : Guard)

/-- A symbolic trace. -/
abbrev Sym := Trace Event

/-- Definition 2.5. Concrete traces record the original expressions. -/
abbrev Con := Trace Write

/-- Definition 2.6. Fold a symbolic trace from any initial substitution. -/
@[expose] def finalSub (σ : Sub) : Sym → Sub
  | .empty => σ
  | .snoc t (.test _) => finalSub σ t
  | .snoc t (.write w) => setVar (finalSub σ t) w.x (w.e.sub (finalSub σ t))

/-- Definition 2.7. Fold a concrete trace, evaluating in each current valuation. -/
@[expose] def finalVal (v : Val) : Con → Val
  | .empty => v
  | .snoc t w => setVar (finalVal v t) w.x (w.e.eval (finalVal v t))

/-- The paper omits the initial substitution when it is the identity. -/
@[expose] def subst (t : Sym) : Sub := finalSub Expr.var t

/-- Definition 2.10. The guard uses the substitution of the preceding prefix. -/
@[expose] def pc : Sym → Guard
  | .empty => .yes
  | .snoc t (.write _) => pc t
  | .snoc t (.test b) => .and (pc t) (b.sub (subst t))

/-- Satisfaction of the path condition. -/
@[expose] def Feasible (v : Val) (t : Sym) : Prop := (pc t).eval v = true

/-- Feasibility when recording a guard. -/
theorem feasible_test {v : Val} {t : Sym} {b : Guard} :
    Feasible v (.snoc t (.test b)) ↔ Feasible v t ∧ b.eval (realize v (subst t)) = true := by
  simp only [Feasible, pc, Guard.eval, Bool.and_eq_true, Guard.eval_sub]

/-- Feasibility when recording the negative branch. -/
theorem feasible_neg {v : Val} {t : Sym} {b : Guard} :
    Feasible v (.snoc t (.test (.neg b))) ↔
      Feasible v t ∧ b.eval (realize v (subst t)) = false := by
  rw [feasible_test, Guard.eval, Bool.not_eq_true']

/-- Lemma 2.11, path condition monotonicity. -/
theorem feasible_prefix {v : Val} {t : Sym} {e : Event}
    (h : Feasible v (.snoc t e)) : Feasible v t := by
  cases e with
  | write => exact h
  | test => exact (feasible_test.mp h).1

/-- Definition 2.12. Composition always uses the original valuation. -/
@[expose] def Abstracts (v : Val) (t : Sym) (u : Con) : Prop :=
  Feasible v t ∧ finalVal v u = realize v (subst t)

/-- Empty traces correspond under any valuation. -/
theorem empty_abstracts (v : Val) : Abstracts v .empty .empty := ⟨rfl, rfl⟩

end Papers.compositional_symbolic_por
