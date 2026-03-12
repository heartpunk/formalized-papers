/-!
# King 1976: Symbolic Execution and Program Testing

Formalization of:
  James C. King, "Symbolic Execution and Program Testing,"
  Communications of the ACM, Vol. 19, No. 7, July 1976.
  DOI: 10.1145/360248.360252

The paper introduces symbolic execution: running a program with symbolic
inputs instead of concrete values, collecting path conditions that describe
which inputs take each execution path.

## Core Concepts Formalized

1. **Programs** as sequences of statements (assign, branch, halt)
2. **Symbolic state** = (pc : PathCondition, store : Var → SymExpr, stmt : Stmt)
3. **Concrete state** = (store : Var → Value, stmt : Stmt)
4. **Symbolic execution** produces a tree of symbolic states
5. **Soundness**: every concrete execution corresponds to a path in the
   symbolic execution tree whose path condition is satisfied by the
   concrete inputs
-/

import Mathlib.Data.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace King1976

/-! ## Syntax: A Simple Imperative Language

King's paper uses a generic imperative language. We formalize a minimal
fragment sufficient to state the key theorems: assignment, conditional
branching, and halt. -/

/-- Variables are natural numbers (or any decidable type). -/
abbrev Var := Nat

/-- Concrete values. -/
abbrev Value := Int

/-- Expressions over variables. -/
inductive Expr where
  | lit : Value → Expr
  | var : Var → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  deriving DecidableEq, Repr

/-- Boolean conditions (guards for branches). -/
inductive Cond where
  | true
  | eq : Expr → Expr → Cond
  | lt : Expr → Expr → Cond
  | and : Cond → Cond → Cond
  | not : Cond → Cond
  deriving DecidableEq, Repr

/-- Labeled statements. A program is a map from labels to statements. -/
abbrev Label := Nat

inductive Stmt where
  | assign : Var → Expr → Label → Stmt    -- x := e; goto next
  | branch : Cond → Label → Label → Stmt  -- if c then goto l₁ else goto l₂
  | halt : Stmt
  deriving DecidableEq, Repr

/-- A program is a partial map from labels to statements. -/
def Program := Label → Option Stmt

/-! ## Concrete Semantics -/

/-- A concrete store maps variables to values. -/
def ConcreteStore := Var → Value

/-- Evaluate a concrete expression. -/
def Expr.evalConcrete (σ : ConcreteStore) : Expr → Value
  | .lit v => v
  | .var x => σ x
  | .add e₁ e₂ => e₁.evalConcrete σ + e₂.evalConcrete σ
  | .mul e₁ e₂ => e₁.evalConcrete σ * e₂.evalConcrete σ

/-- Evaluate a concrete condition. -/
def Cond.evalConcrete (σ : ConcreteStore) : Cond → Bool
  | .true => Bool.true
  | .eq e₁ e₂ => decide (e₁.evalConcrete σ = e₂.evalConcrete σ)
  | .lt e₁ e₂ => decide (e₁.evalConcrete σ < e₂.evalConcrete σ)
  | .and c₁ c₂ => c₁.evalConcrete σ && c₂.evalConcrete σ
  | .not c => !(c.evalConcrete σ)

/-- A concrete configuration: store + current label. -/
structure ConcreteConfig where
  store : ConcreteStore
  label : Label

/-- One step of concrete execution. -/
def concreteStep (prog : Program) (cfg : ConcreteConfig) :
    Option ConcreteConfig :=
  match prog cfg.label with
  | none => none
  | some .halt => none
  | some (.assign x e next) =>
      let v := e.evalConcrete cfg.store
      some ⟨Function.update cfg.store x v, next⟩
  | some (.branch c l₁ l₂) =>
      if c.evalConcrete cfg.store then some ⟨cfg.store, l₁⟩
      else some ⟨cfg.store, l₂⟩

/-! ## Symbolic Semantics -/

/-- Symbolic expressions: like Expr but with symbolic input variables. -/
inductive SymExpr where
  | input : Var → SymExpr          -- symbolic input (α_i in King's notation)
  | lit : Value → SymExpr
  | add : SymExpr → SymExpr → SymExpr
  | mul : SymExpr → SymExpr → SymExpr
  deriving DecidableEq, Repr

/-- A symbolic store maps variables to symbolic expressions. -/
def SymStore := Var → SymExpr

/-- The identity symbolic store: each variable maps to its own input symbol. -/
def SymStore.init : SymStore := fun x => .input x

/-- Lift a concrete expression to symbolic, substituting through a symbolic store. -/
def Expr.toSym (σ : SymStore) : Expr → SymExpr
  | .lit v => .lit v
  | .var x => σ x
  | .add e₁ e₂ => .add (e₁.toSym σ) (e₂.toSym σ)
  | .mul e₁ e₂ => .mul (e₁.toSym σ) (e₂.toSym σ)

/-- Symbolic path conditions. -/
inductive PathCondition where
  | true
  | eq : SymExpr → SymExpr → PathCondition
  | lt : SymExpr → SymExpr → PathCondition
  | and : PathCondition → PathCondition → PathCondition
  | not : PathCondition → PathCondition
  deriving DecidableEq, Repr

/-- Lift a concrete condition to a symbolic path condition. -/
def Cond.toPC (σ : SymStore) : Cond → PathCondition
  | .true => .true
  | .eq e₁ e₂ => .eq (e₁.toSym σ) (e₂.toSym σ)
  | .lt e₁ e₂ => .lt (e₁.toSym σ) (e₂.toSym σ)
  | .and c₁ c₂ => .and (c₁.toPC σ) (c₂.toPC σ)
  | .not c => .not (c.toPC σ)

/-- A symbolic configuration: symbolic store + path condition + current label. -/
structure SymConfig where
  store : SymStore
  pc : PathCondition
  label : Label

/-- Initial symbolic configuration at a given entry label. -/
def SymConfig.init (entry : Label) : SymConfig :=
  ⟨SymStore.init, .true, entry⟩

/-- One step of symbolic execution. Returns a list (branching produces two). -/
def symbolicStep (prog : Program) (cfg : SymConfig) :
    List SymConfig :=
  match prog cfg.label with
  | none => []
  | some .halt => []
  | some (.assign x e next) =>
      let symVal := e.toSym cfg.store
      [⟨Function.update cfg.store x symVal, cfg.pc, next⟩]
  | some (.branch c l₁ l₂) =>
      let symCond := c.toPC cfg.store
      [ ⟨cfg.store, .and cfg.pc symCond, l₁⟩,
        ⟨cfg.store, .and cfg.pc (.not symCond), l₂⟩ ]

/-! ## Evaluation: Connecting Symbolic and Concrete

The key bridge: evaluating symbolic expressions under a concrete
assignment to the input variables recovers concrete values. -/

/-- An input assignment maps input variables to concrete values.
    This is King's "input vector." -/
def InputAssignment := Var → Value

/-- Evaluate a symbolic expression given concrete inputs. -/
def SymExpr.eval (ι : InputAssignment) : SymExpr → Value
  | .input x => ι x
  | .lit v => v
  | .add e₁ e₂ => e₁.eval ι + e₂.eval ι
  | .mul e₁ e₂ => e₁.eval ι * e₂.eval ι

/-- Evaluate a path condition given concrete inputs. -/
def PathCondition.eval (ι : InputAssignment) : PathCondition → Bool
  | .true => Bool.true
  | .eq e₁ e₂ => decide (e₁.eval ι = e₂.eval ι)
  | .lt e₁ e₂ => decide (e₁.eval ι < e₂.eval ι)
  | .and pc₁ pc₂ => pc₁.eval ι && pc₂.eval ι
  | .not pc => !(pc.eval ι)

/-- The concrete store induced by evaluating a symbolic store at inputs ι. -/
def SymStore.evalAt (ι : InputAssignment) (σ : SymStore) : ConcreteStore :=
  fun x => (σ x).eval ι

/-! ## Soundness Theorem

King's central result: if you run a program concretely with inputs ι starting
from the initial state, the resulting execution trace corresponds to a path
in the symbolic execution tree whose path condition is satisfied by ι.

We state this as a simulation: concrete steps are tracked by symbolic steps. -/

/-- A symbolic configuration `sym` represents a concrete configuration `con`
    under input assignment `ι` when:
    1. The symbolic store evaluates to the concrete store
    2. The path condition is satisfied
    3. They're at the same label -/
def SymConfig.represents (sym : SymConfig) (ι : InputAssignment)
    (con : ConcreteConfig) : Prop :=
  sym.store.evalAt ι = con.store ∧
  sym.pc.eval ι = true ∧
  sym.label = con.label

/-- Key lemma: lifting a concrete expression through a symbolic store and
    then evaluating equals direct concrete evaluation.

    This is the homomorphism property that makes symbolic execution work. -/
theorem eval_toSym (ι : InputAssignment) (σ : SymStore) (e : Expr)
    (hσ : σ.evalAt ι = conStore) :
    (e.toSym σ).eval ι = e.evalConcrete conStore := by
  induction e with
  | lit v => simp [Expr.toSym, SymExpr.eval, Expr.evalConcrete]
  | var x =>
    simp [Expr.toSym, Expr.evalConcrete]
    rw [← hσ]
    rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp [Expr.toSym, SymExpr.eval, Expr.evalConcrete]
    rw [ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp [Expr.toSym, SymExpr.eval, Expr.evalConcrete]
    rw [ih₁, ih₂]

/-- Key lemma: lifting a condition through a symbolic store and evaluating
    equals direct concrete evaluation. -/
theorem eval_toPC (ι : InputAssignment) (σ : SymStore) (c : Cond)
    (hσ : σ.evalAt ι = conStore) :
    (c.toPC σ).eval ι = c.evalConcrete conStore := by
  induction c with
  | true => simp [Cond.toPC, PathCondition.eval, Cond.evalConcrete]
  | eq e₁ e₂ =>
    simp [Cond.toPC, PathCondition.eval, Cond.evalConcrete]
    rw [eval_toSym ι σ e₁ hσ, eval_toSym ι σ e₂ hσ]
  | lt e₁ e₂ =>
    simp [Cond.toPC, PathCondition.eval, Cond.evalConcrete]
    rw [eval_toSym ι σ e₁ hσ, eval_toSym ι σ e₂ hσ]
  | and c₁ c₂ ih₁ ih₂ =>
    simp [Cond.toPC, PathCondition.eval, Cond.evalConcrete]
    rw [ih₁, ih₂]
  | not c ih =>
    simp [Cond.toPC, PathCondition.eval, Cond.evalConcrete]
    rw [ih]

/-- **Soundness (one step):** If a symbolic config represents a concrete config,
    and the concrete config steps to con', then there exists a symbolic
    successor that represents con'.

    This is the core of King's Theorem 1. -/
theorem symbolic_step_sound (prog : Program) (sym : SymConfig)
    (ι : InputAssignment) (con con' : ConcreteConfig)
    (hRep : sym.represents ι con)
    (hStep : concreteStep prog con = some con') :
    ∃ sym' ∈ symbolicStep prog sym,
      sym'.represents ι con' := by
  obtain ⟨hStore, hPC, hLabel⟩ := hRep
  simp [concreteStep] at hStep
  simp [symbolicStep]
  rw [hLabel] at hStep ⊢
  -- Case split on the statement at the current label
  match hProg : prog con.label with
  | none => simp [hProg] at hStep
  | some .halt => simp [hProg] at hStep
  | some (.assign x e next) =>
    simp [hProg] at hStep ⊢
    refine ⟨⟨Function.update sym.store x (e.toSym sym.store), sym.pc, next⟩,
            Or.inl rfl, ?_, ?_, ?_⟩
    · -- store equality
      obtain ⟨rfl⟩ := hStep
      ext v
      simp [SymStore.evalAt, ConcreteStore]
      by_cases hv : v = x
      · subst hv
        simp [Function.update]
        exact eval_toSym ι sym.store e hStore
      · simp [Function.update, hv]
        change (sym.store v).eval ι = con.store v
        rw [← hStore]
        rfl
    · -- path condition
      obtain ⟨rfl⟩ := hStep
      exact hPC
    · -- label
      obtain ⟨rfl⟩ := hStep
      rfl
  | some (.branch c l₁ l₂) =>
    simp [hProg] at hStep ⊢
    by_cases hCond : c.evalConcrete con.store
    · -- true branch
      simp [hCond] at hStep
      refine ⟨⟨sym.store, .and sym.pc (c.toPC sym.store), l₁⟩,
              Or.inl rfl, ?_, ?_, ?_⟩
      · obtain ⟨rfl⟩ := hStep; exact hStore
      · simp [PathCondition.eval]
        rw [eval_toPC ι sym.store c hStore]
        simp [hPC, hCond]
      · obtain ⟨rfl⟩ := hStep; rfl
    · -- false branch
      simp [hCond] at hStep
      refine ⟨⟨sym.store, .and sym.pc (.not (c.toPC sym.store)), l₂⟩,
              Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
      · obtain ⟨rfl⟩ := hStep; exact hStore
      · simp [PathCondition.eval]
        rw [eval_toPC ι sym.store c hStore]
        simp [hPC, hCond]
      · obtain ⟨rfl⟩ := hStep; rfl

end King1976
