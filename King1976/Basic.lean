module

@[expose] public section

/-!
# King 1976: Symbolic Execution and Program Testing

Formalization of:
  James C. King, "Symbolic Execution and Program Testing,"
  Communications of the ACM, Vol. 19, No. 7, July 1976.
  DOI: 10.1145/360248.360252

The paper introduces symbolic execution: running a program with symbolic
inputs instead of concrete values, collecting path conditions that describe
which inputs take each execution path.

We model the ideal integer fragment of §§2–5. Each variable has an initial
input. Subtraction uses multiplication by -1. Halt returns the whole store.
Missing labels are stuck. Instead of just testing nonnegativity, guards can
use equality, strict order, conjunction and negation. Statements carry their
successor labels, so GO TO takes no separate step. We omit dynamic reads,
uninitialized values, EFFIGY, program proofs and a polynomial constraint solver.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace King1976

def write {α : Type} (s : Nat → α) (x : Nat) (v : α) : Nat → α :=
  fun y => if y = x then v else s y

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
      some ⟨write cfg.store x v, next⟩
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
      [⟨write cfg.store x symVal, cfg.pc, next⟩]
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
    {conStore : ConcreteStore} (hσ : σ.evalAt ι = conStore) :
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
    {conStore : ConcreteStore} (hσ : σ.evalAt ι = conStore) :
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

    Forward direction of §5 for one step. -/
theorem symbolic_step_sound (prog : Program) (sym : SymConfig)
    (ι : InputAssignment) (con con' : ConcreteConfig)
    (hRep : sym.represents ι con)
    (hStep : concreteStep prog con = some con') :
    ∃ sym' ∈ symbolicStep prog sym,
      sym'.represents ι con' := by
  rcases sym with ⟨s, pc, l⟩
  rcases con with ⟨t, k⟩
  change s.evalAt ι = t ∧ pc.eval ι = true ∧ l = k at hRep
  obtain ⟨rfl, hp, rfl⟩ := hRep
  cases h : prog l with
  | none => simp [concreteStep, h] at hStep
  | some a =>
    cases a with
    | halt => simp [concreteStep, h] at hStep
    | assign x e n =>
      simp [concreteStep, h] at hStep
      subst con'
      simp [symbolicStep, h, SymConfig.represents, hp]
      funext y
      by_cases hy : y = x
      · simpa [SymStore.evalAt, write, hy] using eval_toSym ι s e rfl
      · simp [SymStore.evalAt, write, hy]
    | branch c a b =>
      cases hc : c.evalConcrete (s.evalAt ι) <;>
        simp [concreteStep, h, hc] at hStep <;> subst con' <;>
        simp [symbolicStep, h, SymConfig.represents, PathCondition.eval, hp,
          eval_toPC ι s c rfl, hc]

/-! ## Feasible paths (§4) and commutativity (§5)

The raw successor list keeps both guards. Only Leaf.halt requires a witness.
Leaf.realize propagates that witness back through each step. King1976.Tree
compares these paths with King's rule that keeps the old condition when a
branch is forced. -/

def instantiate (i : InputAssignment) (s : SymConfig) : ConcreteConfig :=
  ⟨s.store.evalAt i, s.label⟩

theorem step_exact (p : Program) (s t : SymConfig) (i : InputAssignment)
    (h : t ∈ symbolicStep p s) (ht : t.pc.eval i = true) :
    s.pc.eval i = true ∧ concreteStep p (instantiate i s) = some (instantiate i t) ∧
    ∀ u ∈ symbolicStep p s, u.pc.eval i = true → u = t := by
  cases hp : p s.label with
  | none => simp [symbolicStep, hp] at h
  | some a =>
    cases a with
    | halt => simp [symbolicStep, hp] at h
    | assign x e n =>
      simp [symbolicStep, hp] at h
      subst t
      simp [instantiate, concreteStep, symbolicStep, hp, ht]
      apply congrArg (fun store => ConcreteConfig.mk store n)
      funext y
      by_cases hy : y = x
      · simpa [write, SymStore.evalAt, hy] using (eval_toSym i s.store e rfl).symm
      · simp [write, SymStore.evalAt, hy]
    | branch c a b =>
      simp [symbolicStep, hp] at h
      rcases h with rfl | rfl <;>
        simp [PathCondition.eval, eval_toPC i s.store c rfl] at ht <;>
        simp [instantiate, concreteStep, symbolicStep, hp, PathCondition.eval,
          eval_toPC i s.store c rfl, ht.1, ht.2]

inductive Leaf (p : Program) : SymConfig → List SymConfig → SymConfig → Prop
  | halt {s} : p s.label = some .halt → (∃ i, s.pc.eval i = true) → Leaf p s [] s
  | step {s t xs z} : t ∈ symbolicStep p s → Leaf p t xs z → Leaf p s (t :: xs) z

inductive Run (p : Program) : ConcreteConfig → List ConcreteConfig → ConcreteConfig → Prop
  | halt {s} : p s.label = some .halt → Run p s [] s
  | step {s t xs z} : concreteStep p s = some t → Run p t xs z → Run p s (t :: xs) z

variable {p : Program} {s z : SymConfig} {xs : List SymConfig}

theorem Leaf.realize (h : Leaf p s xs z) (i : InputAssignment) (hz : z.pc.eval i = true) :
    s.pc.eval i = true ∧
    Run p (instantiate i s) (xs.map (instantiate i)) (instantiate i z) := by
  induction h with
  | halt hp _ => exact ⟨hz, .halt hp⟩
  | step he _ ih =>
    obtain ⟨ht, hr⟩ := ih hz
    obtain ⟨hs, hc, _⟩ := step_exact _ _ _ i he ht
    exact ⟨hs, .step hc hr⟩

theorem Leaf.witness (h : Leaf p s xs z) :
    ∃ i, Run p (instantiate i s) (xs.map (instantiate i)) (instantiate i z) ∧
      z.pc.eval i = true := by
  have : ∃ i, z.pc.eval i = true := by
    induction h with
    | halt _ h => exact h
    | step _ _ ih => exact ih
  obtain ⟨i, hi⟩ := this
  exact ⟨i, (h.realize i hi).2, hi⟩

theorem Leaf.unique {ys w} (h : Leaf p s xs z) (g : Leaf p s ys w)
    (i : InputAssignment) (hz : z.pc.eval i = true) (hw : w.pc.eval i = true) :
    xs = ys ∧ z = w := by
  induction h generalizing ys w with
  | halt hp _ =>
    cases g with
    | halt => exact ⟨rfl, rfl⟩
    | step he _ => simp [symbolicStep, hp] at he
  | step he tail ih =>
    cases g with
    | halt hp _ => simp [symbolicStep, hp] at he
    | step hf rest =>
      have eq := (step_exact _ _ _ i he (tail.realize i hz).1).2.2 _ hf (rest.realize i hw).1
      subst_vars
      obtain ⟨rfl, rfl⟩ := ih rest hz hw
      exact ⟨rfl, rfl⟩

theorem commutativity (entry : Label) (i : InputAssignment) (cs : List ConcreteConfig)
    (out : ConcreteConfig) :
    Run p ⟨i, entry⟩ cs out ↔
      ∃ ts u, Leaf p (.init entry) ts u ∧ u.pc.eval i = true ∧
        ts.map (instantiate i) = cs ∧ instantiate i u = out := by
  suffices lift : ∀ {c cs out}, Run p c cs out → ∀ s : SymConfig, s.represents i c →
      ∃ ts u, Leaf p s ts u ∧ u.pc.eval i = true ∧
        ts.map (instantiate i) = cs ∧ instantiate i u = out by
    constructor
    · exact fun h => lift h _ ⟨rfl, rfl, rfl⟩
    · rintro ⟨ts, u, h, hu, rfl, rfl⟩
      exact (h.realize i hu).2
  intro c cs out h
  induction h with
  | halt hp =>
    rintro s ⟨hs, hv, hl⟩
    exact ⟨[], s, .halt (hl.symm ▸ hp) ⟨i, hv⟩, hv, rfl, by simp [instantiate, hs, hl]⟩
  | step he _ ih =>
    intro s hr
    obtain ⟨t, ht, hr'⟩ := symbolic_step_sound p s i _ _ hr he
    obtain ⟨ts, u, h, hu, rfl, rfl⟩ := ih t hr'
    exact ⟨t :: ts, u, .step ht h, hu, by simp [instantiate, hr'.1, hr'.2.2], rfl⟩

end King1976
