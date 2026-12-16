module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Trace

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Figure 4. First-order syntax, event algebra and reachability -/

/-- The primitive types can be extended by user sorts. Products and sums
use finite indices to represent tuples and constructor lists. -/
inductive Ty where
  | unit
  | bool
  | int
  | sort (id : Nat)
  | prod (n : Nat) (components : Fin n → Ty)
  | sum (n : Nat) (tags : Fin n → Nat) (payload : Fin n → Ty)

/-- Concrete first-order values. -/
inductive Const where
  | unit
  | bool (b : Bool)
  | int (z : Int)
  | other (sortId val : Nat)
  | tuple (n : Nat) (fields : Fin n → Const)
  | ctor (tag : Nat) (val : Const)

/-- Generated symbols and symbolic inputs have separate name spaces. -/
inductive Symbol where
  | input (τ : Ty) (name : Nat)
  | fresh (τ : Ty) (serial : Nat)

/-- A constant inhabits its declared first-order type. -/
inductive HasSort : Const → Ty → Prop where
  | unit : HasSort .unit .unit
  | bool (b : Bool) : HasSort (.bool b) .bool
  | int (z : Int) : HasSort (.int z) .int
  | other (i v : Nat) : HasSort (.other i v) (.sort i)
  | tuple {n} {xs : Fin n → Const} {ts : Fin n → Ty} :
      (∀ i, HasSort (xs i) (ts i)) → HasSort (.tuple n xs) (.prod n ts)
  | ctor {n} {tags : Fin n → Nat} {ts : Fin n → Ty} (i : Fin n) {v : Const} :
      HasSort v (ts i) → HasSort (.ctor (tags i) v) (.sum n tags ts)

/-- Raw assignments. Program.Sorted restricts these to the symbols in scope. -/
abbrev World := Symbol → Const

/-- Free program variables are allowed under binders in open predicates. -/
structure Env where
  /-- Interpretation of the symbolic variables. -/
  world : World
  /-- Local program variables in scope. -/
  localVar : Nat → Const

/-- Closed predicates have no remaining free program variables. -/
@[expose] def Env.closed (σ : World) : Env := ⟨σ, fun _ => .unit⟩

/-- Updating a local variable does not change the interpretation of symbols. -/
@[expose] def Env.bind (ρ : Env) (x : Nat) (c : Const) : Env :=
  { ρ with localVar := fun y => if y = x then c else ρ.localVar y }

/-- An arbitrary interpretation of the first-order primitives. -/
abbrev Ops := Nat → Const → Const

/-- First-order values of Figure 4, before substitution. -/
inductive Q where
  | val (c : Const)
  | var (x : Nat)
  | sym (x : Symbol)
  | tuple (n : Nat) (args : Fin n → Q)
  | ctor (tag : Nat) (arg : Q)
  | op (opId : Nat) (arg : Q)

/-- Evaluate the first-order fragment relative to an interpretation of the primitives. -/
@[expose] def Q.eval (op : Ops) (ρ : Env) : Q → Const
  | .val c => c
  | .var x => ρ.localVar x
  | .sym s => ρ.world s
  | .tuple n args => .tuple n (fun i => (args i).eval op ρ)
  | .ctor k q => .ctor k (q.eval op ρ)
  | .op f q => op f (q.eval op ρ)

/-- Path formula or event qualifier. -/
inductive Formula where
  | atom (q : Q)
  | bot
  | top
  | neg (p : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)

/-- Definition 4.1 with an environment for variables bound by the program or event. -/
@[expose] def Formula.holds (op : Ops) (ρ : Env) : Formula → Prop
  | .atom q => q.eval op ρ = .bool true
  | .bot => False
  | .top => True
  | .neg p => ¬p.holds op ρ
  | .conj p q => p.holds op ρ ∧ q.holds op ρ
  | .disj p q => p.holds op ρ ∨ q.holds op ρ

/-- The alphabet of concrete API calls. -/
structure Event where
  /-- API operation number. -/
  fn : Nat
  /-- Call argument. -/
  arg : Const
  /-- Call result. -/
  ret : Const

/-- A symbolic event before stratification. -/
inductive Qual where
  | atom (fn arg ret : Nat) (φ : Formula)
  | neg (q : Qual)
  | meet (p q : Qual)
  | join (p q : Qual)

/-- The argument and return variables are scoped only over the qualifier. -/
@[expose] def Qual.test (op : Ops) : Qual → Lit Env Event
  | .atom f a b φ => fun ρ e =>
    e.fn = f ∧ φ.holds op ((ρ.bind a e.arg).bind b e.ret)
  | .neg p => fun ρ e => ¬p.test op ρ e
  | .meet p q => fun ρ e => p.test op ρ e ∧ q.test op ρ e
  | .join p q => fun ρ e => p.test op ρ e ∨ q.test op ρ e

variable {W : Type}

/-- One optional qualifier per function, so the disjointness condition of
Definition 6.2 is structural. Absent functions have empty denotation. -/
abbrev Strat (W : Type) := Nat → Option (W → Const → Const → Prop)

namespace Strat

/-- Interpret the unique clause for the actual API call. -/
@[expose] def test (p : Strat W) : Lit W Event := fun σ e =>
  match p e.fn with
  | none => False
  | some φ => φ σ e.arg e.ret

/-- Complement negates the present clauses and adds all absent functions. -/
@[expose] def neg (p : Strat W) : Strat W := fun f =>
  match p f with
  | none => some fun _ _ _ => True
  | some φ => some fun σ a b => ¬φ σ a b

/-- Only the common functions occur in a conjunction. -/
@[expose] def meet (p q : Strat W) : Strat W := fun f =>
  match p f, q f with
  | some φ, some ψ => some fun σ a b => φ σ a b ∧ ψ σ a b
  | _, _ => none

/-- Unshared functions retain their original qualifiers in a disjunction. -/
@[expose] def join (p q : Strat W) : Strat W := fun f =>
  match p f, q f with
  | some φ, some ψ => some fun σ a b => φ σ a b ∨ ψ σ a b
  | some φ, none => some φ
  | none, s => s

/-- Definition 6.2 preserves the EBA complement. -/
theorem neg_correct (p : Strat W) (σ : W) (e : Event) :
    test (neg p) σ e ↔ ¬test p σ e := by
  cases h : p e.fn <;> simp [neg, test, h]

/-- Definition 6.2 preserves the EBA intersection. -/
theorem meet_correct (p q : Strat W) (σ : W) (e : Event) :
    test (meet p q) σ e ↔ test p σ e ∧ test q σ e := by
  cases h : p e.fn <;> cases k : q e.fn <;> simp [meet, test, h, k]

/-- Definition 6.2 preserves the EBA union. -/
theorem join_correct (p q : Strat W) (σ : W) (e : Event) :
    test (join p q) σ e ↔ test p σ e ∨ test q σ e := by
  cases h : p e.fn <;> cases k : q e.fn <;> simp [join, test, h, k]

end Strat

/-- Stratification of qualifier syntax using Definition 6.2. -/
@[expose] def Qual.stratify (op : Ops) : Qual → Strat Env
  | .atom f a b φ => fun g =>
    if g = f then some fun ρ x y => φ.holds op ((ρ.bind a x).bind b y) else none
  | .neg p => Strat.neg (p.stratify op)
  | .meet p q => Strat.meet (p.stratify op) (q.stratify op)
  | .join p q => Strat.join (p.stratify op) (q.stratify op)

/-- Correctness of event stratification for arbitrary open qualifiers. -/
theorem Qual.stratify_correct (op : Ops) (p : Qual) (ρ : Env) (e : Event) :
    Strat.test (p.stratify op) ρ e ↔ p.test op ρ e := by
  induction p with
  | atom f a b φ =>
    by_cases h : e.fn = f <;> simp [stratify, Strat.test, test, h]
  | neg p ih => rw [stratify, Strat.neg_correct, ih, test]
  | meet p q ih ik => rw [stratify, Strat.meet_correct, ih, ik, test]
  | join p q ih ik => rw [stratify, Strat.join_correct, ih, ik, test]

/-- Constraint collection. Each event has its own pair of fresh argument and
return slots. The existential over function names is the disjunction over Δ. -/
@[expose] def constr : Path W Event → W → List (Const × Const) → Prop
  | [], _, xs => xs = []
  | _ :: _, _, [] => False
  | l :: p, σ, (a, b) :: xs => (∃ f, l σ ⟨f, a, b⟩) ∧ constr p σ xs

/-- Constraint collection is exact at each valuation of the old variables. -/
theorem constr_correct (p : Path W Event) (σ : W) :
    (∃ w, Accept p σ w) ↔ ∃ xs, constr p σ xs := by
  induction p with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => ⟨[], rfl⟩⟩
  | cons l p ih =>
    constructor
    · rintro ⟨_ | ⟨⟨f, a, b⟩, w⟩, h⟩
      · cases h
      · obtain ⟨xs, k⟩ := ih.mp ⟨w, h.2⟩
        exact ⟨(a, b) :: xs, ⟨f, h.1⟩, k⟩
    · rintro ⟨_ | ⟨⟨a, b⟩, xs⟩, h⟩
      · cases h
      · obtain ⟨⟨f, m⟩, k⟩ := h
        obtain ⟨w, j⟩ := ih.mpr ⟨xs, k⟩
        exact ⟨⟨f, a, b⟩ :: w, m, j⟩

/-- Corollary 6.1 with σ existentially bound, as required for satisfiability. -/
theorem reachable_iff (φ : W → Prop) (p : Path W Event) :
    Reachable φ p ↔ ∃ σ xs, φ σ ∧ constr p σ xs := by
  constructor
  · rintro ⟨σ, w, b, h⟩
    obtain ⟨xs, k⟩ := (constr_correct p σ).mp ⟨w, h⟩
    exact ⟨σ, xs, b, k⟩
  · rintro ⟨σ, xs, b, k⟩
    obtain ⟨w, h⟩ := (constr_correct p σ).mpr ⟨xs, k⟩
    exact ⟨σ, w, b, h⟩

end Papers.derivative_guided_symbolic_execution
