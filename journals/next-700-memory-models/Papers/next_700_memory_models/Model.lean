module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/


public section

namespace Papers.next_700_memory_models

/-- Positive rationals in reduced numerator/denominator representation. -/
structure Fraction where
  /-- Positive numerator. -/
  num : Nat
  /-- Positive denominator. -/
  den : Nat
  positive : 0 < num
  properDen : 0 < den
  reduced : num.gcd den = 1

/-- §3. The demonstrator language distinguishes null from failure of evaluation. -/
inductive Val where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | rat (q : Fraction)
  | str (s : String)
  | vec (xs : List Val)

/-- Finite environments use the first binding of each name. -/
abbrev Store (α : Type) := List (String × α)

/-- Logical interpretation. Undefined variables give evaluation failure. -/
abbrev Env := String → Option Val

/-- The common expression grammar, with different variable namespaces before and after
symbolic evaluation. The operators are given by their partial evaluation functions. -/
inductive Expr where
  | lit (v : Val)
  | var (x : String)
  | fail
  | unary (op : Option Val → Option Val) (e : Expr)
  | binary (op : Option Val → Option Val → Option Val) (e f : Expr)

/-- Evaluation of a program or logical expression. -/
@[expose] def Expr.eval (θ : Env) : Expr → Option Val
  | .lit v => some v
  | .var x => θ x
  | .fail => none
  | .unary f e => f (e.eval θ)
  | .binary f e d => f (e.eval θ) (d.eval θ)

/-- Free variables of an expression. -/
@[expose] def Expr.vars : Expr → List String
  | .lit _ | .fail => []
  | .var x => [x]
  | .unary _ e => e.vars
  | .binary _ e f => e.vars ++ f.vars

/-- Simultaneous substitution, with failure for undefined store entries. -/
@[expose] def Expr.sub (s : Store Expr) : Expr → Expr
  | .lit v => .lit v
  | .var x => (s.lookup x).getD .fail
  | .fail => .fail
  | .unary op e => .unary op (e.sub s)
  | .binary op e f => .binary op (e.sub s) (f.sub s)

/-- A whole vector must evaluate. -/
@[expose] def vals (θ : Env) (es : List Expr) : Option (List Val) :=
  es.mapM (Expr.eval θ)

/-- Error payload built from an action's vector of returned expressions. -/
@[expose] def pack : List Expr → Expr
  | [] => .lit (.vec [])
  | e :: es => .binary (fun x xs => do
      let .vec vs ← xs | none
      return .vec ((← x) :: vs)) e (pack es)

/-- Truth condition on evaluated arguments. -/
@[expose] def GuardTest := List (Option Val) → Prop

/-- A condition on the values of finitely many expressions.
This also represents definedness tests, equality and conjunction. -/
structure Condition where
  /-- Expressions inspected by this test. -/
  args : List Expr
  /-- Allowed tuples of evaluation results. -/
  test : GuardTest

/-- Truth of a condition under an interpretation. -/
@[expose] def Condition.holds (p : Condition) (θ : Env) : Prop :=
  p.test (p.args.map (Expr.eval θ))

/-- Path condition as a conjunction. -/
abbrev Path := List Condition

/-- All conjuncts must hold. -/
@[expose] def SatPC (θ : Env) (π : Path) : Prop := ∀ q ∈ π, q.holds θ

/-- A conjunction of path conditions is modeled by list append. -/
theorem satPC_append {θ : Env} {p q : Path} :
    SatPC θ (p ++ q) ↔ SatPC θ p ∧ SatPC θ q := by
  simp [SatPC, or_imp, forall_and]

/-- Every member of the expression list denotes a value. -/
@[expose] def defined (es : List Expr) : Condition :=
  ⟨es, fun xs => ∃ vs, xs.mapM id = some vs⟩

/-- Definedness has the same success criterion as vector evaluation. -/
theorem defined_iff {θ : Env} {es : List Expr} :
    (defined es).holds θ ↔ ∃ vs, vals θ es = some vs := by
  have eq : (es.map (Expr.eval θ)).mapM id = vals θ es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [vals, List.mapM_cons] at ih ⊢
  exact Iff.intro (fun ⟨v, h⟩ => ⟨v, eq ▸ h⟩) (fun ⟨v, h⟩ => ⟨v, eq.symm ▸ h⟩)

/-- The concrete outcomes, extended by abort only on the symbolic side.
The concrete relation below explicitly excludes abort. -/
inductive Outcome where
  | ok | err | miss | abort
  deriving DecidableEq

/-- Analysis mode. -/
inductive Mode where
  | ox | ux | ex
  deriving DecidableEq

/-- An oracle is consulted for angelic choices. -/
abbrev Oracle := Nat → Nat

/-- The unused tail of an oracle. -/
@[expose] def shift (o : Oracle) : Oracle := fun n => o (n + 1)

/-- Graph of the partial memory composition operator. -/
@[expose] def Composition (M : Type) := M → M → M → Prop

/-- IDef. 1 and IProp. 1, using the well-formed subtype as allowed by §3, footnote 4.
The relation is the graph of partial composition. -/
structure PCM (M : Type) where
  /-- Identity memory. -/
  emp : M
  /-- Graph of the partial operation. -/
  join : Composition M
  unit : ∀ a, join emp a a
  unique : ∀ {a b c d}, join a b c → join a b d → c = d
  comm : ∀ {a b c}, join a b c → join b a c
  assoc : ∀ {a b c ab abc}, join a b ab → join ab c abc →
    ∃ bc, join b c bc ∧ join a bc abc

variable {M H : Type}

/-- Reassociate a resource with its frame in the reverse direction. -/
theorem PCM.unassoc (p : PCM M) {a b c bc abc : M}
    (h : p.join b c bc) (k : p.join a bc abc) :
    ∃ ab, p.join a b ab ∧ p.join ab c abc := by
  obtain ⟨ab, j, l⟩ := p.assoc (p.comm h) (p.comm k)
  exact ⟨ab, p.comm j, p.comm l⟩

/-- Move a freshly produced resource past a frame. -/
theorem PCM.swap (p : PCM M) {a b c bc abc : M}
    (h : p.join b c bc) (k : p.join a bc abc) :
    ∃ ac, p.join a c ac ∧ p.join b ac abc := by
  obtain ⟨ab, j, l⟩ := p.unassoc h k
  exact p.assoc (p.comm j) l

/-- IDef. 7. The two path components have distinct roles. -/
structure Read (H : Type) where
  /-- Unused oracle tail. -/
  next : Oracle
  /-- Symbolic out-parameters returned by the operation. -/
  out : List Expr
  /-- Residual symbolic memory. -/
  mem : H
  /-- Guard checked by implication before proceeding. -/
  required : Path
  /-- Path condition retained in the residual state. -/
  added : Path

/-- IDef. 2. Concrete memory-action semantics. -/
@[expose] def ActionSemantics (M : Type) := M → String → List Val → Outcome → M → List Val → Prop

/-- Interpretation of a resource or user-defined predicate assertion. -/
@[expose] def ChunkMeaning (M : Type) := String → List Val → List Val → M → Prop

/-- IDef. 5. Models of symbolic memory. -/
@[expose] def MemoryMeaning (M H : Type) := Env → M → H → Prop

/-- IDef. 6. Symbolic memory-action semantics. -/
@[expose] def SymbolicAction (H : Type) :=
  H → String → List Expr → Outcome → H → Path → List Expr → Prop

/-- IDef. 7. Signature of the resource consumer. -/
@[expose] def ResourceRead (H : Type) :=
  Mode → Oracle → String → List Expr → H → Bool → Read H → Prop

/-- IDef. 7. Signature of the resource producer. -/
@[expose] def ResourceWrite (H : Type) := String → List Expr → List Expr → H → H → Path → Prop

/-- IDefs. 1–7. Resource names and predicate names have independent interpretations.
All concrete memories in this record inhabit the well-formed subtype. -/
structure Model (M H : Type) extends PCM M where
  /-- Concrete memory-action relation. -/
  action : ActionSemantics M
  concrete : ∀ {a n i o b u}, action a n i o b u → o ≠ .abort
  /-- Meaning of a primitive resource. -/
  resource : ChunkMeaning M
  /-- Meaning of a user-defined predicate. -/
  pred : ChunkMeaning M
  /-- Empty symbolic memory. -/
  empty : H
  /-- Interpretation of symbolic memory in concrete memory. -/
  models : MemoryMeaning M H
  modelsEmpty : ∀ θ a, models θ a empty ↔ a = emp
  /-- Logical variables occurring in symbolic memory. -/
  lv : H → List String
  /-- Symbolic memory-action relation. -/
  symbolic : SymbolicAction H
  stable : ∀ {a n i o b p u}, symbolic a n i o b p u → o = .miss ∨ o = .abort → b = a
  /-- Resource consumption and its two guards. -/
  consumeRes : ResourceRead H
  /-- Resource production and its path constraint. -/
  produceRes : ResourceWrite H

/-- Resource or user-defined predicate applied to in- and out-parameters. -/
structure Atom where
  /-- Resource or predicate identifier. -/
  name : String
  /-- Expressions supplied by the caller. -/
  ins : List Expr
  /-- Expressions learned or checked during consumption. -/
  outs : List Expr

/-- Evaluate the actual parameters and interpret a single chunk. -/
@[expose] def Atom.sat (a : Atom) (R : String → List Val → List Val → M → Prop)
    (θ : Env) (μ : M) : Prop :=
  ∃ i u, vals θ a.ins = some i ∧ vals θ a.outs = some u ∧ R a.name i u μ

/-- Predicate multiset represented by any enumeration. -/
@[expose] def Bag (D : Model M H) (θ : Env) : List Atom → M → Prop
  | [], μ => μ = D.emp
  | a :: as, μ => ∃ b c, D.join b c μ ∧ a.sat D.pred θ b ∧ Bag D θ as c

/-- The order of enumeration of predicate chunks does not matter. -/
theorem bag_perm {D : Model M H} {θ : Env} {as bs : List Atom}
    (perm : as.Perm bs) {μ : M} (h : Bag D θ as μ) : Bag D θ bs μ := by
  induction perm generalizing μ with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨b, c, j, ha, hc⟩ := h
    exact ⟨b, c, j, ha, ih hc⟩
  | swap =>
    obtain ⟨a, bc, j, ha, b, c, k, hb, hc⟩ := h
    obtain ⟨ac, l, p⟩ := D.swap k j
    exact ⟨b, ac, p, hb, a, c, l, ha, hc⟩
  | trans _ _ i j => exact j (i h)

/-- §5.1. Symbolic state. -/
structure Sym (H : Type) where
  /-- Current symbolic bindings. -/
  store : Store Expr
  /-- Visible symbolic memory. -/
  mem : H
  /-- Folded predicates, enumerated with multiplicities. -/
  preds : List Atom
  /-- Conjunction of path constraints. -/
  pc : Path

/-- The concrete store realizes the symbolic bindings in its domain. -/
@[expose] def Realizes (θ : Env) (s : Store Val) (t : Store Expr) : Prop :=
  ∀ x e, t.lookup x = some e → ∃ v, e.eval θ = some v ∧ s.lookup x = some v

/-- §5.1. The heap splits into a memory part and a disjoint predicate part. -/
@[expose] def Models (D : Model M H) (θ : Env) (s : Store Val) (μ : M)
    (t : Sym H) : Prop :=
  Realizes θ s t.store ∧ SatPC θ t.pc ∧ ∃ a b, D.join a b μ ∧
    D.models θ a t.mem ∧ Bag D θ t.preds b

/-- Satisfiability of a symbolic state. -/
@[expose] def SAT (D : Model M H) (t : Sym H) : Prop := ∃ θ s μ, Models D θ s μ t

/-- Semantic entailment by the entire state, including its heap. -/
@[expose] def Implies (D : Model M H) (t : Sym H) (p : Path) : Prop :=
  ∀ θ s μ, Models D θ s μ t → SatPC θ p

/-- Agreement on a list of logical variables. -/
@[expose] def Agree (l : List String) (θ θ' : Env) : Prop :=
  ∀ x ∈ l, θ' x = θ x

/-- Full state support in Theorem 5.2. -/
@[expose] def support (D : Model M H) (t : Sym H) : List String :=
  D.lv t.mem ++ (t.store.flatMap fun b => b.2.vars) ++
    (t.preds.flatMap fun p => (p.ins ++ p.outs).flatMap Expr.vars) ++
    (t.pc.flatMap fun p => p.args.flatMap Expr.vars)

end Papers.next_700_memory_models
