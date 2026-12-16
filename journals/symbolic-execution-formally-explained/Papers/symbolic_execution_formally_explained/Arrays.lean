module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Arrays

/-! Section 2.1. Arrays as functions and the illustrated bounded-array rules. -/

universe u w

/-- A symbolic array is a variable followed by finitely many functional updates.
The index and element expressions may have different types. -/
inductive ArrayExpr (A : Type) (I : Type u) (E : Type w) where
  | var (a : A)
  | write (old : ArrayExpr A I E) (index : I) (value : E)

variable {X A V U : Type} {I : Type u} {E : Type w}

/-- An array expression denotes a function on the whole index domain. -/
@[expose] def ArrayExpr.eval [DecidableEq U] (arrays : A → U → V) (idx : I → U)
    (val : E → V) : ArrayExpr A I E → U → V
  | .var a => arrays a
  | .write old i e => fun j => if idx i = j then val e else old.eval arrays idx val j

/-- The functional update equation on p. 622. -/
theorem read_write [DecidableEq U] (arrays : A → U → V) (idx : I → U) (val : E → V)
    (old : ArrayExpr A I E) (i j : I) (e : E) :
    (old.write i e).eval arrays idx val (idx j) =
      if idx i = idx j then val e else old.eval arrays idx val (idx j) := rfl

/-- A family of bounded arrays of type ℕ → V, with scalar variables of type V. -/
structure State (X A V : Type) where
  /-- Ordinary variables. -/
  scalar : X → V
  /-- Arrays have total mathematical interpretations. -/
  data : A → Nat → V
  /-- The upper bound |a|, fixed throughout execution. -/
  bound : A → Nat

/-- Terms include typed n-ary operations and the conditional used to expand a read
of a functional update. The result type distinguishes Boolean, index and value terms. -/
inductive Term (X A V : Type) : Type → Type 1 where
  | var (x : X) : Term X A V V
  | lit {T : Type} (v : T) : Term X A V T
  | bound (a : A) : Term X A V Nat
  | read (a : A) (i : Term X A V Nat) : Term X A V V
  | choose (i j : Term X A V Nat) (yes no : Term X A V V) : Term X A V V
  | op {n : Nat} {ts : Fin n → Type} {T : Type}
      (f : ((i : Fin n) → ts i) → T) (args : (i : Fin n) → Term X A V (ts i)) : Term X A V T

/-- A substitution maps ordinary and array variables to the respective expressions. -/
structure Subst (X A V : Type) where
  /-- Scalar symbolic values. -/
  scalar : X → Term X A V V
  /-- An array expression can remember any number of previous updates. -/
  data : A → ArrayExpr A (Term X A V Nat) (Term X A V V)

/-- Interpret each term by its total value. The separate δ predicate checks bounds. -/
@[expose] def Term.eval (v : State X A V) : {T : Type} → Term X A V T → T
  | _, .var x => v.scalar x
  | _, .lit c => c
  | _, .bound a => v.bound a
  | _, .read a i => v.data a (i.eval v)
  | _, .choose i j yes no => if i.eval v = j.eval v then yes.eval v else no.eval v
  | _, .op f args => f fun k => (args k).eval v

/-- Expand a read into the conditional of p. 622, most recent write first. -/
@[expose] def ArrayExpr.select (j : Term X A V Nat) :
    ArrayExpr A (Term X A V Nat) (Term X A V V) → Term X A V V
  | .var a => .read a j
  | .write old i e => .choose i j e (old.select j)

/-- Expansion agrees with functional interpretation at the computed index. -/
theorem eval_select (v : State X A V) (j : Term X A V Nat)
    (t : ArrayExpr A (Term X A V Nat) (Term X A V V)) :
    (t.select j).eval v = t.eval v.data (Term.eval v) (Term.eval v) (j.eval v) := by
  induction t with
  | var => rfl
  | write old i e ih => simp only [ArrayExpr.select, Term.eval, ArrayExpr.eval, ih]

/-- Substitution into a read expands the current array expression.
Its bound is unchanged by every write. -/
@[expose] def Term.subst (σ : Subst X A V) : {T : Type} → Term X A V T → Term X A V T
  | _, .var x => σ.scalar x
  | _, .lit c => .lit c
  | _, .bound a => .bound a
  | _, .read a i => (σ.data a).select (i.subst σ)
  | _, .choose i j yes no => .choose (i.subst σ) (j.subst σ) (yes.subst σ) (no.subst σ)
  | _, .op f args => .op f fun k => (args k).subst σ

/-- Compose the original valuation with the symbolic store. -/
@[expose] def after (v : State X A V) (σ : Subst X A V) : State X A V :=
  ⟨fun x => (σ.scalar x).eval v, fun a => (σ.data a).eval v.data (Term.eval v) (Term.eval v),
    v.bound⟩

/-- Substitution commutes with evaluation for array reads and length expressions too. -/
theorem eval_after (v : State X A V) (σ : Subst X A V) (e : Term X A V U) :
    e.eval (after v σ) = (e.subst σ).eval v := by
  induction e with
  | var | lit | bound => rfl
  | read a i ih =>
    simp only [Term.eval, Term.subst, eval_select, ih]
    rfl
  | choose i j y n hi hj hy hn => simp only [Term.eval, Term.subst, hi, hj, hy, hn]
  | op f args ih =>
    simp only [Term.eval, Term.subst]
    exact congrArg f (funext ih)

/-- Denotation of δ on p. 622. The upper endpoint is included, exactly as printed.
A primitive operation requires every argument to be safe. -/
@[expose] def Term.safe (v : State X A V) : {T : Type} → Term X A V T → Bool
  | _, .var _ | _, .lit _ | _, .bound _ => true
  | _, .read a i => decide (0 ≤ i.eval v ∧ i.eval v ≤ v.bound a) && i.safe v
  | _, .choose i j yes no => i.safe v && j.safe v && yes.safe v && no.safe v
  | _, .op _ args => (List.ofFn fun k => (args k).safe v).all id

/-- In this convention a literal subscript equal to the recorded bound passes δ. -/
theorem endpoint (v : State X A V) (a : A) :
    (Term.read a (.lit (v.bound a))).safe v := by
  simp [Term.safe, Term.eval]

/-- Two readings of the base in the displayed assignment on p. 623.
The literal variable denotes the original array. The current expression denotes σ(a). -/
inductive Base where
  | literal
  | current

/-- Replace an ordinary variable by the substituted right-hand side. -/
@[expose] def Subst.assign [DecidableEq X] (σ : Subst X A V) (x : X)
    (e : Term X A V V) : Subst X A V :=
  { σ with scalar := fun y => if y = x then e.subst σ else σ.scalar y }

/-- Array assignment under either reading, using the old store on both operands. -/
@[expose] def Subst.store [DecidableEq A] (σ : Subst X A V) (r : Base) (a : A) (i : Term X A V Nat)
    (e : Term X A V V) : Subst X A V :=
  let old := match r with
    | .literal => ArrayExpr.var a
    | .current => σ.data a
  { σ with data := fun b => if b = a then old.write (i.subst σ) (e.subst σ) else σ.data b }

/-- Updating the current expression implements assignment to one cell, preserving
every other cell of the current array. -/
theorem current_write [DecidableEq A] (v : State X A V) (σ : Subst X A V) (a : A)
    (i : Term X A V Nat) (e : Term X A V V) (j : Nat) :
    (after v (σ.store .current a i e)).data a j =
      if i.eval (after v σ) = j then e.eval (after v σ) else (after v σ).data a j := by
  rw [eval_after, eval_after]
  simp only [after, Subst.store, ↓reduceIte, ArrayExpr.eval]

/-- Updating the literal variable reads every other cell from the original valuation. -/
theorem literal_write [DecidableEq A] (v : State X A V) (σ : Subst X A V) (a : A)
    (i : Term X A V Nat) (e : Term X A V V) (j : Nat) :
    (after v (σ.store .literal a i e)).data a j =
      if i.eval (after v σ) = j then e.eval (after v σ) else v.data a j := by
  rw [eval_after, eval_after]
  simp only [after, Subst.store, ↓reduceIte, ArrayExpr.eval]

/-- The two readings agree precisely when the current array agrees with the initial
one away from the updated cell. -/
theorem bases_agree [DecidableEq A] (v : State X A V) (σ : Subst X A V) (a : A)
    (i : Term X A V Nat) (e : Term X A V V) :
    (after v (σ.store .literal a i e)).data a = (after v (σ.store .current a i e)).data a ↔
      ∀ j, i.eval (after v σ) ≠ j → v.data a j = (after v σ).data a j := by
  constructor
  · intro h j hij
    have eq := congrFun h j
    rw [literal_write, current_write, ite_eq_right hij, ite_eq_right hij] at eq
    exact eq
  · intro h
    funext j
    rw [literal_write, current_write]
    by_cases hij : i.eval (after v σ) = j
    · rw [ite_eq_left hij, ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_right hij]
      exact h j hij

/-- A successful rule gives a continuation. Failure emits array-out-of-bound.
The type S stands for the residual statement, including any subsequent sequencing. -/
inductive Target (S : Type) where
  | next (rest : S)
  | error

/-- The commands illustrated on pp. 622–623, with continuations attached. -/
inductive Command (X A V S : Type) where
  | bound (a : A) (e : Term X A V Nat) (rest : S)
  | assign (x : X) (e : Term X A V V) (rest : S)
  | choice (b : Term X A V Bool) (yes no : S)
  | store (a : A) (i : Term X A V Nat) (e : Term X A V V) (rest : S)

variable {S : Type} [DecidableEq X] [DecidableEq A]

/-- The bounded-array symbolic rules. A path condition is represented by its truth
predicate on initial states. Choice branches share the same failure transition. -/
inductive Step (r : Base) (σ : Subst X A V) (φ : State X A V → Prop) :
    Command X A V S → Target S → Subst X A V → (State X A V → Prop) → Prop where
  | bound (a e k) :
      Step r σ φ (.bound a e k) (.next k) σ (fun v => φ v ∧ v.bound a = (e.subst σ).eval v)
  | assign (x e k) :
      Step r σ φ (.assign x e k) (.next k) (σ.assign x e) (fun v => φ v ∧ (e.subst σ).safe v)
  | assignError (x e k) :
      Step r σ φ (.assign x e k) .error σ (fun v => φ v ∧ ¬(e.subst σ).safe v)
  | choice (b yes no) (p : Bool) :
      Step r σ φ (.choice b yes no) (.next (if p then yes else no)) σ
        (fun v => φ v ∧ (b.subst σ).safe v ∧ (b.subst σ).eval v = p)
  | choiceError (b yes no) :
      Step r σ φ (.choice b yes no) .error σ (fun v => φ v ∧ ¬(b.subst σ).safe v)
  | store (a i e k) :
      Step r σ φ (.store a i e k) (.next k) (σ.store r a i e)
        (fun v => φ v ∧ (Term.read a (i.subst σ)).safe v ∧ (e.subst σ).safe v)
  | storeError (a i e k) :
      Step r σ φ (.store a i e k) .error σ
        (fun v => φ v ∧ ¬((Term.read a (i.subst σ)).safe v ∧ (e.subst σ).safe v))

/-- The good and error transitions exhaust the input condition and are disjoint.
This statement concerns the guards, so it applies under either reading of the write. -/
theorem store_cases (r : Base) (σ : Subst X A V) (φ : State X A V → Prop) (a : A)
    (i : Term X A V Nat) (e : Term X A V V) (k : S) :
    ∃ good bad, Step r σ φ (.store a i e k) (.next k) (σ.store r a i e) good ∧
      Step r σ φ (.store a i e k) .error σ bad ∧
      (∀ v, (good v ∨ bad v) ↔ φ v) ∧ (∀ v, ¬(good v ∧ bad v)) := by
  refine ⟨_, _, .store a i e k, .storeError a i e k, ?_, ?_⟩
  · intro v
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      by_cases safe : (Term.read a (i.subst σ)).safe v ∧ (e.subst σ).safe v
      · exact .inl ⟨h, safe⟩
      · exact .inr ⟨h, safe⟩
  · exact fun _ h => h.2.2 h.1.2

/-- A two-write run from the identity substitution on a zero-filled array.
Both path conditions hold. Only the current-base reading retains the first write. -/
theorem two_writes :
    let v : State Unit Unit Nat := ⟨fun _ => 0, fun _ _ => 0, fun _ => 2⟩
    let σ : Subst Unit Unit Nat := ⟨.var, .var⟩
    let c₁ : Command Unit Unit Nat Unit := .store () (.lit 0) (.lit 7) ()
    let c₂ : Command Unit Unit Nat Unit := .store () (.lit 1) (.lit 8) ()
    ∀ r, ∃ τ υ φ ψ, Step r σ (fun _ => True) c₁ (.next ()) τ φ ∧
      Step r τ φ c₂ (.next ()) υ ψ ∧ φ v ∧ ψ v ∧
      (after v υ).data () 1 = 8 ∧
      (after v υ).data () 0 = match r with | .literal => 0 | .current => 7 := by
  intro v σ c₁ c₂ r
  refine ⟨_, _, _, _, .store _ _ _ _, .store _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨⟨trivial, rfl, rfl⟩, rfl, rfl⟩
  · cases r <;> rfl
  · cases r <;> rfl

end Papers.symbolic_execution_formally_explained.Arrays
