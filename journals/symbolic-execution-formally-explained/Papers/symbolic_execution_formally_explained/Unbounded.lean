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
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Arrays
public import Papers.symbolic_execution_formally_explained.Basic

/-! # Section 2.1, p. 622. Unbounded arrays

Basic uses one value domain. Here scalar variables and each array's indices
and cells have individual types. As in Basic, a path condition is syntax.
As in Arrays, a symbolic array records a variable and the history of writes.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Unbounded

/-- Static sorts and decidable equality for names and array indices.
There is no enumeration or bound, and cells need no equality test. -/
structure Sorts where
  /-- Scalar names. -/
  X : Type
  /-- Array names. -/
  A : Type
  /-- Scalar value type. -/
  scalar : X → Type
  /-- Index type. -/
  index : A → Type
  /-- Element type. -/
  cell : A → Type
  /-- Decide which scalar was written. -/
  eqX : DecidableEq X
  /-- Decide which array was written. -/
  eqA : DecidableEq A
  /-- Compare subscripts in the functional update. -/
  eqI : (a : A) → DecidableEq (index a)

attribute [local instance] Sorts.eqX Sorts.eqA Sorts.eqI

/-- The concrete store consists of scalar values and total functions. -/
structure State (L : Sorts) where
  /-- Values of scalar variables. -/
  vars : (x : L.X) → L.scalar x
  /-- Contents indexed by array and subscript. -/
  data : (a : L.A) → L.index a → L.cell a

/-- Typed expressions, including the conditional used to expand reads
and the signed conjunction used to accumulate path conditions. -/
inductive Term (L : Sorts) : Type → Type 1 where
  | var (x : L.X) : Term L (L.scalar x)
  | lit {T : Type} (v : T) : Term L T
  | op {n : Nat} {ts : Fin n → Type} {T : Type}
      (f : ((i : Fin n) → ts i) → T) (args : (i : Fin n) → Term L (ts i)) : Term L T
  | read (a : L.A) (i : Term L (L.index a)) : Term L (L.cell a)
  | choose (a : L.A) (i j : Term L (L.index a)) (y n : Term L (L.cell a)) :
      Term L (L.cell a)
  | guard (old test : Term L Bool) (polarity : Bool) : Term L Bool

variable {L : Sorts} {T : Type}

/-- Expression evaluation in the current concrete store. -/
@[expose] def Term.eval (s : State L) : {T : Type} → Term L T → T
  | _, .var x => s.vars x
  | _, .lit v => v
  | _, .op f args => f fun i => (args i).eval s
  | _, .read a i => s.data a (i.eval s)
  | _, .choose _ i j y n => if i.eval s = j.eval s then y.eval s else n.eval s
  | _, .guard old b t => old.eval s && decide (b.eval s = t)

/-- The base of each array expression is fixed by the destination a.
Cell writes never rebind one array variable to another. -/
abbrev History (L : Sorts) (a : L.A) :=
  Arrays.ArrayExpr Unit (Term L (L.index a)) (Term L (L.cell a))

/-- Images of scalar and array names over the original input. -/
structure Subst (L : Sorts) where
  /-- Scalar expressions. -/
  vars : (x : L.X) → Term L (L.scalar x)
  /-- All prior writes, with the most recent on the outside. -/
  data : (a : L.A) → History L a

/-- Expand a read symbolically through the whole write history. -/
@[expose] def select (a : L.A) (j : Term L (L.index a)) : History L a → Term L (L.cell a)
  | .var _ => .read a j
  | .write old i e => .choose a i j e (select a j old)

/-- An expanded read implements the array expression of p. 622. -/
theorem eval_select (s : State L) (a : L.A) (j : Term L (L.index a)) (t : History L a) :
    (select a j t).eval s =
      t.eval (fun _ => s.data a) (Term.eval s) (Term.eval s) (j.eval s) := by
  induction t with
  | var => rfl
  | write old i e ih => simp only [select, Term.eval, Arrays.ArrayExpr.eval, ih]

/-- Simultaneous substitution, reading from the current symbolic array. -/
@[expose] def Term.subst (σ : Subst L) : {T : Type} → Term L T → Term L T
  | _, .var x => σ.vars x
  | _, .lit v => .lit v
  | _, .op f args => .op f fun i => (args i).subst σ
  | _, .read a i => select a (i.subst σ) (σ.data a)
  | _, .choose a i j y n => .choose a (i.subst σ) (j.subst σ) (y.subst σ) (n.subst σ)
  | _, .guard old b t => .guard (old.subst σ) (b.subst σ) t

/-- Interpret a substitution in the initial valuation. -/
@[expose] def after (v : State L) (σ : Subst L) : State L :=
  ⟨fun x => (σ.vars x).eval v,
    fun a => (σ.data a).eval (fun _ => v.data a) (Term.eval v) (Term.eval v)⟩

theorem eval_after (v : State L) (σ : Subst L) (e : Term L T) :
    e.eval (after v σ) = (e.subst σ).eval v := by
  induction e with
  | var | lit => rfl
  | op f args ih =>
    simp only [Term.eval, Term.subst]
    exact congrArg f (funext ih)
  | read a i ih =>
    simp only [Term.eval, Term.subst, eval_select, ih]
    rfl
  | choose a i j y n hi hj hy hn => simp only [Term.eval, Term.subst, hi, hj, hy, hn]
  | guard old b t ho hb => simp only [Term.eval, Term.subst, ho, hb]

/-- The dependent version of update for variables of different sorts. -/
@[expose] def put {X : Type} {Y : X → Type _} [DecidableEq X]
    (f : (x : X) → Y x) (x : X) (e : Y x) : (y : X) → Y y :=
  fun y => if h : x = y then h ▸ e else f y

/-- Concrete scalar assignment. -/
@[expose] def State.assign (v : State L) (x : L.X) (e : Term L (L.scalar x)) : State L :=
  { v with vars := put v.vars x (e.eval v) }

/-- Concrete array assignment evaluates the subscript and value before writing. -/
@[expose] def State.store (v : State L) (a : L.A) (i : Term L (L.index a))
    (e : Term L (L.cell a)) : State L :=
  { v with data := put v.data a (fun j => if i.eval v = j then e.eval v else v.data a j) }

/-- Symbolic scalar assignment. -/
@[expose] def Subst.assign (σ : Subst L) (x : L.X) (e : Term L (L.scalar x)) : Subst L :=
  { σ with vars := put σ.vars x (e.subst σ) }

/-- Symbolic assignment extends the current expression, retaining all earlier writes. -/
@[expose] def Subst.store (σ : Subst L) (a : L.A) (i : Term L (L.index a))
    (e : Term L (L.cell a)) : Subst L :=
  { σ with data := put σ.data a ((σ.data a).write (i.subst σ) (e.subst σ)) }

theorem assignment (v : State L) (σ : Subst L) (x : L.X) (e : Term L (L.scalar x)) :
    after v (σ.assign x e) = (after v σ).assign x e := by
  rw [State.assign, eval_after]
  unfold after Subst.assign
  congr 1
  funext y
  by_cases h : x = y
  · subst y; simp [put]
  · simp [put, h]

theorem store (v : State L) (σ : Subst L) (a : L.A) (i : Term L (L.index a))
    (e : Term L (L.cell a)) :
    after v (σ.store a i e) = (after v σ).store a i e := by
  rw [State.store, eval_after, eval_after]
  unfold after Subst.store
  congr 1
  funext b j
  by_cases h : a = b
  · subst b; simp [put, Arrays.ArrayExpr.eval]
  · simp [put, h]

/-- Basic heads extended with cell assignment. The subscripts and values
are constrained to the declared sorts of the written array. -/
inductive Head (L : Sorts) where
  | assign (x : L.X) (e : Term L (L.scalar x))
  | store (a : L.A) (i : Term L (L.index a)) (e : Term L (L.cell a))
  | choice (b : Term L Bool) (yes no : List (Head L))
  | loop (b : Term L Bool) (body : List (Head L))

/-- As in Basic, lists implement associative sequencing with an empty unit. -/
abbrev Program (L : Sorts) := List (Head L)

/-- Remaining code and its concrete store. -/
abbrev Concrete (L : Sorts) := Program L × State L

/-- Remaining code, the images of its variables and its path condition. -/
structure Symbolic (L : Sorts) where
  /-- Remaining program. -/
  code : Program L
  /-- Current substitution. -/
  subst : Subst L
  /-- Accumulated guard. -/
  pc : Term L Bool

/-- Each variable initially denotes itself. -/
abbrev initial (p : Program L) : Symbolic L :=
  ⟨p, ⟨.var, fun _ => .var ()⟩, .lit true⟩

/-- Interpret the symbolic configuration in a fixed input. -/
abbrev realize (v : State L) (s : Symbolic L) : Concrete L :=
  (s.code, after v s.subst)

/-- Concrete steps evaluate both operands in the old store and follow
the actual Boolean result on each control edge. -/
inductive CStep : Concrete L → Concrete L → Prop where
  | assign {x e p v} : CStep (.assign x e :: p, v) (p, v.assign x e)
  | store {a i e p v} : CStep (.store a i e :: p, v) (p, v.store a i e)
  | choice {b yes no p v t} (h : b.eval v = t) :
      CStep (.choice b yes no :: p, v) ((if t then yes else no) ++ p, v)
  | loop {b body p v t} (h : b.eval v = t) :
      CStep (.loop b body :: p, v) ((if t then body ++ .loop b body :: p else p), v)

/-- Symbolic steps extend the substitution or retain the selected guard. -/
inductive SStep : Symbolic L → Symbolic L → Prop where
  | assign {x e p σ φ} : SStep ⟨.assign x e :: p, σ, φ⟩ ⟨p, σ.assign x e, φ⟩
  | store {a i e p σ φ} : SStep ⟨.store a i e :: p, σ, φ⟩ ⟨p, σ.store a i e, φ⟩
  | choice {b yes no p σ φ} (t : Bool) :
      SStep ⟨.choice b yes no :: p, σ, φ⟩
        ⟨(if t then yes else no) ++ p, σ, .guard φ (b.subst σ) t⟩
  | loop {b body p σ φ} (t : Bool) :
      SStep ⟨.loop b body :: p, σ, φ⟩
        ⟨if t then body ++ .loop b body :: p else p, σ, .guard φ (b.subst σ) t⟩

variable {s t : Symbolic L} {v : State L} {c : Concrete L}

theorem step_correct (step : SStep s t) (h : t.pc.eval v = true) :
    s.pc.eval v = true ∧ CStep (realize v s) (realize v t) := by
  cases step with
  | assign =>
    simp only [realize, assignment]
    exact ⟨h, .assign⟩
  | store =>
    simp only [realize, store]
    exact ⟨h, .store⟩
  | choice =>
    simp only [Term.eval, Bool.and_eq_true, decide_eq_true_eq, ← eval_after] at h
    exact ⟨h.1, .choice h.2⟩
  | loop =>
    simp only [Term.eval, Bool.and_eq_true, decide_eq_true_eq, ← eval_after] at h
    exact ⟨h.1, .loop h.2⟩

theorem step_complete (step : CStep (realize v s) c) (h : s.pc.eval v = true) :
    ∃ t, SStep s t ∧ t.pc.eval v = true ∧ c = realize v t := by
  obtain ⟨p, σ, φ⟩ := s
  change CStep (p, after v σ) c at step
  change φ.eval v = true at h
  cases step with
  | assign => exact ⟨_, .assign, h, by simp only [realize, assignment]⟩
  | store => exact ⟨_, .store, h, by simp only [realize, store]⟩
  | choice hb =>
    exact ⟨_, .choice _, by simp [Term.eval, ← eval_after, hb, h], rfl⟩
  | loop hb =>
    exact ⟨_, .loop _, by simp [Term.eval, ← eval_after, hb, h], rfl⟩

/-- Page 622 extension of Theorem 2.3, including every intermediate array. -/
theorem correctness (p q : Program L) (input : State L) (σ : Subst L) (φ : Term L Bool)
    (run : Star SStep (initial p) ⟨q, σ, φ⟩) (h : φ.eval input = true) :
    Star CStep (p, input) (q, after input σ) := by
  have go {u : Symbolic L} (steps : Star SStep (initial p) u) (ok : u.pc.eval input = true) :
      Star CStep (p, input) (realize input u) := by
    induction steps with
    | refl => exact .refl _
    | tail _ step ih =>
      obtain ⟨valid, last⟩ := step_correct step ok
      exact .tail (ih valid) last
  exact go run h

/-- Page 622 extension of Theorem 2.4. The witness accounts for the entire
store, including every subscript of every array. -/
theorem completeness (p q : Program L) (input output : State L)
    (run : Star CStep (p, input) (q, output)) :
    ∃ σ φ, Star SStep (initial p) ⟨q, σ, φ⟩ ∧ φ.eval input = true ∧ output = after input σ := by
  have go {u : Concrete L} (steps : Star CStep (p, input) u) :
      ∃ t, Star SStep (initial p) t ∧ t.pc.eval input = true ∧ u = realize input t := by
    induction steps with
    | refl => exact ⟨initial p, .refl _, rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨t, path, valid, rfl⟩ := ih
      obtain ⟨u, last, final, eq⟩ := step_complete step valid
      exact ⟨u, .tail path last, final, eq⟩
  obtain ⟨⟨_, σ, φ⟩, path, valid, eq⟩ := go run
  cases eq
  exact ⟨σ, φ, path, valid, rfl⟩

end Papers.symbolic_execution_formally_explained.Unbounded
