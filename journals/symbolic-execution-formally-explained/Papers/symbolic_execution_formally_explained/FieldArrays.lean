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

public import Papers.symbolic_execution_formally_explained.Allocation
public import Papers.symbolic_execution_formally_explained.Arrays
import Papers.symbolic_execution_formally_explained.Functionality

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- Section 4.1. A field denotes one array indexed by object identity. -/
@[expose] def State.arrayAt (s : State) (f : Nat) (o : Obj) : Value :=
  s.fields o f

/-- A(e.f) reads the array f at the object denoted by e. -/
theorem read_as_array (s : State) (e : Term) (f : Nat) (o : Obj)
    (h : e.eval s = some (.ref o)) :
    (Term.read e f).eval s = some (s.arrayAt f o) := by
  rw [Term.eval, h]
  rfl

/-- A heap write updates just the array of the assigned field.
The index and value here are the already evaluated operands of the assignment. -/
theorem field_write (s : State) (o : Obj) (f : Nat) (v : Value) (g : Nat) :
    let a : Arrays.ArrayExpr Nat Obj Value := .var g
    (s.setField o f v).arrayAt g =
      (if g = f then a.write o v else a).eval s.arrayAt id id := by
  intro a
  funext p
  by_cases hf : g = f <;>
    simp [hf, State.arrayAt, State.setField, Arrays.ArrayExpr.eval, a, eq_comm (a := p)]

/-- Initializing each field to nil amounts to one functional write per field array. -/
theorem field_initialize (s : State) (x : Nat) (o : Obj) (f : Nat) :
    (s.alloc x o).arrayAt f =
      ((Arrays.ArrayExpr.var f).write o Value.nil).eval s.arrayAt id id := by
  funext p
  simp [State.arrayAt, State.alloc, Arrays.ArrayExpr.eval, eq_comm (a := p)]

/-- At the fresh index every field reads nil. Old objects retain their entries. -/
theorem fresh_field (s : State) (x : Nat) (o : Obj) (ho : o ∉ s.live) (f : Nat) :
    (Term.read (.var x) f).eval (s.alloc x o) = some .nil ∧
      ∀ p ∈ s.live, (s.alloc x o).arrayAt f p = s.arrayAt f p := by
  constructor
  · simp [Term.eval, State.alloc, State.read]
  · intro p hp
    have h : p ≠ o := fun e => ho (e ▸ hp)
    simp [State.arrayAt, State.alloc, h]

/-- In the expansion on p. 634 every index is a variable. Stored expressions
are either a reference variable (some) or nil (none). -/
abbrev FieldExpr := Arrays.ArrayExpr Nat Nat (Option Nat)

/-- Interpret the two forms of stored expression under an object assignment. -/
@[expose] def fieldValue (env : Nat → Obj) : Option Nat → Value
  | none => .nil
  | some x => .ref (env x)

/-- Append x.f := nil to array g for each occurrence of f = g in program order. -/
@[expose] def initFields (x g : Nat) (fs : List Nat) (a : FieldExpr) : FieldExpr :=
  fs.foldl (fun acc f => if g = f then acc.write x none else acc) a

/-- This includes the fresh cell even if its old backing entry was non-nil. -/
theorem initFields_eval (s : State) (env : Nat → Obj) (x g : Nat) (fs : List Nat)
    (a : FieldExpr) (p : Obj) :
    (initFields x g fs a).eval s.arrayAt env (fieldValue env) p =
      if g ∈ fs ∧ env x = p then .nil else a.eval s.arrayAt env (fieldValue env) p := by
  induction fs generalizing a with
  | nil => simp [initFields]
  | cons f fs ih =>
    change (initFields x g fs (if g = f then a.write x none else a)).eval _ _ _ _ = _
    rw [ih]
    by_cases h : g = f <;> by_cases hp : env x = p <;>
      simp [h, hp, Arrays.ArrayExpr.eval, fieldValue]

/-- §4.1, y.f := new C. Build f[y] := x followed by all g[x] := nil
before choosing the receiver identity or allocating a particular object. -/
@[expose] def createField (y f x : Nat) (fs : List Nat) (g : Nat) : FieldExpr :=
  let a : FieldExpr := .var g
  initFields x g fs (if g = f then a.write y (some x) else a)

/-- The variable x disappears from a read of a declared fresh field.
The result is independent of the array environment and agrees with every
residual allowed by the corresponding heap substitution. -/
theorem fresh_read (s : State) (env : Nat → Obj) (y f x : Nat) (fs : List Nat)
    (g : Nat) (hg : g ∈ fs) (m : Policy) :
    let v := (createField y f x fs g).eval s.arrayAt env (fieldValue env) (env x)
    v = .nil ∧ NewSub m x (.read (.var x) g) .nil ∧
      ∀ r, NewSub m x (.read (.var x) g) r → r.eval s = some v := by
  intro v
  have hv : v = .nil := by
    unfold v createField
    rw [initFields_eval, ite_eq_left ⟨hg, rfl⟩]
  refine ⟨hv, .here _, fun r sub => ?_⟩
  rw [sub.functional (.here _), hv]
  rfl

/-- The forward array order agrees with allocate-then-copy on every old live
cell and every declared fresh cell. Only y and x are used as array indices. -/
theorem createField_correct (s : State) (hs : Consistent s) (y x : Nat) (hne : y ≠ x)
    (p o : Obj) (hy : s.vars y = .ref p) (freshObj : o ∉ s.live)
    (f : Nat) (fs : List Nat) :
    let result := (s.alloc x o).setField p f (.ref o)
    let env := fun z => if z = x then o else p
    Assign (s.alloc x o) (.field (.var y) f) (.var x) result ∧
    ∀ g q, q ∈ s.live ∨ (q = o ∧ g ∈ fs) →
      (createField y f x fs g).eval s.arrayAt env (fieldValue env) q = result.arrayAt g q := by
  intro result env
  have sep : o ≠ p := fun h => freshObj (h.symm ▸ hs.1 y p hy)
  refine ⟨.field ?_ ?_, ?_⟩
  · simp [Term.eval, State.alloc, hne, hy]
  · simp [Term.eval, State.alloc]
  · intro g q domain
    rcases domain with old | ⟨rfl, declared⟩
    · have ne : o ≠ q := fun h => freshObj (h.symm ▸ old)
      unfold createField
      rw [initFields_eval]
      by_cases same : g = f <;>
        simp [result, same, ne, ne.symm, State.arrayAt, State.setField, State.alloc,
          Arrays.ArrayExpr.eval, eq_comm (a := p), fieldValue, env, hne]
    · have h := (fresh_read s env y f x fs g declared .printed).1
      simpa [result, State.arrayAt, State.setField, State.alloc, sep, env] using h

/-- Read a field array symbolically. Matching names erase the previous array.
Other names may still alias, so keep the equality test. -/
@[expose] def selectField (j : Nat) : FieldExpr → Term
  | .var g => .read (.var j) g
  | .write old i v =>
    let value := match v with
      | none => Term.nil
      | some y => Term.var y
    if i = j then value else .ite (.eq (.var i) (.var j)) value (selectField j old)

/-- The generated strict conditional denotes the actual read in any object
environment. The indices need not denote distinct objects. -/
theorem selectField_eval (s : State) (env : Nat → Obj) (j : Nat) (a : FieldExpr) :
    (selectField j a).eval {s with vars := fun i => .ref (env i)} =
      some (a.eval s.arrayAt env (fieldValue env) (env j)) := by
  induction a with
  | var => rfl
  | write old i v ih =>
    by_cases e : i = j
    · subst i
      cases v <;> simp [selectField, Arrays.ArrayExpr.eval, Term.eval, fieldValue]
    · cases v <;> by_cases h : env i = env j <;>
        simp [selectField, e, Arrays.ArrayExpr.eval, Term.eval, ih, fieldValue, h,
          select, Value.asBool]

/-- Fresh-field initialization removes the name syntactically, independently
of the array that preceded the writes, including repeated field declarations. -/
theorem select_initialized (x g : Nat) (fs : List Nat) (hg : g ∈ fs) (a : FieldExpr) :
    selectField x (initFields x g fs a) = .nil := by
  suffices h : ∀ b, selectField x (initFields x g fs b) =
      if g ∈ fs then .nil else selectField x b by rw [h, ite_eq_left hg]
  clear hg
  induction fs with
  | nil => intro b; rfl
  | cons f fs ih =>
    intro b
    change selectField x (initFields x g fs (if g = f then b.write x none else b)) = _
    rw [ih]
    by_cases e : g = f <;> simp [e, selectField]

/-- The array expansion on p. 634 computes exactly the fresh-read residual
of the backward heap rule on p. 630, for either policy. -/
theorem select_created (x y f g : Nat) (fs : List Nat) (hg : g ∈ fs)
    (m : Policy) (r : Term) :
    selectField x (createField y f x fs g) = r ↔ NewSub m x (.read (.var x) g) r := by
  unfold createField
  rw [select_initialized x g fs hg]
  exact ⟨fun e => e ▸ NewSub.here g, fun d => (NewSub.here g).functional d⟩

end Papers.symbolic_execution_formally_explained.Heap
