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

namespace Papers.symbolic_execution_formally_explained.Heap

/-- An object identity pairs its class with a number local to that class. -/
abbrev Obj := Nat × Nat

/-- Primitive data. The last two tags hide object identities from scalar operations. -/
inductive Scalar where
  | num (n : Int)
  | bool (b : Bool)
  | empty
  | present
  deriving DecidableEq

/-- The value nil is distinct from a failed evaluation (none). -/
inductive Value where
  | nil
  | ref (o : Obj)
  | data (d : Scalar)
  deriving DecidableEq

/-- A Boolean guard succeeds precisely on true. -/
@[expose] def Value.asBool : Value → Bool
  | .data (.bool b) => b
  | _ => false

/-- The information available to primitive operations. Equality can also compare identities. -/
@[expose] def Value.scalar : Value → Scalar
  | .nil => .empty
  | .ref _ => .present
  | .data d => d

/-- An interpreted scalar operator of arbitrary finite arity, including literals. -/
structure Primitive where
  /-- Number of arguments. -/
  arity : Nat
  /-- A total operation on data that cannot manufacture an object identity. -/
  run : (Fin arity → Scalar) → Scalar

/-- Strict application. -/
@[expose] def Primitive.apply (p : Primitive) (u : Fin p.arity → Option Value) : Option Value :=
  if h : ∀ i, (u i).isSome = true then
    some (.data (p.run fun i => ((u i).get (h i)).scalar))
  else none

/-- The concrete store and finite heap of p. 631. Only entries for live objects are used. -/
structure State where
  /-- Global variables, including the fresh names introduced by symbolic execution. -/
  vars : Nat → Value
  /-- Finite domain of the heap. -/
  live : List Obj
  /-- Field table indexed by receiver and field name. -/
  fields : Obj → Nat → Value

/-- Every reference denotes an existing object. -/
@[expose] def Valid (s : State) (v : Value) : Prop := ∀ o, v = .ref o → o ∈ s.live

/-- No dangling references in the variables or fields of existing objects. -/
@[expose] def Consistent (s : State) : Prop :=
  (∀ x, Valid s (s.vars x)) ∧ ∀ o, o ∈ s.live → ∀ f, Valid s (s.fields o f)

/-- Dereference a receiver. Ill-sorted receivers are rejected too. -/
@[expose] def State.read (s : State) (f : Nat) : Value → Option Value
  | .ref o => some (s.fields o f)
  | _ => none

/-- Variable update. -/
@[expose] def State.setVar (s : State) (x : Nat) (v : Value) : State :=
  { s with vars := fun y => if y = x then v else s.vars y }

/-- Update the unique selected cell, leaving all other cells unchanged. -/
@[expose] def State.setField (s : State) (o : Obj) (f : Nat) (v : Value) : State :=
  { s with fields := fun p g => if p = o ∧ g = f then v else s.fields p g }

/-- Section 4. Fields, equality and conditionals can observe object identities. -/
inductive Term where
  | nil
  | var (x : Nat)
  | read (base : Term) (field : Nat)
  | app (op : Primitive) (args : Fin op.arity → Term)
  | eq (a b : Term)
  | neg (b : Term)
  | conj (a b : Term)
  | ite (g a b : Term)
  | bool (b : Bool)

/-- Heap variables in the paper, i.e. assignable expressions. -/
inductive Location where
  | var (x : Nat)
  | field (base : Term) (field : Nat)

/-- Read a heap variable as an expression. -/
@[expose] def Location.term : Location → Term
  | .var x => .var x
  | .field a f => .read a f

/-- Atomic events of symbolic traces. -/
inductive Action where
  | assign (h : Location) (e : Term)
  | alloc (x c : Nat)
  | test (b : Term)

/-- Strict interpretation of the conditional, including both branch arguments. -/
@[expose] def select : Option Value → Option Value → Option Value → Option Value
  | some g, some a, some b => if g.asBool then some a else some b
  | _, _, _ => none

/-- Expression evaluation, using none for ⊥. All operations propagate errors. -/
@[expose] def Term.eval (t : Term) (s : State) : Option Value :=
  match t with
  | .nil => some .nil
  | .var x => some (s.vars x)
  | .read a f => (a.eval s).bind (s.read f)
  | .app op args => op.apply fun i => (args i).eval s
  | .eq a b => (a.eval s).bind fun v => (b.eval s).map fun w => .data (.bool (decide (v = w)))
  | .neg b => (b.eval s).map fun v => .data (.bool (!v.asBool))
  | .conj a b => (a.eval s).bind fun v =>
    (b.eval s).map fun w => .data (.bool (v.asBool && w.asBool))
  | .ite g a b => select (g.eval s) (a.eval s) (b.eval s)
  | .bool b => some (.data (.bool b))

/-- Concrete assignment on p. 631, evaluated entirely in the old state. -/
inductive Assign (s : State) : Location → Term → State → Prop where
  | var {x : Nat} {e : Term} {v : Value} (he : e.eval s = some v) :
    Assign s (.var x) e (s.setVar x v)
  | field {a : Term} {f : Nat} {e : Term} {o : Obj} {v : Value}
      (ha : a.eval s = some (.ref o)) (he : e.eval s = some v) :
    Assign s (.field a f) e (s.setField o f v)

private theorem select_cases {g a b : Option Value} {v : Value} (h : select g a b = some v) :
    a = some v ∨ b = some v := by
  cases g <;> cases a <;> cases b <;> simp only [select] at h <;> try contradiction
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Expressions cannot produce dangling references in a consistent configuration. -/
theorem eval_valid {s : State} (hs : Consistent s) (t : Term) {v : Value}
    (h : t.eval s = some v) : Valid s v := by
  induction t generalizing v with
  | var x =>
    cases Option.some.inj h
    exact hs.1 x
  | read a f ih =>
    rw [Term.eval] at h
    cases ha : a.eval s with
    | none => simp [ha] at h
    | some w =>
      cases w with
      | ref o =>
        rw [ha] at h
        cases Option.some.inj h
        exact hs.2 o (ih ha o rfl) f
      | _ => simp [ha, State.read] at h
  | ite g a b _ ia ib =>
    exact (select_cases h).elim (fun e => ia e) (fun e => ib e)
  | app op args _ =>
    intro o e
    subst v
    rw [Term.eval, Primitive.apply] at h
    split at h <;> cases h
  | _ =>
    intro o e
    subst v
    simp [Term.eval, Option.bind_eq_some_iff] at h

end Papers.symbolic_execution_formally_explained.Heap
