module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Base

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

/-- Keep Appendix A.2 and B.2–B.3 distinct from a consistent reading. -/
inductive Policy where
  | printed
  | repaired
  deriving DecidableEq

/-- Operators are pure and strict. The last clause leaves room for the paper's ellipses. -/
inductive Binary where
  | add
  | div
  | and
  | less
  | eq
  | other (name : String) (op : Val → Val → Option Val)

/-- Binary evaluation. The extended version gives addition and division explicitly. -/
@[expose] noncomputable def Binary.apply : Binary → Val → Val → Option Val
  | .add, .nat n, .nat m => some (.nat (n + m))
  | .div, .nat n, .nat m => if m = 0 then none else some (.nat (n / m))
  | .and, .bool p, .bool q => some (.bool (p && q))
  | .less, .nat n, .nat m => some (.bool (decide (n < m)))
  | .eq, v, w => open Classical in some (.bool (decide (v = w)))
  | .other _ op, v, w => op v w
  | _, _, _ => none

/-- Expressions in §3. Unary operations can ignore a dummy second argument. -/
inductive Expr where
  | lit (v : Val)
  | var (x : String)
  | binary (op : Binary) (a b : Expr)

/-- Expression evaluation fails on unbound variables and ill-defined operations. -/
@[expose] noncomputable def Expr.eval (s : Store) : Expr → Option Val
  | .lit v => some v
  | .var x => s x
  | .binary op a b => do op.apply (← a.eval s) (← b.eval s)

/-- Print literal values in diagnostic records. -/
@[expose] def literal : Val → String
  | .nat n => toString n
  | .bool b => toString b
  | .str s => reprStr s
  | .list xs => "[" ++ String.intercalate "," (xs.map literal) ++ "]"
  | .null => "null"

/-- A spelling for the unspecified str(E) in the error payload. -/
@[expose] def Expr.text : Expr → String
  | .lit v => literal v
  | .var x => x
  | .binary op a b =>
    let name := match op with
      | .add => "+"
      | .div => "/"
      | .and => "&&"
      | .less => "<"
      | .eq => "="
      | .other name _ => name
    "(" ++ a.text ++ name ++ b.text ++ ")"

/-- Atom-level commands, including the §8.1 extensions. §3's new is new(1). -/
inductive Atom where
  | skip
  | assign (x : String) (e : Expr)
  | nondet (x : String)
  | error (e : Expr)
  | lookup (x : String) (e : Expr)
  | mutate (e rhs : Expr)
  | new (x : String) (n : Nat)
  | free (e : Expr)
  | assumeE (e : Expr)
  | assertE (e : Expr)
  | sym (x : String)

/-- Control structure and first-order calls. -/
inductive Cmd where
  | atom (a : Atom)
  | seq (p q : Cmd)
  | branch (e : Expr) (p q : Cmd)
  | call (x f : String) (args : List Expr)

/-- A definition carries the computed list pv(C) minus its formal parameters in locals. -/
structure Impl where
  /-- Ordered formal parameters. -/
  params : List String
  /-- Locals initialized to null. -/
  locals : List String
  /-- Commands before return. -/
  body : Cmd
  /-- Final expression. -/
  result : Expr

/-- Implementation lookup, allowing recursive calls. -/
abbrev Context := String → Option Impl

/-- Write a program variable. -/
@[expose] def put (s : State) (x : String) (v : Val) : State :=
  { s with sto := fun y => if y = x then some v else s.sto y }

/-- Write a live or negative cell. -/
@[expose] def setCell (s : State) (n : Nat) (c : Cell) : State :=
  { s with heap := fun m => if m = n then some c else s.heap m }

/-- Expression-evaluation diagnostic. -/
@[expose] def evalError (e : Expr) : Val := .list [.str "ExprEval", .str e.text]

/-- Record the unexpected value as well as the expected type. -/
@[expose] def typeError (e : Expr) (v : Val) (ty : String) : Val :=
  .list [.str "Type", .str e.text, v, .str ty]

/-- Language error, storing the diagnostic in err. -/
@[expose] def fail (s : State) (v : Val) : Outcome × State := (.err, put s "err" v)

/-- Lookup, mutation and free share the address checks. -/
@[expose] noncomputable def access (s : State) (e : Expr) (tag : String)
    (next : Nat → Val → Outcome × State) : Outcome × State :=
  match e.eval s.sto with
  | none => fail s (evalError e)
  | some (.nat n) =>
    match s.heap n with
    | none => (.miss, put s "err" (.list [.str tag, .str e.text, .nat n]))
    | some .freed => fail s (.list [.str "UseAfterFree", .str e.text, .nat n])
    | some (.live v) => next n v
  | some v => fail s (typeError e v "Nat")

/-- Allocating n cells starting at k requires a disjoint interval, even for freed cells. -/
@[expose] def alloc (s : State) (k : Nat) : Nat → Option State
  | 0 => some s
  | n + 1 => do
    let t ← alloc s k n
    match t.heap (k + n) with
    | none => some (setCell t (k + n) (.live .null))
    | some _ => none

/-- Operational clauses for primitive actions, with choice value w for new, nondet and sym.
No branch is generated if the guard of assume fails or an allocation choice is unavailable.
The policy controls only the two symbolic diagnostic discrepancies in this table. -/
@[expose] noncomputable def Atom.step (p : Policy) (s : State) (w : Val) :
    Atom → Option (Outcome × State)
  | .skip => some (.ok, s)
  | .assign x e =>
    match e.eval s.sto with
    | none => some (fail s (evalError e))
    | some v => some (.ok, put s x v)
  | .nondet x =>
    match w with
    | .nat n => some (.ok, put s x (.nat n))
    | _ => none
  | .error e =>
    match e.eval s.sto with
    | none => some (fail s (evalError e))
    | some v => some (fail s (.list [.str "Error", v]))
  | .lookup x e => some (access s e "MissingCell" fun _ v => (.ok, put s x v))
  | .mutate e rhs =>
    some (access s e "MissingCell" fun n _ =>
      match rhs.eval s.sto with
      | none => fail s (evalError rhs)
      | some v => (.ok, setCell s n (.live v)))
  | .free e =>
    let tag := if p = .printed then "MissingNegCell" else "MissingCell"
    some (access s e tag fun n _ => (.ok, setCell s n .freed))
  | .new x n =>
    match w with
    | .nat k => (alloc s k n).map fun t => (.ok, put t x (.nat k))
    | _ => none
  | .assumeE e =>
    match e.eval s.sto with
    | none => some (fail s (evalError e))
    | some (.bool true) => some (.ok, s)
    | _ => none
  | .assertE e =>
    match e.eval s.sto with
    | none => some (fail s (evalError e))
    | some (.bool true) => some (.ok, s)
    | some (.bool false) =>
      let o := if p = .printed then Outcome.ok else Outcome.err
      some (o, put s "err" (.list [.str "Assert", .str e.text]))
    | _ => none
  | .sym x => some (.ok, put s x w)

/-- Evaluation of a test returns either the selected arm or its diagnostic. -/
@[expose] noncomputable def test (e : Expr) (s : State) : Except Val Bool :=
  match e.eval s.sto with
  | some (.bool b) => .ok b
  | none => .error (evalError e)
  | some v => .error (typeError e v "Bool")

/-- The argument list is evaluated from the left. -/
@[expose] noncomputable def arguments (s : Store) : List Expr → Except Val (List Val)
  | [] => .ok []
  | e :: es =>
    match e.eval s with
    | none => .error (evalError e)
    | some v => (arguments s es).map (v :: ·)

/-- Call setup in Appendix A.2 including the undefined function and arity cases. -/
@[expose] noncomputable def enter (γ : Context) (f : String) (args : List Expr)
    (s : State) : Except Val (Impl × State) :=
  match γ f with
  | none => .error (.list [.str "NoFunc", .str f])
  | some d =>
    if d.params.length = args.length then
      (arguments s.sto args).map fun vs =>
        let bindings := d.params.zip vs ++ d.locals.map fun x => (x, Val.null)
        (d, ⟨fun x => bindings.lookup x, s.heap⟩)
    else .error (.list [.str "ParamCount", .str f])

/-- On body failure Appendix A.2 uses h, while B.3 uses h′. The printed policy here
denotes the former, the repaired policy the version retaining the body's heap. -/
@[expose] noncomputable def leave (p : Policy) (x : String) (d : Impl) (s : State)
    (o : Outcome) (t : State) : Outcome × State :=
  match o with
  | .ok =>
    let caller := { s with heap := t.heap }
    match d.result.eval t.sto with
    | some v => (.ok, put caller x v)
    | none => fail caller (evalError d.result)
  | _ =>
    let h := if p = .printed then s.heap else t.heap
    (o, ⟨fun y => if y = "err" then t.sto y else s.sto y, h⟩)

/-- Concrete big-step semantics of §3. The primitive table uses the A.2 and A.4
diagnostics, so the policy here affects only propagation of a failed call. -/
inductive Run (p : Policy) (γ : Context) : Cmd → State → Outcome → State → Prop where
  | atom {a : Atom} {s t : State} {w : Val} {o : Outcome}
      (h : a.step .repaired s w = some (o, t)) : Run p γ (.atom a) s o t
  | next {a b : Cmd} {s t u : State} {o : Outcome}
      (h : Run p γ a s .ok t) (k : Run p γ b t o u) : Run p γ (.seq a b) s o u
  | stop {a b : Cmd} {s t : State} {o : Outcome} (hne : o ≠ .ok)
      (h : Run p γ a s o t) : Run p γ (.seq a b) s o t
  | branch {a b : Cmd} {e : Expr} {s t : State} {o : Outcome} {v : Bool}
      (ht : test e s = .ok v) (h : Run p γ (if v then a else b) s o t) :
      Run p γ (.branch e a b) s o t
  | badTest {a b : Cmd} {e : Expr} {s : State} {v : Val} (h : test e s = .error v) :
      Run p γ (.branch e a b) s .err (put s "err" v)
  | badCall {x f : String} {args : List Expr} {s : State} {v : Val}
      (h : enter γ f args s = .error v) :
      Run p γ (.call x f args) s .err (put s "err" v)
  | call {x f : String} {args : List Expr} {s t u z : State} {o r : Outcome} {d : Impl}
      (he : enter γ f args s = .ok (d, t)) (hb : Run p γ d.body t o u)
      (hl : leave p x d s o u = (r, z)) : Run p γ (.call x f args) s r z

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
