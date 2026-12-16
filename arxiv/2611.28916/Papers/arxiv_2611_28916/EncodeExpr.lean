module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation formalizes the mathematical definitions and proofs.
Provided without warranties or author endorsement. See README.md for details.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeBase

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Unary operations of Appendix C.3. -/
inductive Unary where
  | neg | length
  deriving DecidableEq

/-- The arithmetic families, Boolean operations and list operations. -/
inductive Binary where
  | add | sub | div | mod | lt
  | radd | rsub | rmul | rdiv
  | and | or | eq | cons | mem
  deriving DecidableEq

/-- Pattern variables bind the whole object or its constructor arguments. -/
inductive Pattern where
  | var (x : String)
  | ctor (c : String) (xs : List String)

/-- §6.3 and Appendix C.3. Logical variables are the ones remaining after
substituting the symbolic store into a logical expression. -/
inductive Expr where
  | lit (v : V)
  | var (x : String)
  | un (op : Unary) (e : Expr)
  | bin (op : Binary) (e f : Expr)
  | test (e : Expr) (t : Ty)
  | isCtor (e : Expr) (c : String)
  | app (f : String) (es : List Expr)
  | ctor (c : String) (es : List Expr)
  | list (es : List Expr)
  | matchE (e : Expr) (d : String) (bs : List (Pattern × Expr))

/-- Native argument type of a unary operator. -/
@[expose] def Unary.input : Unary → Ty
  | .neg => .bool
  | .length => .list .dyn

/-- Native result type of a unary operator. -/
@[expose] def Unary.output : Unary → Ty
  | .neg => .bool
  | .length => .nat

/-- Native operand types. Equality has a separate same-sort fast path. -/
@[expose] def Binary.input : Binary → Ty × Ty
  | .and | .or => (.bool, .bool)
  | .cons | .mem => (.dyn, .list .dyn)
  | .eq => (.dyn, .dyn)
  | .radd | .rsub | .rmul | .rdiv => (.rat, .rat)
  | _ => (.nat, .nat)

/-- Native result type of a binary operator. -/
@[expose] def Binary.output : Binary → Ty
  | .and | .or | .eq | .mem | .lt => .bool
  | .cons => .list .dyn
  | .radd | .rsub | .rmul | .rdiv => .rat
  | _ => .nat

/-- Partial unary evaluation. -/
@[expose] def Unary.eval : Unary → V → Option V
  | .neg, .bool b => some (.bool (!b))
  | .length, .list vs => some (.nat vs.length)
  | _, _ => none

/-- Positive rationals form a proper subset of Real. -/
@[expose] def positive (q : Rat) : Option V :=
  if h : 0 < q then some (.rat q h) else none

/-- Strict binary evaluation. A source error is distinct from false and null. -/
@[expose] noncomputable def Binary.eval : Binary → V → V → Option V
  | .add, .nat n, .nat m => some (.nat (n + m))
  | .sub, .nat n, .nat m => some (.nat (n - m))
  | .div, .nat n, .nat m => if m = 0 then none else some (.nat (n / m))
  | .mod, .nat n, .nat m => if m = 0 then none else some (.nat (n % m))
  | .lt, .nat n, .nat m => some (.bool (decide (n < m)))
  | .radd, .rat p _, .rat q _ => positive (p + q)
  | .rsub, .rat p _, .rat q _ => positive (p - q)
  | .rmul, .rat p _, .rat q _ => positive (p * q)
  | .rdiv, .rat p _, .rat q _ => positive (p / q)
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .or, .bool a, .bool b => some (.bool (a || b))
  | .eq, v, w => open Classical in some (.bool (decide (v = w)))
  | .cons, v, .list vs => some (.list (v :: vs))
  | .mem, v, .list vs => open Classical in some (.bool (decide (v ∈ vs)))
  | _, _, _ => none

/-- Simultaneous extension of a partial environment. -/
@[expose] def bindMany {α : Type} (θ : String → Option α) :
    List String → List α → String → Option α
  | x :: xs, v :: vs => fun y => if y = x then some v else bindMany θ xs vs y
  | _, _ => θ

/-- Match the outer constructor, without inspecting the branch body. -/
@[expose] def Pattern.bind (p : Pattern) (θ : Env) (v : V) : Option Env :=
  match p, v with
  | .var x, _ => some (bindMany θ [x] [v])
  | .ctor c xs, .ctor _ k vs =>
    if c = k ∧ xs.length = vs.length then some (bindMany θ xs vs) else none
  | _, _ => none

/-- The first matching pattern wins, even if evaluation then fails. -/
@[expose] def select (θ : Env) (v : V) :
    List (Pattern × (Env → Option V)) → Option V
  | [] => none
  | (p, body) :: bs =>
    match p.bind θ v with
    | none => select θ v bs
    | some θ' => body θ'

/-- The partial Boolean type test folds failure to false. -/
@[expose] noncomputable def isType (D : Decl) (r : Option V) (t : Ty) : Bool :=
  open Classical in decide (∃ v, r = some v ∧ HasType D v t)

/-- Testing a constructor on an error also gives false. -/
@[expose] def hasCtor (r : Option V) (c : String) : Bool :=
  match r with
  | some (.ctor _ k _) => decide (k = c)
  | _ => false

/-- Partial expression evaluation. The constructor and logical function contexts
guard calls. Malformed raw literal values are outside the source value type. -/
@[expose] noncomputable def eval (D : Decl) (θ : Env) : Expr → Option V
  | .lit v => open Classical in if HasType D v .dyn then some v else none
  | .var x => θ x
  | .un op e => (eval D θ e).bind op.eval
  | .bin op e f => do op.eval (← eval D θ e) (← eval D θ f)
  | .test e t => some (.bool (isType D (eval D θ e) t))
  | .isCtor e c => some (.bool (hasCtor (eval D θ e) c))
  | .app f es => open Classical in do
    let (ts, _) ← D.func f
    let vs ← es.mapM (fun x => eval D θ x)
    if Args D vs ts then D.call f vs else none
  | .ctor c es => open Classical in do
    let (ts, d) ← D.ctor c
    let vs ← es.mapM (fun x => eval D θ x)
    if Args D vs ts then some (.ctor d c vs) else none
  | .list es => do return .list (← es.mapM (fun x => eval D θ x))
  | .matchE e d bs => open Classical in do
    let v ← eval D θ e
    if HasType D v (.adt d) then select θ v (bs.map fun b => (b.1, fun ρ => eval D ρ b.2))
    else none
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | skip
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    cases b
    simp at *
    omega

end Papers.arxiv_2611_28916.Enc
