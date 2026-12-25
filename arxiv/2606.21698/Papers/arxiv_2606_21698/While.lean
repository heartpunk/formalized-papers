module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the While
signature and the symbolic SOS rules in Figure 1. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Rules

/-!
# While (Examples 2 and 3)

Program variables are numbered by natural numbers. As in §3, the logical signature
includes disjunction and falsity in addition to the connectives used in Example 1.
-/

public section

namespace Papers.arxiv_2606_21698.While

/-- Integer literals and the three arithmetic operators of While. -/
inductive Op where
  | lit (n : Int)
  | add
  | sub
  | mul

/-- Literals are constants and arithmetic operations have two arguments. -/
@[expose] def opArity : Op → Nat
  | .lit _ => 0
  | .add | .sub | .mul => 2

/-- The standard interpretation of integer arithmetic. -/
@[expose] def integers : Algebra opArity Int
  | .lit n, _ => n
  | .add, xs => xs (0 : Fin 2) + xs (1 : Fin 2)
  | .sub, xs => xs (0 : Fin 2) - xs (1 : Fin 2)
  | .mul, xs => xs (0 : Fin 2) * xs (1 : Fin 2)

/-- Binary predicates on integers. -/
inductive Pred where
  | lt
  | eq

/-- Arithmetic expressions with numbered program variables. -/
abbrev Term := Expr opArity Nat

/-- Boolean expressions over arithmetic comparisons. -/
abbrev Test := Formula opArity (fun _ : Pred => 2) (Logical.arity (K := Empty) Empty.elim) Nat

/-- Program operators carry their assignment or guard as part of the symbol. -/
inductive Cmd where
  | skip
  | assign (x : Nat) (e : Term)
  | seq
  | ite (b : Test)
  | loop (b : Test)

/-- Program arity counts only immediate subprograms. -/
@[expose] def arity : Cmd → Nat
  | .skip | .assign _ _ => 0
  | .seq | .ite _ => 2
  | .loop _ => 1

/-- Example 2. The While signature and interpretations over the integers. -/
abbrev lang : Language where
  X := Nat
  V := Int
  E := Op
  P := Pred
  K := Empty
  F := Cmd
  ar := opArity
  pa := fun _ => 2
  la := Empty.elim
  arity := arity
  alg := integers
  pred
    | .lt, xs => decide (xs 0 < xs 1)
    | .eq, xs => decide (xs 0 = xs 1)
  extra := fun k => nomatch k

/-- Closed While terms, including the termination marker of §4. -/
abbrev Stmt := Program lang

/-- Two ordered arguments of a binary symbol. -/
@[expose] def pair {A : Type} (x y : A) (i : Fin 2) : A :=
  if i.val = 0 then x else y

/-- An integer constant. -/
@[expose] def lit (n : Int) : Term := .app (.lit n) Fin.elim0

/-- Integer addition. -/
@[expose] def add (x y : Term) : Term := .app .add (pair x y)

/-- Integer subtraction. -/
@[expose] def sub (x y : Term) : Term := .app .sub (pair x y)

/-- Integer multiplication. -/
@[expose] def mul (x y : Term) : Term := .app .mul (pair x y)

/-- Strict comparison of two arithmetic expressions. -/
@[expose] def lt (x y : Term) : Test := .atom .lt (pair x y)

/-- Equality of two arithmetic expressions. -/
@[expose] def eq (x y : Term) : Test := .atom .eq (pair x y)

/-- Example 2. Write the positive comparison with the arguments of < reversed. -/
theorem signature_example (v : State lang) :
    let t := mul (lit 6) (lit 7)
    t.eval integers v = 42 ∧
      truth (L := lang) v (.op .disj (pair (lt (lit 0) t) (.op .bot Fin.elim0))) = true :=
  ⟨rfl, rfl⟩

/-- A statement that terminates without changing the state. -/
@[expose] def skip : Stmt := .node .skip Fin.elim0

/-- Assign the value of an expression to a program variable. -/
@[expose] def assign (x : Nat) (e : Term) : Stmt := .node (.assign x e) Fin.elim0

/-- Execute the first statement and then the second. -/
@[expose] def seq (p q : Stmt) : Stmt := .node .seq (pair p q)

/-- Branch on a Boolean expression. -/
@[expose] def ite (b : Test) (p q : Stmt) : Stmt := .node (.ite b) (pair p q)

/-- Repeat the body while the guard holds. -/
@[expose] def loop (b : Test) (p : Stmt) : Stmt := .node (.loop b) (fun _ => p)

/-- Example 2. Only conditionals and loops have a nontrivial guard. -/
@[expose] def guard : Cmd → Test
  | .skip | .assign _ _ | .seq => top lang
  | .ite b | .loop b => b

/-- Figure 1. The trigger polarity selects a branch or decides whether to unroll a loop.
For skip, assignment and sequencing we use the same conclusion for both polarities, since
the omitted trigger ¬⊤ is unsatisfiable. All premise patterns are admitted. Only sequencing
inspects the progress of a premise, and it reads just the first premise's output. -/
@[expose] def rule : (f : Cmd) → (w : Fin (arity f) → Bool) → Bool → Rule lang w
  | .skip, _, _ => ⟨.var .stop, fun y => .var (none, y)⟩
  | .assign x e, _, _ =>
    ⟨.var .stop, fun y => if y = x then e.subst (fun z => .var (none, z)) else .var (none, y)⟩
  | .seq, w, _ =>
    let rest : Expr arity (Ref w) := .var (.inl (1 : Fin 2))
    let target : Expr arity (Ref w) :=
      if h : w (0 : Fin 2) = true then
        .app .seq (pair (.var (.inr ⟨(0 : Fin 2), h⟩)) rest)
      else
        rest
    ⟨target, fun y => .var (some (0 : Fin 2), y)⟩
  | .ite _, _, b =>
    let branch : Fin 2 := if b then 0 else 1
    ⟨.var (.inl branch), fun y => .var (none, y)⟩
  | .loop g, w, b =>
    let body : Expr arity (Ref w) := .var (.inl (0 : Fin 1))
    let target : Expr arity (Ref w) :=
      if b then
        .app .seq (pair body (.app (.loop g) (fun _ => body)))
      else
        .var .stop
    ⟨target, fun y => .var (none, y)⟩

/-- Example 3. Figure 1 supplies one conclusion for every premise pattern and polarity. -/
abbrev spec : Specification lang := ⟨guard, rule⟩

end Papers.arxiv_2606_21698.While
