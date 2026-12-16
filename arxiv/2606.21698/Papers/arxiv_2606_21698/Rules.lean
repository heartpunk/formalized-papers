module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic SOS
and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.MetaSubstitution

public section

namespace Papers.arxiv_2606_21698

/-- The Boolean connectives assumed in §3, together with any additional operators. -/
inductive Logical (K : Type) where
  | top
  | bot
  | neg
  | conj
  | disj
  | extra (k : K)

/-- Arity of a logical symbol. -/
@[expose] def Logical.arity {K : Type} (ar : K → Nat) : Logical K → Nat
  | .top | .bot => 0
  | .neg => 1
  | .conj | .disj => 2
  | .extra k => ar k

/-- A signature with the expression, predicate and truth-table interpretations of §3. -/
structure Language where
  /-- Program variables. -/
  X : Type
  /-- Values. -/
  V : Type
  /-- Expression operators. -/
  E : Type
  /-- Predicate operators. -/
  P : Type
  /-- Additional logical operators. -/
  K : Type
  /-- Program constructors, excluding the termination marker. -/
  F : Type
  /-- Expression arities. -/
  ar : E → Nat
  /-- Predicate arities. -/
  pa : P → Nat
  /-- Extra connective arities. -/
  la : K → Nat
  /-- Program arities. -/
  arity : F → Nat
  /-- Expression interpretation. -/
  alg : Algebra ar V
  /-- Predicate interpretation. -/
  pred : Predicates pa V
  /-- Truth tables for extra connectives. -/
  extra : Algebra la Bool

/-- Concrete stores assign a value to each program variable. -/
abbrev State (L : Language) := L.X → L.V

/-- Symbolic stores assign a term to each program variable. -/
abbrev Store (L : Language) := L.X → Expr L.ar L.X

/-- Boolean syntax shared by guards, triggers and path conditions. -/
abbrev Condition (L : Language) := Formula L.ar L.pa (Logical.arity L.la) L.X

/-- The usual Boolean truth tables, extended by the language's own connectives. -/
@[expose] def Language.logic (L : Language) : Algebra (Logical.arity L.la) Bool
  | .top, _ => true
  | .bot, _ => false
  | .neg, xs => !(xs (0 : Fin 1))
  | .conj, xs => xs (0 : Fin 2) && xs (1 : Fin 2)
  | .disj, xs => xs (0 : Fin 2) || xs (1 : Fin 2)
  | .extra k, xs => L.extra k xs

/-- Closed Σ-terms, including the termination symbol ✓ even under other constructors. -/
inductive Program (L : Language) where
  | stop
  | node (f : L.F) (args : Fin (L.arity f) → Program L)

/-- A premise is progressive if its result is not the termination symbol. -/
@[expose] def Program.progressive {L : Language} : Program L → Bool
  | .stop => false
  | .node _ _ => true

/-- A source can supply the full tuple of premises iff it contains no ✓, even nested.
This is a syntactic condition. It places no bound on the length of the execution. -/
@[expose] def Enabled {L : Language} : Program L → Prop
  | .stop => False
  | .node _ args => ∀ i, Enabled (args i)

/-- Leaves of a conclusion target in Definition 1. Besides ✓, any input program
and only the targets of progressive premises may occur. -/
inductive Ref {n : Nat} (w : Fin n → Bool) where
  | stop
  | inl (i : Fin n)
  | inr (i : {i // w i = true})

/-- Definition 1. Premise names are positional. The input is `none`, premise outputs `some i`. -/
structure Rule (L : Language) {n : Nat} (w : Fin n → Bool) where
  /-- An open program, or a terminating conclusion. -/
  target : Expr L.arity (Ref w)
  /-- The expression to write for each variable in the conclusion state. -/
  output : L.X → Expr L.ar (Option (Fin n) × L.X)

/-- Definition 2. The last index selects the guard rule (true) or its complement (false). -/
structure Specification (L : Language) where
  /-- The guard associated to each program operator. -/
  guard : L.F → Condition L
  /-- Exactly one conclusion per operator, progressive set and trigger polarity. -/
  rule : (f : L.F) → (w : Fin (L.arity f) → Bool) → Bool → Rule L w

variable {L : Language} {n : Nat}

/-- Instantiate program placeholders in a rule, preserving termination. -/
@[expose] def targetOf (src : Fin n → Program L) (dst : Fin n → Program L)
    (r : Rule L (fun i => (dst i).progressive)) : Program L :=
  r.target.eval Program.node fun
    | .stop => .stop
    | .inl i => src i
    | .inr j => dst j.val

/-- Meta-substitution on the common input and the n premise outputs. -/
@[expose] def inputs {A : Type} (s : A) (out : Fin n → A) : Option (Fin n) → A
  | none => s
  | some i => out i

/-- Interpret the Boolean syntax in a concrete state. -/
@[expose] def truth (v : State L) (b : Condition L) : Bool :=
  b.eval L.alg L.pred L.logic v

/-- The empty conjunction. -/
@[expose] def top (L : Language) : Condition L := .op .top Fin.elim0

/-- Conjunction in the signature, without any quotient on syntax trees. -/
@[expose] def conj (a b : Condition L) : Condition L :=
  .op .conj fun i : Fin 2 => if i.val = 0 then a else b

/-- A trigger and its complement. -/
@[expose] def polarity (b : Bool) (g : Condition L) : Condition L :=
  if b then g else .op .neg (fun _ => g)

/-- Conjunction of all premise path conditions in index order. -/
@[expose] def premises : {k : Nat} → (Fin k → Condition L) → Condition L
  | 0, _ => top L
  | _ + 1, f => conj (f 0) (premises fun i => f i.succ)

/-- Satisfaction of a finite conjunction, including the nullary case. -/
theorem truth_premises (v : State L) (f : Fin n → Condition L) :
    truth v (premises f) = true ↔ ∀ i, truth v (f i) = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    change (truth v (f 0) && truth v (premises (fun i : Fin n => f i.succ))) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

end Papers.arxiv_2606_21698
