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

public import Papers.arxiv_2611_28916.EncodeExpr

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Primitive literals use native sorts. Lists of literals initially use Seq(Val). -/
@[expose] def native : V → Ty
  | .null => .null
  | .bool _ => .bool
  | .nat _ => .nat
  | .rat _ _ => .rat
  | .str _ => .str
  | .list _ => .list .dyn
  | .ctor d _ _ => .adt d

/-- When the source sort is absent the input is a MaybeVal. A sequence
coercion is defined recursively on its element sorts. -/
@[expose] def Fits : Option Ty → Ty → Prop
  | none, _ => True
  | some .dyn, _ => True
  | _, .dyn => True
  | some (.list s), .list t => Fits (some s) t
  | some s, t => s = t

/-- Same-sort equality bypasses toVal, except at MaybeVal. -/
@[expose] def comparison (a b : Option Ty) : Ty :=
  if a = b then a.getD .dyn else .dyn

/-- De Bruijn-free typing context of an individual match arm. -/
@[expose] def branchCtx (D : Decl) (T : Ctx) (d : String) (p : Pattern) : Ctx :=
  match p with
  | .var x => bindMany T [x] [.adt d]
  | .ctor c xs => bindMany T xs ((D.ctor c).map Prod.fst |>.getD [])

/-- Constructor patterns must supply the right number of binders. -/
@[expose] def Pattern.Valid (D : Decl) (d : String) : Pattern → Prop
  | .var _ => True
  | .ctor c xs => ∃ ts, D.ctor c = some (ts, d) ∧ xs.length = ts.length

/-- A term paired with its definedness conditions, represented by the joint
circuit for its two outputs. Casts, call ranks and the second match are explicit.
The outputs themselves are accessed by `body` and `guards`. -/
inductive Packet where
  | literal (v : V)
  | variableAt (x : String) (s : Option Ty)
  | cast (t : Ty) (p : Packet)
  | unary (op : Unary) (p : Packet)
  | binary (op : Binary) (p q : Packet)
  | member (p : Packet) (t : Ty)
  | tester (p : Packet) (c : String)
  | call (f : String) (t : Ty) (ps : List Packet)
  | build (c d : String) (ps : List Packet)
  | sequence (ps : List Packet)
  | casesOnVal (p : Packet) (bs : List (Pattern × Packet))

/-- Native result sort. Only a bare untyped variable has sort MaybeVal. -/
@[expose] def Packet.sort : Packet → Option Ty
  | .literal v => some (native v)
  | .variableAt _ s => s
  | .cast t _ | .call _ t _ => some t
  | .unary op _ => some op.output
  | .binary op _ _ => some op.output
  | .member _ _ | .tester _ _ => some .bool
  | .build _ d _ => some (.adt d)
  | .sequence _ => some (.list .dyn)
  | .casesOnVal _ _ => some .dyn

/-- Equality may keep the operand sort. Other operators have fixed ranks. -/
@[expose] def operands (op : Binary) (a b : Option Ty) : Ty × Ty :=
  if op = .eq then (comparison a b, comparison a b) else op.input

/-- No wrapper or tester is emitted for an identity coercion. -/
@[expose] def asTy (p : Packet) (t : Ty) : Packet :=
  if p.sort = some t then p else .cast t p

/-- Encoded arguments bundled with the source phrase and expected rank for
the pointwise premises in Figure 8. -/
abbrev Item := Expr × Ty × Packet

/-- Case branches carry source and target bodies under the same pattern. -/
abbrev Arm := Pattern × Expr × Packet

/-- The term supplied to a native argument position. -/
@[expose] def arg (a : Item) := asTy a.2.2 a.2.1

/-- Val-valued branch supplied to the two target matches. -/
@[expose] def arm (a : Arm) := (a.1, asTy a.2.2 .dyn)

/-- Appendix C.3. The syntax-directed encoding graph, prior to a final
expected-type coercion. Dynamic selectors are guarded by `asTy`. -/
inductive Emits (D : Decl) : Ctx → Expr → Packet → Prop where
  | lit {T v} : HasType D v .dyn → Emits D T (.lit v) (.literal v)
  | var {T x} : Emits D T (.var x) (.variableAt x (T x))
  | un {T e p op} : Emits D T e p → Fits p.sort op.input →
      Emits D T (.un op e) (.unary op (asTy p op.input))
  | bin {T e f p q op} : Emits D T e p → Emits D T f q →
      Fits p.sort (operands op p.sort q.sort).1 → Fits q.sort (operands op p.sort q.sort).2 →
      Emits D T (.bin op e f) (.binary op (asTy p (operands op p.sort q.sort).1)
        (asTy q (operands op p.sort q.sort).2))
  | test {T e t p} : Wf D t → Emits D T e p →
      Emits D T (.test e t) (.member (asTy p .dyn) t)
  | testBad {T e t} : ¬ Wf D t → Emits D T (.test e t) (.literal (.bool false))
  | tester {T e c ts d p} : D.ctor c = some (ts, d) → Emits D T e p →
      Emits D T (.isCtor e c) (.tester p c)
  | testerBad {T e c} : D.ctor c = none →
      Emits D T (.isCtor e c) (.literal (.bool false))
  | app {T f t} (xs : List Item) : D.func f = some (xs.map (·.2.1), t) →
      (∀ a ∈ xs, Emits D T a.1 a.2.2) → (∀ a ∈ xs, Fits a.2.2.sort a.2.1) →
      Emits D T (.app f (xs.map Prod.fst)) (.call f t (xs.map arg))
  | ctor {T c d} (xs : List Item) : D.ctor c = some (xs.map (·.2.1), d) →
      (∀ a ∈ xs, Emits D T a.1 a.2.2) → (∀ a ∈ xs, Fits a.2.2.sort a.2.1) →
      Emits D T (.ctor c (xs.map Prod.fst)) (.build c d (xs.map arg))
  | list {T} (xs : List (Expr × Packet)) : (∀ a ∈ xs, Emits D T a.1 a.2) →
      Emits D T (.list (xs.map Prod.fst)) (.sequence (xs.map fun a => asTy a.2 .dyn))
  | matchE {T e d p} (bs : List Arm) : D.declared d → Emits D T e p →
      Fits p.sort (.adt d) → bs ≠ [] → (∀ b ∈ bs, Pattern.Valid D d b.1) →
      (∀ b ∈ bs, Emits D (branchCtx D T d b.1) b.2.1 b.2.2) →
      Emits D T (.matchE e d (bs.map fun b => (b.1, b.2.1)))
        (.casesOnVal (asTy p (.adt d)) (bs.map arm))

/-- The encoder with a requested output type. -/
@[expose] def EmitsAs (D : Decl) (T : Ctx) (e : Expr) (t : Ty) (p : Packet) : Prop :=
  ∃ q, Emits D T e q ∧ Fits q.sort t ∧ p = asTy q t

/-- Use the graph as a partial function. The proofs work for every derivation. -/
@[expose] noncomputable def encodeAs (D : Decl) (T : Ctx) (e : Expr) (t : Ty) : Option Packet :=
  open Classical in if h : ∃ p, EmitsAs D T e t p then some h.choose else none

/-- A successful translation supplies an encoding derivation. -/
theorem of_encode {D : Decl} {T : Ctx} {e : Expr} {t : Ty} {p : Packet}
    (h : encodeAs D T e t = some p) : EmitsAs D T e t p := by
  unfold encodeAs at h
  split at h
  next hx => cases h; exact hx.choose_spec
  next => contradiction

end Papers.arxiv_2611_28916.Enc
