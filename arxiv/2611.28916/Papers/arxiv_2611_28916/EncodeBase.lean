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


public section

namespace Papers.arxiv_2611_28916.Enc

/-- Source types. The target sort of each native type is given by Figure 8. -/
inductive Ty where
  | dyn | null | bool | nat | rat | str
  | list (elem : Ty)
  | adt (name : String)
  deriving DecidableEq

/-- Raw source values. Well-formed constructors are characterized by `HasType`. -/
inductive V where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | rat (q : Rat) (h : 0 < q)
  | str (s : String)
  | list (vs : List V)
  | ctor (d c : String) (vs : List V)

/-- Declared ADT names. -/
@[expose] def Names := String → Prop

/-- Sections 4.4 and 6.2. Logical functions are supplied with their terminating denotation. -/
structure Decl where
  /-- Constructor declarations with argument types and result datatype name. -/
  ctor : String → Option (List Ty × String)
  /-- Logical function declarations. -/
  func : String → Option (List Ty × Ty)
  /-- Failure on an inadmissible call is distinct from a source null value. -/
  call : String → List V → Option V
  /-- Type names admitted by the datatype context. -/
  declared : Names

/-- Logical environments are partial. -/
abbrev Env := String → Option V

/-- Only some variables have statically known types. -/
abbrev Ctx := String → Option Ty

/-- No undeclared datatype name occurs in a well-formed type. -/
@[expose] def Wf (D : Decl) : Ty → Prop
  | .adt d => D.declared d
  | .list t => Wf D t
  | _ => True

mutual
  /-- Value membership, including untyped and nested lists. -/
  inductive HasType (D : Decl) : V → Ty → Prop where
    | null : HasType D .null .null
    | bool {b} : HasType D (.bool b) .bool
    | nat {n} : HasType D (.nat n) .nat
    | rat {q h} : HasType D (.rat q h) .rat
    | str {s} : HasType D (.str s) .str
    | listArgs {vs t} : Wf D t → Args D vs (List.replicate vs.length t) →
        HasType D (.list vs) (.list t)
    | ctor {d c vs ts} : D.declared d → D.ctor c = some (ts, d) → Args D vs ts →
        HasType D (.ctor d c vs) (.adt d)
    | dyn {v t} : HasType D v t → HasType D v .dyn
  /-- Pointwise typing also checks the arity. -/
  inductive Args (D : Decl) : List V → List Ty → Prop where
    | nil : Args D [] []
    | cons {v t vs ts} : HasType D v t → Args D vs ts → Args D (v :: vs) (t :: ts)
end

/-- Repeating a sort once per element is equivalent to pointwise membership. -/
theorem Args.replicate {D : Decl} {vs : List V} {t : Ty} :
    Args D vs (List.replicate vs.length t) ↔ ∀ v ∈ vs, HasType D v t := by
  induction vs with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => .nil⟩
  | cons v vs ih =>
    rw [List.length_cons, List.replicate_succ, List.forall_mem_cons]
    constructor
    · intro h
      cases h with
      | cons head tail => exact ⟨head, ih.mp tail⟩
    · exact fun h => .cons h.1 (ih.mpr h.2)

/-- The pointwise rule for lists, including the formation check on empty lists. -/
theorem HasType.list {D : Decl} {vs : List V} {t : Ty} (wf : Wf D t)
    (all : ∀ v ∈ vs, HasType D v t) : HasType D (.list vs) (.list t) :=
  .listArgs wf (Args.replicate.mpr all)

/-- All types inhabited by source values are well formed. -/
theorem HasType.wf {D : Decl} {v : V} {t : Ty} (h : HasType D v t) : Wf D t := by
  cases h with
  | listArgs ht _ | ctor ht _ _ => exact ht
  | _ => trivial

/-- Validity assumptions needed from the front end. -/
structure Good (D : Decl) : Prop where
  ctor : ∀ c ts d, D.ctor c = some (ts, d) → D.declared d ∧ ∀ t ∈ ts, Wf D t
  func : ∀ f ts t, D.func f = some (ts, t) → Wf D t ∧ ∀ a ∈ ts, Wf D a
  call : ∀ f ts t vs v, D.func f = some (ts, t) → Args D vs ts →
    D.call f vs = some v → HasType D v t

/-- Encodings quantify over interpretations of genuine source values. -/
@[expose] def Legal (D : Decl) (θ : Env) : Prop :=
  ∀ x v, θ x = some v → HasType D v .dyn

/-- §6.1. Variables with type information must be defined at that type. -/
@[expose] def Models (D : Decl) (T : Ctx) (θ : Env) : Prop :=
  ∀ x t, T x = some t → ∃ v, θ x = some v ∧ HasType D v t

/-- Target values after decoding at the enclosing sort. The extra cases include
negative integers at Int and other values outside the image of source values. -/
inductive U where
  | rep (v : V)
  | absent
  | extra (n : Nat)

/-- A valuation is total, including at variables declared at MaybeVal. -/
abbrev Valuation := String → U

/-- Semantic encoding at the declared sort, after constructor normalization. -/
@[expose] def embed : Option V → U
  | some v => .rep v
  | none => .absent

/-- Appendix C.5, on normalized target values. -/
@[expose] def Equiv (r : Option V) (u : U) : Prop := u = embed r

/-- Interpretations relevant to expression evaluation. -/
structure Model where
  /-- Boolean interpretation of the precondition symbol. -/
  pre : String → List U → Bool
  /-- Total interpretation of each logical function symbol. -/
  apply : String → List U → U
  /-- Unconstrained branch in the defining equation. -/
  fallback : String → List U → U
  /-- Unspecified results of total target operations outside their source domains. -/
  arbitrary : Option Ty → U

/-- Consequences of the background equations on well-typed source inputs. -/
@[expose] def Satisfies (D : Decl) (A : Model) : Prop :=
  ∀ f ts t vs, D.func f = some (ts, t) → Args D vs ts →
    (A.pre f (vs.map U.rep) = true ↔ (D.call f vs).isSome) ∧
    ∀ v, D.call f vs = some v → A.apply f (vs.map U.rep) = U.rep v

end Papers.arxiv_2611_28916.Enc
