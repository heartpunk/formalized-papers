module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”,
arXiv:2611.28916v1 (21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the SMT
semantics and encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/


public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## SMT-LIB terms and structures (§5, Figure 7)

This is a presentation of the mathematical layer. Ranks are resolved in
the syntax, formulas share the term grammar, and simultaneous bindings
use one de Bruijn frame. A match compiles to a sequence of constructor
arms with a final default. No parsing or solver is needed to evaluate a
well-sorted term in a structure.
-/

/-- Sorts, including parameterized sorts and maps. -/
inductive Srt where
  | bool
  | arrow (src dst : Srt)
  | named (sym : String) (params : List Srt)

/-- Acceptance of a rank in a possibly overloaded vocabulary. -/
@[expose] def Ranks := String → List Srt → Srt → Prop

/-- The vocabulary of a theory. Bool and arrow are always present. -/
structure Signature where
  /-- Arity of each declared sort symbol. -/
  arity : String → Option Nat
  /-- Available function symbols and their ranks. -/
  rank : Ranks
  /-- Partial sorting of the free variables. -/
  sorting : String → Option Srt

/-- Sort formation consults arities recursively. -/
inductive Sorted (sig : Signature) : Srt → Prop where
  | bool : Sorted sig .bool
  | arrow {a b} : Sorted sig a → Sorted sig b → Sorted sig (.arrow a b)
  | named {n ps} : sig.arity n = some (List.length ps) →
      (∀ p ∈ ps, Sorted sig p) → Sorted sig (.named n ps)

/-- A legal signature only declares ranks and variables at well-formed sorts. -/
@[expose] def Signature.Valid (sig : Signature) : Prop :=
  (∀ f ss s, sig.rank f ss s → Sorted sig s ∧ ∀ t ∈ ss, Sorted sig t) ∧
  (∀ x s, sig.sorting x = some s → Sorted sig s)

/-- The carriers of the non-built-in sorts are parameters to the semantics. -/
abbrev Carriers := String → List Srt → Type

/-- Tarski-style decoding fixes Bool and all total maps by definition. -/
@[expose] def domain (B : Carriers) : Srt → Type
  | .bool => Bool
  | .arrow a b => domain B a → domain B b
  | .named n ps => B n ps

/-- A rank denotes a curried function. A nullary symbol denotes its result. -/
@[expose] def interpretation (B : Carriers) : List Srt → Srt → Type
  | [], t => domain B t
  | a :: ss, t => domain B a → interpretation B ss t

/-- §5.2. All available ranks have a total interpretation. -/
structure Structure (sig : Signature) where
  /-- Choice of carriers for named sorts. -/
  base : Carriers
  /-- No declared sort is empty. -/
  inhabited : ∀ t, Sorted sig t → Nonempty (domain base t)
  /-- A symbol at a particular rank, including nullary constants. -/
  interp : ∀ f ss t, sig.rank f ss t → interpretation base ss t

variable {sig : Signature}

/-- A valuation need only be defined at the variable-sort pairs in the signature. -/
abbrev Valuation (A : Structure sig) :=
  ∀ x s, sig.sorting x = some s → domain A.base s

/-- A heterogeneous frame indexed by position. -/
abbrev Tuple (B : Carriers) (ss : List Srt) := (i : Fin ss.length) → domain B (ss.get i)

/-- Apply a ranked symbol to a frame. -/
@[expose] def feed {B : Carriers} {t : Srt} (ss : List Srt) :
    interpretation B ss t → Tuple B ss → domain B t :=
  match ss with
  | [] => fun f _ => f
  | s :: rest => fun f xs => feed rest (f (xs ⟨0, by simp⟩)) (fun i => xs i.succ)

/-- Variables are either free or bound in a particular frame. -/
inductive Slot : List (List Srt) → Srt → Type where
  | here {ss : List Srt} {Γ} (i : Fin ss.length) : Slot (ss :: Γ) (ss.get i)
  | there {ss Γ t} (j : Slot Γ t) : Slot (ss :: Γ) t

/-- An assignment to the bound variables in scope. -/
abbrev Locals (B : Carriers) (Γ : List (List Srt)) := ∀ t, Slot Γ t → domain B t

/-- All entries of a simultaneous binding are interpreted in the old scope. -/
@[expose] def push {ss Γ} {B : Carriers} (x : Tuple B ss) (ρ : Locals B Γ) :
    Locals B (ss :: Γ)
  | _, .here i => x i
  | _, .there j => ρ _ j

/-- A unary bound variable. -/
@[expose] def bindOne {s Γ} {B : Carriers} (x : domain B s) (ρ : Locals B Γ) :
    Locals B ([s] :: Γ) :=
  push (ss := [s]) (fun ⟨i, h⟩ => by cases i with
    | zero => exact x
    | succ => simp at h) ρ

/-- The tester and selectors of a well-sorted constructor pattern. -/
structure Pattern (sig : Signature) (s : Srt) (ss : List Srt) where
  /-- The constructor symbol. -/
  ctor : String
  /-- Its tester. -/
  test : String
  /-- One selector per field, in order. -/
  get : Fin ss.length → String
  ctorRank : sig.rank ctor ss s
  testRank : sig.rank test [s] .bool
  getRank : ∀ i, sig.rank (get i) [s] (ss.get i)

/-- Figure 7a after resolving ranks. The optional result annotation is kept
as the flag on application, where the result index already determines its sort. -/
inductive Term (sig : Signature) : List (List Srt) → Srt → Type where
  | free {Γ x t} (h : sig.sorting x = some t) : Term sig Γ t
  | localVar {Γ t} (v : Slot Γ t) : Term sig Γ t
  | app {Γ f ss t} (annotation : Bool) (h : sig.rank f ss t)
      (args : ∀ i, Term sig Γ (ss.get i)) : Term sig Γ t
  | all {Γ t} (h : Sorted sig t) (body : Term sig ([t] :: Γ) .bool) : Term sig Γ .bool
  | ex {Γ t} (h : Sorted sig t) (body : Term sig ([t] :: Γ) .bool) : Term sig Γ .bool
  | lam {Γ a b} (h : Sorted sig a) (body : Term sig ([a] :: Γ) b) :
      Term sig Γ (.arrow a b)
  | letMany {Γ t} {ss : List Srt} (args : ∀ i, Term sig Γ (ss.get i))
      (body : Term sig (ss :: Γ) t) : Term sig Γ t
  | arm {Γ t s ss} (p : Pattern sig s ss) (x : Term sig Γ s)
      (body : Term sig (ss :: Γ) t) (next : Term sig Γ t) : Term sig Γ t

/-- Turn an arbitrary mathematical proposition into a Boolean truth value. -/
@[expose] noncomputable def truth (p : Prop) : Bool := by
  classical
  exact decide p

/-- Boolean reflection for quantifiers. -/
theorem truth_iff (p : Prop) : truth p = true ↔ p := by simp [truth]

/-- Each case has its specified result type. An unmatched arm never uses
the unspecified results returned by its selectors. -/
@[expose] noncomputable def eval (A : Structure sig) (θ : Valuation A)
    {Γ : List (List Srt)} {t : Srt} (ρ : Locals A.base Γ) (e : Term sig Γ t) :
    domain A.base t :=
  match e with
  | .free h => θ _ _ h
  | .localVar i => ρ _ i
  | .app _ h args => feed _ (A.interp _ _ _ h) fun i => eval A θ ρ (args i)
  | .all _ b => truth (∀ x, eval A θ (bindOne x ρ) b = true)
  | .ex _ b => truth (∃ x, eval A θ (bindOne x ρ) b = true)
  | .lam _ b => fun x => eval A θ (bindOne x ρ) b
  | .letMany args b => eval A θ (push (fun i => eval A θ ρ (args i)) ρ) b
  | .arm p x b n =>
    let v := eval A θ ρ x
    cond (A.interp _ _ _ p.testRank v)
      (eval A θ (push (fun i => A.interp _ _ _ (p.getRank i) v) ρ) b) (eval A θ ρ n)

/-- The initial bound-variable environment. -/
@[expose] def noLocals (B : Carriers) : Locals B [] := fun _ i => nomatch i

/-- Even quantifiers are just ordinary terms of sort Bool. -/
abbrev Formula (sig : Signature) := Term sig [] .bool

/-- Satisfaction of every asserted formula. -/
@[expose] def SatisfiesAll (A : Structure sig) (θ : Valuation A)
    (Φ : Formula sig → Prop) : Prop :=
  ∀ φ, Φ φ → eval A θ (noLocals _) φ = true

/-- Set of structures interpreting a signature. -/
abbrev ClassOf (sig : Signature) := Structure sig → Prop

/-- Theory satisfiability with a common structure and a common valuation. -/
@[expose] def Sat (T : ClassOf sig) (Φ : Formula sig → Prop) : Prop :=
  ∃ A, T A ∧ ∃ θ, SatisfiesAll A θ Φ

/-- Composition of theories on a common extended vocabulary. -/
theorem sat_compose (T U : ClassOf sig) (Φ : Formula sig → Prop) :
    Sat (fun A => T A ∧ U A) Φ ↔ ∃ A, T A ∧ U A ∧ ∃ θ, SatisfiesAll A θ Φ := by
  simp [Sat, and_assoc]

end Papers.arxiv_2611_28916.SMT
