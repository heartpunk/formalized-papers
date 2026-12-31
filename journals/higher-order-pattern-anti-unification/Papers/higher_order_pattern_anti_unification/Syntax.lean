module

/- Source: Alexander Baumgartner, Temur Kutsia, Jordi Levy, Mateu Villaret,
"Higher-Order Pattern Anti-Unification in Linear Time", JAR 58 (2017), 293–310,
§2, https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent Lean representation, with de Bruijn indices for bound variables.
-/


public section

namespace Papers.higher_order_pattern_anti_unification

/-- Simple types built from arbitrary named base types. -/
inductive Ty where
  | base : String → Ty
  | arr : Ty → Ty → Ty
  deriving @[expose] DecidableEq, Repr

/-- Typed symbols. Variable and constant namespaces are separate constructors. -/
structure Symbol where
  /-- The symbol's textual identity, within its type and constructor namespace. -/
  name : String
  /-- The simple type assigned to the symbol. -/
  ty : Ty
  deriving @[expose] DecidableEq, Repr

/-- Terms modulo binder naming, but not yet modulo βη conversion. -/
inductive Term where
  | bound : Nat → Term
  | free : Symbol → Term
  | const : Symbol → Term
  | lam : Ty → Term → Term
  | app : Term → Term → Term
  deriving @[expose] DecidableEq, Repr

/-- Types of enclosing binders, ordered from nearest to farthest. -/
abbrev Context := List Ty

/-- The type of a well-scoped term; de Bruijn zero denotes the nearest binder. -/
@[expose] def Term.typeOf (Γ : Context) : Term → Option Ty
  | .bound i => Γ[i]?
  | .free v | .const v => some v.ty
  | .lam a b => (b.typeOf (a :: Γ)).map (Ty.arr a)
  | .app f x => do
    let .arr a b ← f.typeOf Γ | none
    let c ← x.typeOf Γ
    if a = c then some b else none

/-- Raise bound-variable indices at or above a cutoff. -/
@[expose] def Term.shift (k : Nat) : Term → Term
  | .bound i => .bound (if i < k then i else i + 1)
  | .free v => .free v
  | .const c => .const c
  | .lam a b => .lam a (b.shift (k + 1))
  | .app f x => .app (f.shift k) (x.shift k)

/- A neutral spine may have functional type while it is being applied.
A long normal term of functional type must instead begin with a lambda. -/
mutual
  /-- Well-typed η-long β-normal terms: abstractions at arrow
  types and neutral spines at base types. -/
  inductive LongNormal : Context → Term → Ty → Prop where
    | base {Γ : Context} {t : Term} {b : String} :
        Neutral Γ t (.base b) → LongNormal Γ t (.base b)
    | lam {Γ : Context} {a b : Ty} {t : Term} :
        LongNormal (a :: Γ) t b → LongNormal Γ (.lam a t) (.arr a b)

  /-- Typed variable- or constant-headed application spines with long-normal arguments. -/
  inductive Neutral : Context → Term → Ty → Prop where
    | bound {Γ : Context} {i : Nat} {a : Ty} :
        Γ[i]? = some a → Neutral Γ (.bound i) a
    | free (Γ : Context) (v : Symbol) : Neutral Γ (.free v) v.ty
    | const (Γ : Context) (v : Symbol) : Neutral Γ (.const v) v.ty
    | app {Γ : Context} {f x : Term} {a b : Ty} :
        Neutral Γ f (.arr a b) → LongNormal Γ x a → Neutral Γ (.app f x) b
end

/-- η-expansion of a neutral expression at a specified type. In the arrow
case the new argument is itself expanded at its argument type. -/
inductive EtaExpand : Ty → Term → Term → Prop where
  | base (b : String) (t : Term) : EtaExpand (.base b) t t
  | arr {a b : Ty} {t arg body : Term} :
      EtaExpand a (.bound 0) arg →
      EtaExpand b (.app (t.shift 0) arg) body →
      EtaExpand (.arr a b) t (.lam a body)

/-- Left-associatively apply a head to the arguments in their list order. -/
@[expose] def Term.apps (head : Term) (args : List Term) : Term :=
  args.foldl Term.app head

/-- A list of arguments consists of η-expansions of bound variables. -/
inductive BoundArguments (Γ : Context) : List Nat → List Term → Prop where
  | nil : BoundArguments Γ [] []
  | cons {i : Nat} {a : Ty} {arg : Term} {is : List Nat} {args : List Term} :
      Γ[i]? = some a → EtaExpand a (.bound i) arg →
      BoundArguments Γ is args →
      BoundArguments Γ (i :: is) (arg :: args)

/-- The rigid heads of a pattern are constants and bound variables. -/
inductive Rigid : Term → Prop where
  | const (v : Symbol) : Rigid (.const v)
  | bound (i : Nat) : Rigid (.bound i)
  | app {f x : Term} : Rigid f → Rigid (.app f x)

/-- Miller's restriction on free-variable heads. The argument indices of
each free head are distinct; their η-expansions may contain abstractions. -/
inductive PatternShape : Context → Term → Prop where
  | lam {Γ : Context} {a : Ty} {t : Term} :
      PatternShape (a :: Γ) t → PatternShape Γ (.lam a t)
  | bound (Γ : Context) (i : Nat) : PatternShape Γ (.bound i)
  | const (Γ : Context) (v : Symbol) : PatternShape Γ (.const v)
  | app {Γ : Context} {f x : Term} :
      Rigid f → PatternShape Γ f → PatternShape Γ x → PatternShape Γ (.app f x)
  | free {Γ : Context} {v : Symbol} {is : List Nat} {args : List Term} :
      is.Nodup → BoundArguments Γ is args → PatternShape Γ ((Term.free v).apps args)

/-- Higher-order patterns in η-long β-normal form. The paper does NOT
restrict the input terms of the anti-unification procedure to this class. -/
@[expose] def Pattern (Γ : Context) (t : Term) (a : Ty) : Prop :=
  LongNormal Γ t a ∧ PatternShape Γ t


theorem LongNormal.hasType {Γ : Context} {t : Term} {a : Ty}
    (h : LongNormal Γ t a) : t.typeOf Γ = some a :=
  LongNormal.rec
    (motive_1 := fun Γ t a _ => t.typeOf Γ = some a)
    (motive_2 := fun Γ t a _ => t.typeOf Γ = some a)
    (fun _ ih => ih)
    (fun _ ih => by simp [Term.typeOf, ih])
    (fun e => e)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ hf hx => by simp [Term.typeOf, hf, hx])
    h

end Papers.higher_order_pattern_anti_unification
