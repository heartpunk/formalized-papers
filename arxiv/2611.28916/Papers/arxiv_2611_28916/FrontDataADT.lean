module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeBase
public import Papers.arxiv_2611_28916.FrontData

public section

namespace Papers.arxiv_2611_28916.Front.Data

open Enc

/-! ## §4.2 and Appendix B.1. Values, logical expressions and first-match evaluation -/

/-- Appendix B.3. A value is a pre-value with a proof of well-formedness. -/
abbrev Val (D : Decl) := {v : V // HasType D v .dyn}

/-- Dynamic embedding of a Boolean. -/
@[expose] def boolean {D : Decl} (b : Bool) : Val D := ⟨.bool b, .dyn .bool⟩

/-- Logical interpretations and program stores have separate names. -/
abbrev Bindings (D : Decl) := String → Option (Val D)

/-- Environment-specialized expressions. Function calls remain explicit requests. -/
abbrev LExp (D : Decl) := Bindings D → Bindings D → Tree (Val D)

variable {D : Decl}

/-- The empty interpretation or store. -/
@[expose] def empty : Bindings D := fun _ => none

/-- Simultaneous update with distinct pattern variables, or function parameters. -/
@[expose] def update (θ : Bindings D) (xs : List String) (vs : List (Val D)) : Bindings D :=
  fun x => ((xs.zip vs).lookup x).or (θ x)

/-- Check a pre-value before embedding it. -/
@[expose] noncomputable def checked (D : Decl) (v : V) : Option (Val D) := by
  classical
  exact if h : HasType D v .dyn then some ⟨v, h⟩ else none

/-- Checking the underlying pre-value recovers the original well-formed value. -/
theorem checked_val (v : Val D) : checked D v.val = some v := by
  simp only [checked, dite_eq_left v.property]

/-- Recovering fields from their raw representation does not change them. -/
theorem checked_fields (vs : List (Val D)) :
    (vs.map Subtype.val).mapM (checked D) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.mapM_cons, checked_val, ih]; rfl

/-- Constructor formation checks the declaration, arity and all argument types. -/
@[expose] noncomputable def construct (c : String) (vs : List (Val D)) : Option (Val D) := by
  classical
  exact match h : D.ctor c with
  | none => none
  | some (ts, d) =>
    if ok : D.declared d ∧ Args D (vs.map Subtype.val) ts then
      some ⟨.ctor d c (vs.map Subtype.val), .dyn (.ctor ok.1 h ok.2)⟩
    else none

/-- The resulting value records the datatype and constructor as well as the fields. -/
theorem construct_ok {c d : String} {ts : List Ty} {vs : List (Val D)}
    (decl : D.ctor c = some (ts, d)) (hd : D.declared d)
    (args : Args D (vs.map Subtype.val) ts) :
    construct c vs = some ⟨.ctor d c (vs.map Subtype.val), .dyn (.ctor hd decl args)⟩ := by
  unfold construct
  split
  · rename_i eq
    rw [decl] at eq
    contradiction
  · rename_i ts' d' eq
    rw [decl] at eq
    cases eq
    rw [dite_eq_left ⟨hd, args⟩]

/-- Tester failure includes a scrutinee that evaluated to the error result. -/
@[expose] def tester (c : String) (x : Option (Val D)) : Bool :=
  match x.map Subtype.val with
  | some (.ctor _ k _) => k == c
  | _ => false

/-- Testing always returns a Boolean after a terminating scrutinee. -/
theorem tester_error (c : String) : tester c (D := D) none = false := rfl

/-- First-order patterns of Appendix B.1. -/
inductive Pattern where
  | var (name : String)
  | ctor (name : String) (fields : List String)

/-- Matching by constructor name alone, with a variable acting as a catch-all. -/
@[expose] def Pattern.accepts (c : String) : Pattern → Bool
  | .var _ => true
  | .ctor k _ => c == k

/-- A variable binds the whole scrutinee. A constructor binds its fields. -/
@[expose] def Pattern.bind (θ : Bindings D) (v : Val D) (args : List (Val D)) :
    Pattern → Bindings D
  | .var x => update θ [x] [v]
  | .ctor _ xs => update θ xs args

/-- Select the first successful test, retaining the pattern for opening its binders. -/
@[expose] def select {α : Type} (c : String) (bs : List (Pattern × α)) :=
  bs.find? (fun b => Pattern.accepts c b.1)

/-- Characterization by the least matching index, written as a split of the branch list. -/
theorem first_match {α : Type} (c : String) (bs : List (Pattern × α)) (b : Pattern × α) :
    select c bs = some b ↔ ∃ before after, bs = before ++ b :: after ∧
      (∀ x ∈ before, Pattern.accepts c x.1 = false) ∧ Pattern.accepts c b.1 = true := by
  constructor
  · induction bs with
    | nil => simp [select]
    | cons x xs ih =>
      simp only [select, List.find?_cons]
      split
      · intro h
        cases h
        exact ⟨[], xs, rfl, by simp, by assumption⟩
      · intro h
        obtain ⟨us, vs, rfl, a, e⟩ := ih h
        refine ⟨x :: us, vs, rfl, ?_, e⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | hy
        · simp_all
        · exact a y hy
  · rintro ⟨before, after, rfl, no, yes⟩
    induction before with
    | nil => simp [select, yes]
    | cons x xs ih =>
      have h := no x List.mem_cons_self
      have k := ih fun a ha => no a (List.mem_cons_of_mem x ha)
      simp [select, List.find?_cons, h] at k ⊢
      exact k

/-- A match fails on an evaluation error, a non-constructor, the wrong datatype,
ill-formed fields or a missing branch. The selected body retains the program store. -/
@[expose] noncomputable def dispatch (θ s : Bindings D) (d : String)
    (bs : List (Pattern × LExp D)) (x : Option (Val D)) : Tree (Val D) :=
  match x with
  | none => .done none
  | some v =>
    match v.val with
    | .ctor a c vs =>
      if a = d then
        match select c bs, vs.mapM (checked D) with
        | some (p, body), some args => body (p.bind θ v args) s
        | _, _ => .done none
      else .done none
    | _ => .done none

/-- For declared constructor values dispatch opens exactly the first matching branch. -/
theorem dispatch_ok {θ s : Bindings D} {d c : String} {vs : List (Val D)}
    {bs : List (Pattern × LExp D)} {p : Pattern} {body : LExp D} {v : Val D}
    (hv : v.val = .ctor d c (vs.map Subtype.val)) (h : select c bs = some (p, body)) :
    dispatch θ s d bs (some v) = body (p.bind θ v vs) s := by
  simp only [dispatch, hv, checked_fields, h, ite_true]

/-- Assemble an evaluated vector before applying a constructor, operator or function.
An error in an argument is propagated. -/
@[expose] def collect (θ s : Bindings D) :
    List (LExp D) → (List (Val D) → Tree (Val D)) → Tree (Val D)
  | [], k => k []
  | e :: es, k =>
    (e θ s).thenDo fun
    | none => .done none
    | some v => collect θ s es (fun vs => k (v :: vs))

namespace LExp

/-- Logical or program variable reference. -/
@[expose] def var (logical : Bool) (x : String) : LExp D :=
  fun θ s => .done ((if logical then θ else s) x)

/-- A constant value. -/
@[expose] def lit (v : Val D) : LExp D := fun _ _ => .done (some v)

/-- Lift any of the partial strict primitive operators. -/
@[expose] def op (f : List (Val D) → Option (Val D)) (es : List (LExp D)) : LExp D :=
  fun θ s => collect θ s es (fun vs => .done (f vs))

/-- Built-in list construction, distinct from a user-declared ADT. -/
@[expose] noncomputable def list (es : List (LExp D)) : LExp D :=
  op (fun vs => checked D (.list (vs.map Subtype.val))) es

/-- Logical constructor application. -/
@[expose] noncomputable def ctor (c : String) (es : List (LExp D)) : LExp D :=
  op (construct c) es

/-- Constructor tester, including the false case for evaluation errors. -/
@[expose] def isCtor (e : LExp D) (c : String) : LExp D :=
  fun θ s => (e θ s).thenDo (fun x => .done (some (boolean (tester c x))))

/-- Type membership tests also return false on evaluation error. -/
@[expose] noncomputable def member (e : LExp D) (t : Ty) : LExp D := by
  classical
  exact fun θ s => (e θ s).thenDo (fun x =>
    .done (some (boolean (decide (∃ v, x = some v ∧ HasType D v.val t)))))

/-- Match expressions keep program and logical variables distinct. -/
@[expose] noncomputable def casesOnADT (e : LExp D) (d : String)
    (bs : List (Pattern × LExp D)) : LExp D :=
  fun θ s => (e θ s).thenDo (dispatch θ s d bs)

/-- Calls are evaluated under the logical function context of §4.4. -/
@[expose] def call (f : String) (es : List (LExp D)) : LExp D :=
  fun θ s => collect θ s es (invoke f)

end LExp

end Papers.arxiv_2611_28916.Front.Data
