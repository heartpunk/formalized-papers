module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.SMTModel

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- The variables declared in the query, including typed variables absent from the term. -/
@[expose] def Declared (T : Ctx) (names : List String) (x : String) : Prop :=
  x ∈ names ∨ ∃ t, T x = some t

/-- Appendix C.4. These constraints occur at the top level, outside expression tests. -/
@[expose] def Guards (D : Decl) (T : Ctx) (names : List String) (ρ : Valuation) : Prop :=
  ∀ x, Declared T names x → SMT.Guard D (T x) (ρ x)

/-- An SMT valuation is a total function. At names not declared by the query,
complete the function with arbitrary legal source data or an undefined entry.
There is no extra solver constraint at a declared name. -/
@[expose] def Extension (D : Decl) (T : Ctx) (names : List String) (ρ : Valuation) : Prop :=
  ∀ x, ¬Declared T names x → SMT.Guard D none (ρ x)

variable {D : Decl} {T : Ctx} {θ : Env} {ρ : Valuation} {names : List String}

/-- Pointwise embedding at declared and optional variables. -/
@[expose] def valuation (θ : Env) : Valuation := fun x => embed (θ x)

/-- A source interpretation supplies a valuation satisfying all representability guards. -/
theorem from_source (ht : Models D T θ) (hl : Legal D θ) (names : List String) :
    Guards D T names (valuation θ) ∧ Extension D T names (valuation θ) :=
  ⟨fun x _ => ⟨θ x, rfl, ht x, hl x⟩,
   fun x _ => ⟨θ x, rfl, (fun _ h => by cases h), hl x⟩⟩

/-- A solution of the guards can be completed without changing any declared value. -/
theorem extend (h : Guards D T names ρ) :
    ∃ η, Guards D T names η ∧ Extension D T names η ∧
      ∀ x, Declared T names x → η x = ρ x := by
  classical
  let η : Valuation := fun x => if Declared T names x then ρ x else .absent
  have agree : ∀ x, Declared T names x → η x = ρ x := fun _ hx => ite_eq_left hx
  refine ⟨η, fun x hx => ?_, fun x hx => ?_, agree⟩
  · rw [agree x hx]
    exact h x hx
  · have e : η x = .absent := ite_eq_right hx
    exact ⟨none, e, (fun _ he => by cases he), (fun _ he => by cases he)⟩

/-- Decoding guarded valuations works for optional, absent and typed variables.
In particular no negative SMT integer can serve as a natural-number witness. -/
theorem to_source (g : Guards D T names ρ) (extra : Extension D T names ρ) :
    ∃ θ, Models D T θ ∧ Legal D θ ∧ ∀ x, Enc.Equiv (θ x) (ρ x) := by
  have all : ∀ x, SMT.Guard D (T x) (ρ x) := by
    intro x
    by_cases h : Declared T names x
    · exact g x h
    · have ht : T x = none := by
        cases e : T x with
        | none => rfl
        | some t => exact (h (.inr ⟨t, e⟩)).elim
      rw [ht]
      exact extra x h
  let θ := fun x => Classical.choose (all x)
  have spec := fun x => Classical.choose_spec (all x)
  exact ⟨θ, fun x => (spec x).2.1, fun x => (spec x).2.2, fun x => (spec x).1⟩

/-- Typed variables must be present, even if the expression does not mention them. -/
theorem absent_iff (D : Decl) (t : Option Ty) : SMT.Guard D t .absent ↔ t = none := by
  constructor
  · rintro ⟨_ | v, h, ht, _⟩
    · cases t with
      | none => rfl
      | some u => obtain ⟨_, impossible, _⟩ := ht u rfl; cases impossible
    · cases h
  · rintro rfl
    exact ⟨none, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- Merely inhabiting the SMT sort does not suffice. -/
theorem excludes_extra (D : Decl) (t : Option Ty) (n : Nat) : ¬ SMT.Guard D t (.extra n) := by
  rintro ⟨_ | v, h, _⟩ <;> cases h

/-- The additional typing component in §6.1 can safely record an entailed type. -/
theorem refine_type (x : String) (t : Ty) (p : Env → Prop)
    (entails : ∀ η, p η → Models D T η → ∃ v, η x = some v ∧ HasType D v t)
    (fresh : T x = none) :
    p θ ∧ Models D T θ ↔ p θ ∧ Models D (fun y => if y = x then some t else T y) θ := by
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun y u hy => ?_⟩
    change (if y = x then some t else T y) = some u at hy
    split at hy
    next h => cases h; cases hy; exact entails θ hp ht
    next => exact ht y u hy
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun y u hy => ht y u ?_⟩
    change (if y = x then some t else T y) = some u
    split
    next h => subst y; rw [fresh] at hy; cases hy
    next => exact hy

end Papers.arxiv_2611_28916.Check
