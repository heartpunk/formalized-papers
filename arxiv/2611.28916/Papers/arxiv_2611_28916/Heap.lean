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

public import Papers.arxiv_2611_28916.EncodeBase

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- The addresses in a concrete linear memory are natural numbers.
A row list enumerates the finite map without relying on any ordering of keys. -/
abbrev Heap := List (Nat × V)

/-- Raw results may fail at either the address or the contents of a binding. -/
abbrev Rows := List (Option V × Option V)

/-- Type membership as a condition on a possibly undefined expression. -/
@[expose] def Member (D : Decl) (r : Option V) (t : Ty) : Prop :=
  ∃ v, r = some v ∧ HasType D v t

/-- The three conjuncts of the linear memory query on page 24. -/
@[expose] def LinearPC (D : Decl) (rows : Rows) : Prop :=
  (rows.map Prod.fst).Nodup ∧
    ∀ a ∈ rows, Member D a.1 .nat ∧ Member D a.2 .dyn

/-- The disjoint union of interpreted singletons. No alias is permitted,
including aliases between syntactically distinct address expressions. -/
inductive Represents (D : Decl) : Rows → Heap → Prop where
  | empty : Represents D [] []
  | add {rows μ n v} : Represents D rows μ → n ∉ μ.map Prod.fst → HasType D v .dyn →
      Represents D ((some (.nat n), some v) :: rows) ((n, v) :: μ)

variable {D : Decl} {rows : Rows} {μ : Heap}

/-- Every allocated address is present among the evaluated symbolic addresses and conversely. -/
theorem Represents.keys (h : Represents D rows μ) (i : Nat) :
    some (.nat i : V) ∈ rows.map Prod.fst ↔ i ∈ μ.map Prod.fst := by
  induction h with
  | empty => simp
  | add _ _ _ ih => simp [ih]

/-- The constraints implicit in the linear heap are necessary for a model. -/
theorem Represents.condition (h : Represents D rows μ) : LinearPC D rows := by
  induction h with
  | empty => simp [LinearPC]
  | @add rs mem n v hp fresh hv ih =>
    refine ⟨List.nodup_cons.mpr ⟨fun e => fresh ((hp.keys n).mp e), ih.1⟩, ?_⟩
    intro a e
    rcases List.mem_cons.mp e with rfl | k
    · exact ⟨⟨_, rfl, .nat⟩, ⟨_, rfl, hv⟩⟩
    · exact ih.2 _ k

/-- Conversely the solver conditions suffice to construct a disjoint heap. -/
theorem linear_iff : LinearPC D rows ↔ ∃ μ, Represents D rows μ := by
  refine ⟨?_, fun ⟨_, h⟩ => h.condition⟩
  induction rows with
  | nil => exact fun _ => ⟨[], .empty⟩
  | cons row rs ih =>
    intro pc
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp pc.1
    obtain ⟨μ, hμ⟩ := ih ⟨nd, fun a ha => pc.2 a (List.mem_cons_of_mem _ ha)⟩
    rcases row with ⟨a, b⟩
    obtain ⟨⟨v, ea, hv⟩, w, eb, hw⟩ := pc.2 (a, b) List.mem_cons_self
    change a = some v at ea
    change b = some w at eb
    subst a b
    cases hv with
    | @nat n => exact ⟨_, .add hμ (fun e => fresh ((hμ.keys n).mpr e)) hw⟩

/-- Program bindings share one address space for names. The symbolic store is
enumerated once per key. Each value in its range must be defined. -/
inductive StoreAt (D : Decl) : List (String × Option V) → List (String × V) → Prop where
  | empty : StoreAt D [] []
  | add {t s x v} : StoreAt D t s → HasType D v .dyn →
      StoreAt D ((x, some v) :: t) ((x, v) :: s)

/-- Store satisfiability is the conjunction of Val tests over the range. -/
theorem store_iff (D : Decl) (t : List (String × Option V)) :
    (∀ a ∈ t, Member D a.2 .dyn) ↔ ∃ s, StoreAt D t s := by
  induction t with
  | nil => exact ⟨fun _ => ⟨_, .empty⟩, fun _ _ h => by cases h⟩
  | cons b t ih =>
    obtain ⟨x, v⟩ := b
    constructor
    · intro h
      obtain ⟨w, e, hw⟩ := h _ List.mem_cons_self
      change v = some w at e
      subst v
      obtain ⟨s, hs⟩ := ih.mp (fun a k => h a (List.mem_cons_of_mem _ k))
      exact ⟨_, .add hs hw⟩
    · rintro ⟨s, hs⟩
      cases hs with
      | add ht hv =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | k
        · exact ⟨_, rfl, hv⟩
        · exact ih.mpr ⟨_, ht⟩ a k

end Papers.arxiv_2611_28916.Check
