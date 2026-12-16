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

public import Papers.arxiv_2611_28916.Decision
public import Papers.arxiv_2611_28916.Conditions
public import Papers.arxiv_2611_28916.FrontBase

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- Existence of a valid source interpretation evaluating a formula to true. -/
@[expose] def Sat (D : Decl) (T : Ctx) (e : Expr) : Prop :=
  ∃ θ, Legal D θ ∧ Models D T θ ∧ Holds D θ e

/-- An expression checker has no mode parameter. -/
abbrev Checker := Ctx → Expr → Answer

/-- The two guarantees of Theorem 6.6. -/
@[expose] def Reliable (D : Decl) (check : Checker) : Prop :=
  ∀ T e, Sound (Sat D T e) (check T e)

/-- Symbolic memory interpretation. -/
@[expose] def MemoryRel (H M : Type) := Env → H → M → Prop

/-- The memory-model interface needed for §6.7. -/
structure Memory (H M : Type) where
  /-- Formula for the implicit constraints. -/
  pc : H → Expr
  /-- The representation relation is independent of the query. -/
  models : MemoryRel H M

variable {H M P : Type} {D : Decl} {θ : Env} {check : Checker}

/-- Each modeled memory satisfies the implicit constraints. -/
@[expose] def SupportsOX (D : Decl) (m : Memory H M) : Prop :=
  ∀ θ h μ, m.models θ h μ → Holds D θ (m.pc h)

/-- Every valuation of the implicit constraints has a memory witness. -/
@[expose] def SupportsUX (D : Decl) (m : Memory H M) : Prop :=
  ∀ θ h, Holds D θ (m.pc h) → ∃ μ, m.models θ h μ

/-- The linear memory model of §3 instantiated for state queries. -/
@[expose] noncomputable def linear (D : Decl) : Memory Cells Heap :=
  ⟨heapPC, fun θ h => Represents D (rowsAt D θ h)⟩

/-- Both properties for the memory query, independently of any frame laws for actions. -/
theorem linear_support (D : Decl) : SupportsOX D (linear D) ∧ SupportsUX D (linear D) :=
  ⟨fun _ _ _ h => (heapPC_iff _).mpr ⟨_, h⟩, fun _ _ h => (heapPC_iff _).mp h⟩

/-- A state carries the additional type information of §6.1. -/
structure State (H P : Type) where
  /-- Program store. -/
  store : Bindings
  /-- The list enumerates a finite map. -/
  distinct : (store.map Prod.fst).Nodup
  /-- Symbolic heap. -/
  mem : H
  /-- Folded predicate chunks, including their arguments. -/
  preds : List P
  /-- Path condition. -/
  pc : Expr
  /-- Structured typing information. -/
  types : Ctx

/-- A folded predicate contributes a disjoint fragment to the whole heap. -/
inductive Fold (own : MemoryRel P M) (join : Front.Join M) (θ : Env) :
    List P → M → M → Prop where
  | nil {μ} : Fold own join θ [] μ μ
  | cons {p ps μ a b w} : own θ p a → Fold own join θ ps μ b → join a b w →
      Fold own join θ (p :: ps) μ w

/-- Concrete interpretation, including all folded resources. -/
@[expose] def RepresentsState (D : Decl) (m : Memory H M)
    (own : MemoryRel P M) (join : Front.Join M) (s : State H P) :
    Front.Path Env (List (String × V) × M) :=
  fun θ b => Legal D θ ∧ Models D s.types θ ∧ Holds D θ s.pc ∧
    StoreAt D (storeValues D θ s.store) b.1 ∧
    ∃ μ, m.models θ s.mem μ ∧ Fold own join θ s.preds μ b.2

/-- Verification and witness modes treat folded predicates differently. -/
inductive Mode where
  | ox | ux
  deriving DecidableEq

/-- The combined constraint deliberately omits the predicates. -/
@[expose] def formula (m : Memory H M) (s : State H P) : Expr :=
  .bin .and s.pc (.bin .and (storePC s.store) (m.pc s.mem))

/-- The state satisfiability check on page 24. -/
@[expose] def stateSat (check : Checker) (m : Memory H M) (mode : Mode)
    (s : State H P) : Answer :=
  match mode, s.preds with
  | .ux, _ :: _ => .unknown
  | _, _ => check s.types (formula m s)

/-- Entailment requires both a Boolean result and absence of a counterexample. -/
@[expose] def entails (check : Checker) (s : State H P) (e : Expr) : Prop :=
  check s.types (.bin .and s.pc (.un .neg (.test e .bool))) = .unsat ∧
  check s.types (.bin .and s.pc (.un .neg e)) = .unsat

variable {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M} {s : State H P}

/-- Theorem 6.7 OX. Omitting predicate chunks can only weaken the satisfiability test. -/
theorem state_ox (sound : Reliable D check) (support : SupportsOX D m)
    (h : Front.Sat (RepresentsState D m own join s)) : stateSat check m .ox s ≠ .unsat := by
  obtain ⟨θ, b, legal, ht, path, store, μ, heap, _⟩ := h
  apply (sound s.types (formula m s)).ox
  exact ⟨θ, legal, ht, conjunction.mpr ⟨path, conjunction.mpr
    ⟨(storePC_iff s.store).mpr ⟨b.1, store⟩, support θ s.mem μ heap⟩⟩⟩

/-- Theorem 6.7 UX. A positive answer entails absence of hidden chunks. -/
theorem state_ux (sound : Reliable D check) (support : SupportsUX D m)
    (yes : stateSat check m .ux s = .sat) : Front.Sat (RepresentsState D m own join s) := by
  unfold stateSat at yes
  split at yes
  · cases yes
  next h =>
    have nil : s.preds = [] := by
      cases e : s.preds with
      | nil => rfl
      | cons p ps => exact (h p ps rfl e).elim
    obtain ⟨θ, legal, ht, hf⟩ := (sound _ _).ux yes
    obtain ⟨path, rest⟩ := conjunction.mp hf
    obtain ⟨store, heap⟩ := conjunction.mp rest
    obtain ⟨v, hv⟩ := (storePC_iff _).mp store
    obtain ⟨μ, hμ⟩ := support θ _ heap
    exact ⟨θ, (v, μ), legal, ht, path, hv, μ, hμ, by rw [nil]; exact .nil⟩

/-- Theorem 6.7, entailment uses only the OX implication of the solver contract. -/
theorem entails_sound (sound : Reliable D check) {e : Expr} (proof : entails check s e)
    {b} (h : RepresentsState D m own join s θ b) : Holds D θ e := by
  obtain ⟨legal, ht, path, _⟩ := h
  apply boolean_or_false
  · exact Classical.byContradiction fun no =>
      (sound _ _).ox ⟨θ, legal, ht, conjunction.mpr ⟨path, nonmember.mpr no⟩⟩ proof.1
  · exact fun no =>
      (sound _ _).ox ⟨θ, legal, ht, conjunction.mpr ⟨path, negation.mpr no⟩⟩ proof.2

end Papers.arxiv_2611_28916.Check
