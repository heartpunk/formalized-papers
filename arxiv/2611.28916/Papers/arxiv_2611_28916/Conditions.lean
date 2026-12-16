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

public import Papers.arxiv_2611_28916.EncodeExpr
public import Papers.arxiv_2611_28916.Heap

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- A Boolean query succeeds only on true, never on an evaluation error. -/
@[expose] def Holds (D : Decl) (θ : Env) (e : Expr) : Prop :=
  eval D θ e = some (.bool true)

variable {D : Decl} {θ : Env} {e f : Expr}

/-- Both conjuncts of an accepted query evaluate successfully. -/
theorem conjunction : Holds D θ (.bin .and e f) ↔ Holds D θ e ∧ Holds D θ f := by
  unfold Holds
  rw [eval]
  cases eval D θ e with
  | none => simp
  | some v =>
    cases eval D θ f with
    | none => simp
    | some w => cases v <;> cases w <;> simp [Binary.eval]

/-- Failure of evaluation is different from Boolean false. -/
theorem negation : Holds D θ (.un .neg e) ↔ eval D θ e = some (.bool false) := by
  unfold Holds
  rw [eval]
  cases eval D θ e with
  | none => simp
  | some v => cases v <;> simp [Unary.eval]

/-- Type membership internalizes evaluation failure. -/
theorem membership {t : Ty} : Holds D θ (.test e t) ↔ Member D (eval D θ e) t := by
  classical
  simp [Holds, eval, isType, Member]

/-- The negation of membership also succeeds when evaluation fails. -/
theorem nonmember {t : Ty} : Holds D θ (.un .neg (.test e t)) ↔
    ¬ Member D (eval D θ e) t := by
  classical
  rw [negation]
  simp [eval, isType, Member]

/-- An ill-typed or undefined expression is caught by the first entailment query. -/
theorem boolean_or_false (h : Member D (eval D θ e) .bool)
    (nf : eval D θ e ≠ some (.bool false)) : Holds D θ e := by
  obtain ⟨v, he, ht⟩ := h
  cases ht with
  | @bool b => cases b <;> simp_all [Holds]

/-- Boolean conjunction of an arbitrary finite list. -/
@[expose] def all : List Expr → Expr
  | [] => .lit (.bool true)
  | x :: xs => .bin .and x (all xs)

/-- Satisfaction of a collected list of formulas. -/
theorem all_iff (xs : List Expr) : Holds D θ (all xs) ↔ ∀ x ∈ xs, Holds D θ x := by
  induction xs with
  | nil =>
    have ht : HasType D (.bool true) .dyn := .dyn .bool
    simp [all, Holds, eval, ht]
  | cons e es ih => rw [all, conjunction, ih]; simp

/-- Test two addresses with the paper's strict inequality. -/
@[expose] def different (e f : Expr) : Expr := .un .neg (.bin .eq e f)

/-- With valid addresses the test is precisely non-aliasing. -/
theorem different_iff (h : Member D (eval D θ e) .nat) (k : Member D (eval D θ f) .nat) :
    Holds D θ (different e f) ↔ eval D θ e ≠ eval D θ f := by
  classical
  obtain ⟨v, hv, _⟩ := h
  obtain ⟨w, hw, _⟩ := k
  unfold different
  rw [negation, eval, hv, hw]
  simp [Binary.eval]

/-- A store is enumerated by distinct program names. -/
abbrev Bindings := List (String × Expr)

/-- The constraint for all store entries in §6.7. -/
@[expose] def storePC (s : Bindings) : Expr :=
  all (s.map fun kv => .test kv.2 .dyn)

/-- Simultaneous evaluation of variable bindings. -/
@[expose] noncomputable def storeValues (D : Decl) (θ : Env) (s : Bindings) :=
  s.map fun kv => (kv.1, eval D θ kv.2)

/-- Existence of a model of the store is reduced to one Boolean expression. -/
theorem storePC_iff (s : Bindings) :
    Holds D θ (storePC s) ↔ ∃ v, StoreAt D (storeValues D θ s) v := by
  rw [storePC, all_iff, ← store_iff]
  constructor
  · intro h b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact membership.mp (h _ (List.mem_map_of_mem hp))
  · intro h e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact membership.mpr (h _ (List.mem_map_of_mem hp))

/-- A finite list of symbolic points-to facts. -/
abbrev Cells := List (Expr × Expr)

/-- Evaluate the address and contents in the same valuation. -/
@[expose] noncomputable def rowsAt (D : Decl) (θ : Env) (xs : Cells) : Rows :=
  xs.map fun kv => (eval D θ kv.1, eval D θ kv.2)

/-- The nested conjunction visits each unordered pair of addresses exactly once. -/
@[expose] def heapPC : Cells → Expr
  | [] => .lit (.bool true)
  | (a, v) :: xs =>
    .bin .and (.test a .nat) (.bin .and (.test v .dyn)
      (.bin .and (heapPC xs) (all (xs.map fun p => different a p.1))))

/-- The full linear-heap formula is exact, including alias conflicts. -/
theorem heapPC_iff (xs : Cells) :
    Holds D θ (heapPC xs) ↔ ∃ μ, Represents D (rowsAt D θ xs) μ := by
  rw [← linear_iff]
  induction xs with
  | nil =>
    have ht : HasType D (.bool true) .dyn := .dyn .bool
    simp [heapPC, Holds, eval, ht, LinearPC, rowsAt]
  | cons a xs ih =>
    obtain ⟨a, v⟩ := a
    rw [heapPC, conjunction, membership, conjunction, membership, conjunction, ih, all_iff]
    change _ ↔ LinearPC D ((eval D θ a, eval D θ v) :: rowsAt D θ xs)
    constructor
    · rintro ⟨ha, hv, ⟨hs, hm⟩, h⟩
      refine ⟨List.nodup_cons.mpr ⟨?_, hs⟩, ?_⟩
      · intro hit
        obtain ⟨p, hp, eq⟩ := List.mem_map.mp hit
        have ht := (hm _ hp).1
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (different_iff ha ht).mp (h _ (List.mem_map_of_mem hq)) eq.symm
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | k
        · exact ⟨ha, hv⟩
        · exact hm _ k
    · rintro ⟨hs, hm⟩
      obtain ⟨ha, hv⟩ := hm _ List.mem_cons_self
      obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hs
      refine ⟨ha, hv, ⟨nd, fun p hp => hm _ (List.mem_cons_of_mem _ hp)⟩, ?_⟩
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have k : (eval D θ p.1, eval D θ p.2) ∈ rowsAt D θ xs := List.mem_map_of_mem hp
      apply (different_iff ha (hm _ (List.mem_cons_of_mem _ k)).1).mpr
      exact fun eq => fresh (List.mem_map.mpr ⟨_, k, eq.symm⟩)

end Papers.arxiv_2611_28916.Check
