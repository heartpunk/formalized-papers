module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontAssertions
public import Papers.arxiv_2611_28916.Heap

public section

namespace Papers.arxiv_2611_28916.Front.Linear

open Enc Data

open Papers.arxiv_2611_28916.Check (Represents Rows Heap)

/-! ## §§3.2, 3.4. Concrete and symbolic lookup in the linear model -/

/-- Read the finite map denoted by the solver's list of address-value pairs. -/
@[expose] noncomputable def decode (D : Decl) : Heap → Mem D
  | [] => emptyMem D
  | (n, v) :: xs => (decode D xs).set n (checked D v)

variable {W : Type} {D : Decl} {rows : Rows} {μ : Heap}

/-- Reading a single value corresponds exactly to matching one interpreted symbolic binding. -/
theorem read_iff (h : Represents D rows μ) (n : Nat) (v : Val D) :
    (decode D μ).get n = some v ↔ (some (.nat n), some v.val) ∈ rows := by
  induction h with
  | empty => simp [decode, emptyMem]
  | @add rs mem k w h fresh hw ih =>
    have ok : checked D w = some ⟨w, hw⟩ := checked_val (D := D) ⟨w, hw⟩
    by_cases eq : n = k
    · subst n
      have no : (some (.nat k), some v.val) ∉ rs :=
        fun m => fresh ((h.keys k).mp (List.mem_map.mpr ⟨_, m, rfl⟩))
      simp [decode, Mem.set, ok, no]
      exact ⟨fun eq => (congrArg Subtype.val eq).symm, fun eq => Subtype.ext eq.symm⟩
    · simp [decode, Mem.set, eq, ih]

/-- The missing-cell rule takes the conjunction of disequalities against all keys. -/
theorem miss_iff (h : Represents D rows μ) (n : Nat) :
    (decode D μ).get n = none ↔ some (.nat n) ∉ rows.map Prod.fst := by
  induction h with
  | empty => simp [decode, emptyMem]
  | @add rs mem k w h fresh hw ih =>
    have ok : checked D w = some ⟨w, hw⟩ := checked_val (D := D) ⟨w, hw⟩
    by_cases eq : n = k <;> simp [decode, Mem.set, ok, eq, ih]

/-- There are no folded predicate resources in this lookup. -/
@[expose] def Exposed (p : Path W (State D)) (rs : W → Rows) : Prop :=
  ∀ θ s, p θ s → ∃ m, Represents D (rs θ) m ∧ s.2 = decode D m

variable {p : Path W (State D)} {rs : W → Rows} {θ : W} {t : State D}

/-- The exposed success branch is exactly the disjunction of the matching-address branches. -/
theorem lookup_ok_iff (ex : Exposed p rs) (x : String) (e : PExp D) :
    image (atom (lookup x e)) p .ok θ t ↔
      ∃ s, p θ s ∧ ∃ n, ∃ v : Val D, (e.eval s.1).map Subtype.val = some (.nat n) ∧
        (some (.nat n), some v.val) ∈ rs θ ∧ t = put s x v := by
  simp only [image, atom, not_false_eq_true, true_and]
  refine exists_congr fun s => and_congr_right fun hp => ?_
  obtain ⟨m, h, hm⟩ := ex θ s hp
  simp only [lookup, location, ← read_iff h, ← hm]
  cases ev : e.eval s.1 with
  | none => simp [Result.Is]
  | some v =>
    cases hv : v.val <;> simp [hv, Result.Is]
    rename_i n
    cases hget : s.2.get n <;> simp
    rename_i w
    exact ⟨fun a => ⟨w.val, w.property, rfl, a⟩, fun ⟨_, _, eq, a⟩ => eq.symm ▸ a⟩

/-- The exposed miss branch agrees on the precise error store, including the address. -/
theorem lookup_miss_iff (ex : Exposed p rs) (x : String) (e : PExp D) :
    image (atom (lookup x e)) p .miss θ t ↔
      ∃ s, p θ s ∧ ∃ n, (e.eval s.1).map Subtype.val = some (.nat n) ∧
        some (.nat n) ∉ (rs θ).map Prod.fst ∧ t = missing s n := by
  simp only [image, atom, not_false_eq_true, true_and]
  refine exists_congr fun s => and_congr_right fun hp => ?_
  obtain ⟨m, h, hm⟩ := ex θ s hp
  simp only [lookup, location, ← miss_iff h, ← hm]
  cases ev : e.eval s.1 with
  | none => simp [Result.Is]
  | some v =>
    cases hv : v.val <;> simp [hv, Result.Is]
    rename_i n
    cases hget : s.2.get n <;> simp

/-- A failed address evaluation has a distinct diagnostic from a defined non-address. -/
theorem lookup_err_iff (x : String) (e : PExp D) :
    image (atom (lookup x e)) p .err θ t ↔
      ∃ s, p θ s ∧ ((e.eval s.1 = none ∧ t = fault s "ExprEval") ∨
        ∃ v : Val D, e.eval s.1 = some v ∧ (∀ n, v.val ≠ .nat n) ∧ t = fault s "Type") := by
  simp only [image, atom, not_false_eq_true, true_and]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  simp only [lookup, location]
  cases ev : e.eval s.1 with
  | none => simp [Result.Is]
  | some v =>
    cases hv : v.val <;> simp [hv, Result.Is]
    rename_i n
    cases hget : s.2.get n <;> simp

end Papers.arxiv_2611_28916.Front.Linear
