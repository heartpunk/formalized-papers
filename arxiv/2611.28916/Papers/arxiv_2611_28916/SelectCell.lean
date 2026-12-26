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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.arxiv_2611_28916.Plan

public section

namespace Papers.arxiv_2611_28916.Check.SelectCell

open Enc

/-! ## Positive points-to consumption, including non-head matches

Instantiation/LinearMemoryModel.v:619–650 on a heap containing only live
cells and a single natural-number input. The candidate key, returned value
and remaining heap are all symbolic. A miss is an abort of consumption,
not the miss outcome of a program lookup.
-/

/-- Enumerate all one-cell removals, leaving all other cells in order. -/
@[expose] def choices : Cells → List (Expr × Expr × Cells)
  | [] => []
  | (a, x) :: cs =>
    (a, x, cs) :: (choices cs).map (fun (b, y, r) => (b, y, (a, x) :: r))

variable {D : Decl} {θ : Env} {cs r : Cells} {a b x : Expr} {μ : Heap} {n : Nat} {v : V}

/-- Enumeration includes exactly the decompositions with the chosen row deleted. -/
theorem choice_iff :
    (b, x, r) ∈ choices cs ↔ ∃ l h, cs = l ++ (b, x) :: h ∧ r = l ++ h := by
  induction cs generalizing r with
  | nil =>
    constructor
    · intro m; cases m
    · rintro ⟨l, h, eq, _⟩; cases l <;> contradiction
  | cons c cs ih =>
    obtain ⟨a, y⟩ := c
    rw [choices, List.mem_cons, List.mem_map]
    constructor
    · rintro (eq | ⟨⟨b', x', r'⟩, mem, eq⟩)
      · cases eq; exact ⟨[], _, rfl, rfl⟩
      · cases eq
        obtain ⟨l, h, rfl, rfl⟩ := ih.mp mem
        exact ⟨(a, y) :: l, h, rfl, rfl⟩
    · rintro ⟨l, h, eq, rfl⟩
      cases l with
      | nil => cases eq; exact .inl rfl
      | cons c l =>
        cases eq
        exact .inr ⟨(b, x, l ++ h), ih.mpr ⟨l, h, rfl, rfl⟩, rfl⟩

/-- A lookup at the symbolic key succeeds precisely on the selected address. -/
@[expose] def hit (a b : Expr) : Expr := .bin .eq a b

/-- The other branch retains the full heap and returns the missing-cell diagnostic. -/
@[expose] def miss (a : Expr) (cs : Cells) : Expr × Cells × List Expr :=
  (all (cs.map fun pair => different a pair.1), cs, [.lit (.str "MissingCell"), a])

/-- Every concrete row arises from some symbolic binding, with both values defined. -/
theorem row_iff (mem : Represents D (rowsAt D θ cs) μ) :
    (n, v) ∈ μ ↔ ∃ b x, (b, x) ∈ cs ∧
      eval D θ b = some (.nat n) ∧ eval D θ x = some v := by
  induction cs generalizing μ with
  | nil =>
    change Represents D [] μ at mem
    cases mem
    simp
  | cons c cs ih =>
    obtain ⟨a, y⟩ := c
    change Represents D ((eval D θ a, eval D θ y) :: rowsAt D θ cs) μ at mem
    generalize ha : eval D θ a = addr at mem
    generalize hy : eval D θ y = val at mem
    cases mem with
    | @add _ m i w tail _ _ =>
      rw [List.mem_cons, ih tail]
      constructor
      · rintro (eq | ⟨b, x, hm, hb, hx⟩)
        · cases eq; exact ⟨a, y, .head _, ha, hy⟩
        · exact ⟨b, x, .tail _ hm, hb, hx⟩
      · rintro ⟨b, x, hm, hb, hx⟩
        rcases List.mem_cons.mp hm with eq | rest
        · cases eq
          cases ha.symm.trans hb
          cases hy.symm.trans hx
          exact .inl rfl
        · exact .inr ⟨b, x, rest, hb, hx⟩

/-- A successful branch recovers the value and all remaining cells with a
permutation-aware disjoint split. No position in the input is privileged. -/
theorem remove (mem : Represents D (rowsAt D θ cs) μ)
    (pick : (b, x, r) ∈ choices cs) (addr : eval D θ a = some (.nat n))
    (same : Holds D θ (hit a b)) :
    ∃ w f, eval D θ x = some w ∧ Represents D (rowsAt D θ r) f ∧
      Fresh.split [(n, w)] f μ := by
  obtain ⟨l, h, rfl, rfl⟩ := choice_iff.mp pick
  have eq := (Plan.equal_values same).symm.trans addr
  simp only [rowsAt, List.map_append, List.map_cons, eq] at mem
  obtain ⟨p, q, rfl, left, right, dis⟩ := Plan.cut mem
  generalize hx : eval D θ x = y at right
  cases right with
  | @add _ m _ w tail fresh _ =>
    have apart : n ∉ p.map Prod.fst := fun k => dis n k List.mem_cons_self
    refine ⟨w, p ++ m, rfl, ?_, ?_, ?_⟩
    · rw [rowsAt, List.map_append]
      exact Plan.append left tail (fun i hi hj => dis i hi (.tail _ hj))
    · exact List.perm_middle
    · intro i hi
      cases List.mem_singleton.mp hi
      rw [List.map_append]
      exact fun h => (List.mem_append.mp h).elim apart fresh

/-- A concrete binding yields an actual enumerated branch with a true guard. -/
theorem find (mem : Represents D (rowsAt D θ cs) μ) (addr : eval D θ a = some (.nat n))
    (lookup : (n, v) ∈ μ) :
    ∃ b x r, (b, x, r) ∈ choices cs ∧ Holds D θ (hit a b) ∧ eval D θ x = some v := by
  obtain ⟨b, x, row, hb, hx⟩ := (row_iff mem).mp lookup
  obtain ⟨l, h, eq⟩ := List.mem_iff_append.mp row
  refine ⟨b, x, l ++ h, choice_iff.mpr ⟨_, _, eq, rfl⟩, ?_, hx⟩
  unfold Holds hit
  rw [eval, addr, hb]
  simp [Binary.eval]

/-- The missing-cell path is feasible exactly when no row has the requested
address. This includes the empty heap. -/
theorem absent (mem : Represents D (rowsAt D θ cs) μ) (addr : eval D θ a = some (.nat n)) :
    Holds D θ (miss a cs).1 ↔ n ∉ μ.map Prod.fst := by
  rw [miss, all_iff, ← mem.keys]
  have natural : Member D (eval D θ a) .nat := ⟨_, addr, .nat⟩
  constructor
  · intro h he
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    have hz' := (mem.condition.2 _ (List.mem_map_of_mem hz)).1
    exact (different_iff natural hz').mp (h _ (List.mem_map_of_mem hz)) (addr.trans eq.symm)
  · intro missing e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    have hz' := (mem.condition.2 _ (List.mem_map_of_mem hz)).1
    apply (different_iff natural hz').mpr
    intro eq
    exact missing (List.mem_map.mpr ⟨_, List.mem_map_of_mem hz, eq.symm.trans addr⟩)

/-- The concrete cell and residual state from an actual query branch.
Every present cell has a surviving hit. Absence has a surviving abort
instead. The checker may return UNKNOWN on the selected branch. -/
theorem query {s : Plan.View} {store : List (String × V)} {check : Checker}
    (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (addr : eval D θ a = some (.nat n)) :
    (∀ w, (n, w) ∈ μ →
      ∃ b x r f, (b, x, r) ∈ choices s.mem ∧ eval D θ x = some w ∧
        Fresh.split [(n, w)] f μ ∧
        let result := Plan.assumePure (hit a b) { s with mem := r }
        Plan.pathOf D result θ (store, f) ∧
        stateSat check (linear D) .ox result ≠ .unsat) ∧
    (n ∉ μ.map Prod.fst →
      let result := Plan.assumePure (miss a s.mem).1 s
      Plan.pathOf D result θ (store, μ) ∧
      stateSat check (linear D) .ox result ≠ .unsat) := by
  obtain ⟨hl, ht, pc, st, mem⟩ := Plan.path_iff.mp model
  constructor
  · intro w hw
    obtain ⟨b, x, r, pick, same, hw'⟩ := find mem addr hw
    obtain ⟨w', f, hx, frame, join⟩ := remove mem pick addr same
    cases hx.symm.trans hw'
    have post : Plan.pathOf D (Plan.assumePure (hit a b) { s with mem := r }) θ
        (store, f) := Plan.pure_iff.mpr ⟨same, Plan.path_iff.mpr ⟨hl, ht, pc, st, frame⟩⟩
    exact ⟨b, x, r, f, pick, hw', join, post, state_ox ok (linear_support D).1 ⟨_, _, post⟩⟩
  · intro missing
    have post := (Plan.pure_iff (g := (miss a s.mem).1)).mpr
      ⟨(absent mem addr).mpr missing, model⟩
    exact ⟨post, state_ox ok (linear_support D).1 ⟨_, _, post⟩⟩

end Papers.arxiv_2611_28916.Check.SelectCell
