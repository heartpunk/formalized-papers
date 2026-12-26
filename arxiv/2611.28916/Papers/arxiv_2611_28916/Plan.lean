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

public import Papers.arxiv_2611_28916.Replay

public section

namespace Papers.arxiv_2611_28916.Check.Plan

open Enc Front Fresh

/-! ## Already instantiated matching plans on linear memory

CPInstantiation.v:17–22, 258–302, 412–423. Here each item is a points-to
assertion whose address and value are already symbolic expressions. The
order is significant because Fresh.resources joins lists by concatenation.
Equality checks are symbolic, so matching does not require literal equality.
-/

variable {D : Decl} {θ : Env} {xs ys : Rows} {a b μ : Heap}

/-- Join two represented fragments, disallowing semantic address collisions. -/
theorem append (left : Represents D xs a) (right : Represents D ys b)
    (disjoint : ∀ i ∈ a.map Prod.fst, i ∉ b.map Prod.fst) :
    Represents D (xs ++ ys) (a ++ b) := by
  induction left with
  | empty => exact right
  | @add rs m n v prev fresh hv ih =>
    refine .add (ih (fun i hi => disjoint i (.tail _ hi))) ?_ hv
    change n ∉ (m ++ b).map Prod.fst
    rw [List.map_append]
    exact fun h => (List.mem_append.mp h).elim fresh (disjoint n List.mem_cons_self)

/-- Every concrete realization of an ordered heap splits at a symbolic boundary. -/
theorem cut (h : Represents D (xs ++ ys) μ) :
    ∃ a b, μ = a ++ b ∧ Represents D xs a ∧ Represents D ys b ∧
      ∀ i ∈ a.map Prod.fst, i ∉ b.map Prod.fst := by
  induction xs generalizing μ with
  | nil => exact ⟨[], μ, rfl, .empty, h, by simp⟩
  | cons row rs ih =>
    rw [List.cons_append] at h
    cases h with
    | @add _ m n v h fresh hv =>
      obtain ⟨a, b, rfl, left, right, disjoint⟩ := ih h
      rw [List.map_append] at fresh
      refine ⟨(n,v) :: a, b, rfl, .add left (fun k => fresh (List.mem_append.mpr (.inl k))) hv,
        right, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | tail
      · exact fun k => fresh (List.mem_append.mpr (.inr k))
      · exact disjoint i tail

/-- Compile a fixed ordered plan to a pure condition and a residual symbolic heap.
There is no viable split when the requested number of cells exceeds the supply. -/
@[expose] def compile : Cells → Cells → Option (Expr × Cells)
  | [], rest => some (.lit (.bool true), rest)
  | _ :: _, [] => none
  | (a, x) :: more, (b, y) :: tail => (compile more tail).map fun (condPC, rest) =>
    (.bin .and (.bin .eq a b) (.bin .and (.bin .eq x y) condPC), rest)

variable {need haveCells rest : Cells} {g : Expr}

theorem fits :
    (compile need haveCells).isSome = true ↔ need.length ≤ haveCells.length := by
  induction need generalizing haveCells with
  | nil => simp [compile]
  | cons h t ih =>
    cases haveCells with
    | nil => simp [compile]
    | cons c cs => simp [compile, ih]

private theorem equal_values {x y : Expr} (h : Holds D θ (.bin .eq x y)) :
    Enc.eval D θ x = Enc.eval D θ y := by
  unfold Holds at h
  rw [Enc.eval] at h
  cases hx : Enc.eval D θ x <;> cases hy : Enc.eval D θ y <;>
    simp [hx, hy, Binary.eval] at h ⊢
  exact h

/-- In particular a true guard cannot be obtained by comparing two failed evaluations. -/
theorem matched (plan : compile need haveCells = some (g, rest)) (yes : Holds D θ g) :
    rowsAt D θ haveCells = rowsAt D θ need ++ rowsAt D θ rest := by
  induction need generalizing haveCells g rest with
  | nil =>
    simp only [compile, Option.some.injEq, Prod.mk.injEq] at plan
    exact congrArg (rowsAt D θ) plan.2
  | cons x xs ih =>
    cases haveCells with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨⟨c, r⟩, e, eq⟩ := Option.map_eq_some_iff.mp plan
      cases eq
      obtain ⟨a, b⟩ := conjunction.mp yes
      obtain ⟨v, tail⟩ := conjunction.mp b
      simp only [rowsAt, List.map_cons, List.cons_append, equal_values a, equal_values v]
      exact congrArg (_ :: ·) (ih e tail)

/-- No folded predicates are stored in this linear fragment. -/
abbrev View := State Cells Empty

/-- Exact path denotation of a symbolic linear state. -/
@[expose] def pathOf (D : Decl) (s : View) := RepresentsState D (linear D) own split s

/-- The heap assertion leaves the shared store unrestricted. -/
@[expose] def chunk (D : Decl) (cs : Cells) : Path Env Raw :=
  fun ρ x => Represents D (rowsAt D ρ cs) x.2

variable {s : View} {t : Raw}

private theorem unfold_empty {m w} {ps : List Empty} (h : Fold own split θ ps m w) : m = w := by
  cases h with
  | nil => rfl
  | cons _ _ _ => contradiction

theorem path_iff :
    pathOf D s θ t ↔ Legal D θ ∧ Models D s.types θ ∧ Holds D θ s.pc ∧
      StoreAt D (storeValues D θ s.store) t.1 ∧ Represents D (rowsAt D θ s.mem) t.2 := by
  constructor
  · rintro ⟨hl, ht, pc, store, m, hm, fold⟩
    have same := unfold_empty fold
    exact ⟨hl, ht, pc, store, same ▸ hm⟩
  · rintro ⟨hl, ht, pc, store, mem⟩
    have nil : s.preds = [] := by cases s.preds <;> first | rfl | contradiction
    exact ⟨hl, ht, pc, store, _, mem, by rw [nil]; exact .nil⟩

/-- Already-substituted pure consumption in SAT mode, also used for production. -/
@[expose] def assumePure (e : Expr) (s : View) : View :=
  { s with pc := .bin .and e s.pc }

theorem pure_iff : pathOf D (assumePure g s) θ t ↔ Holds D θ g ∧ pathOf D s θ t := by
  rw [path_iff, path_iff]
  simp only [assumePure, conjunction]
  exact ⟨fun ⟨l, h, ⟨a, b⟩, x⟩ => ⟨a, l, h, b, x⟩,
    fun ⟨a, l, h, b, x⟩ => ⟨l, h, ⟨a, b⟩, x⟩⟩

/-- Production inserts the instantiated block. The new state's heapPC enforces
the implicit type and disjointness conditions, even at symbolic aliases. -/
@[expose] def put (need : Cells) (s : View) : View := { s with mem := need ++ s.mem }

theorem put_iff :
    pathOf D (put need s) θ t ↔ produce resources (pathOf D s) (chunk D need) θ t := by
  rw [path_iff]
  constructor
  · rintro ⟨hl, ht, pc, store, mem⟩
    rw [put, rowsAt, List.map_append] at mem
    obtain ⟨a, b, eq, ha, hb, dis⟩ := cut mem
    exact ⟨(t.1, a), (t.1, b), ⟨rfl, rfl, eq, dis⟩, ha,
      path_iff.mpr ⟨hl, ht, pc, store, hb⟩⟩
  · rintro ⟨x, f, ⟨_, st, eq, dis⟩, left, right⟩
    obtain ⟨hl, ht, pc, store, mem⟩ := path_iff.mp right
    refine ⟨hl, ht, pc, st ▸ store, ?_⟩
    rw [put, rowsAt, List.map_append, eq]
    exact append left mem dis

/-- Consumption by assumption strengthens the path condition. -/
@[expose] def takeUX (need : Cells) (s : View) : Option View :=
  (compile need s.mem).map fun (e, r) => assumePure e { s with mem := r }

/-- Consumption by implication requires two successful entailment checks.
UNKNOWN on either subquery fails this plan. -/
@[expose] def takeOX (check : Checker) (need : Cells) (s : View) : Option View :=
  (compile need s.mem).bind fun (e, r) =>
    if check s.types (.bin .and s.pc (.un .neg (.test e .bool))) = .unsat ∧
        check s.types (.bin .and s.pc (.un .neg e)) = .unsat then
      some { s with mem := r }
    else none

variable {out : View} {check : Checker}

/-- UX consumption allows reconstruction with any disjoint satisfying chunk. -/
theorem take_ux (step : takeUX need s = some out) :
    Front.Entails (pathOf D out) (uxFrame resources (pathOf D s) (chunk D need)) := by
  obtain ⟨⟨e, r⟩, plan, rfl⟩ := Option.map_eq_some_iff.mp step
  intro ρ f model x t j hx
  obtain ⟨yes, frame⟩ := pure_iff.mp model
  have whole := put_iff.mpr ⟨x, f, j, hx, frame⟩
  obtain ⟨hl, ht, pc, store, heap⟩ := path_iff.mp whole
  refine path_iff.mpr ⟨hl, ht, pc, store, ?_⟩
  rw [matched plan yes]
  simpa only [put, rowsAt, List.map_append] using heap

/-- OX consumption constructs a residual frame for every incoming model. -/
theorem take_ox (ok : Reliable D check) (step : takeOX check need s = some out) :
    Front.Entails (pathOf D s) (produce resources (pathOf D out) (chunk D need)) := by
  obtain ⟨⟨e, r⟩, plan, test⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at test
  split at test
  next yes =>
    cases test
    intro ρ t model
    have eq := matched plan (entails_sound ok (s := s) (e := e) yes model)
    obtain ⟨hl, ht, pc, store, heap⟩ := path_iff.mp model
    rw [eq] at heap
    apply put_iff.mp
    refine path_iff.mpr ⟨hl, ht, pc, store, ?_⟩
    simpa only [put, rowsAt, List.map_append] using heap
  next => contradiction

/-- The actual UX plan feeds a fold, including models of the residual frame. -/
theorem fold {rhs : Path Env Raw} (eq : ∀ ρ x, chunk D need ρ x ↔ rhs ρ x)
    (step : takeUX need s = some out) :
    UX.GhostStep resources (fun _ => False) (.fold (chunk D need) rhs eq)
      (pathOf D s) (UX.changeResource resources (pathOf D s) (chunk D need) rhs) ∧
    Front.Entails (produce resources (pathOf D out) rhs)
      (UX.changeResource resources (pathOf D s) (chunk D need) rhs) := by
  refine ⟨.fold, ?_⟩
  rintro ρ x ⟨a, f, j, ha, hf⟩
  exact ⟨a, f, j, ha, take_ux step ρ f hf⟩

/-- An OX match supplies the availability premise of ghost code. -/
theorem available (ok : Reliable D check) (step : takeOX check need s = some out) :
    Available resources (pathOf D s) (chunk D need) := by
  intro ρ x h
  obtain ⟨a, f, join, matchChunk, _⟩ := take_ox ok step ρ x h
  exact ⟨a, f, join, matchChunk⟩

/-- Ordered consumption determines the residual for *every* decomposition,
so a leak test on the computed output is enough for Appendix A.3. -/
theorem residual (ok : Reliable D check) (step : takeOX check need s = some out) :
    Front.Entails (consume resources (pathOf D s) (chunk D need)) (pathOf D out) := by
  rintro ρ f ⟨x, a, model, j, ha⟩
  obtain ⟨b, r, jr, hb, frame⟩ := take_ox ok step ρ x model
  have same : a.2 = b.2 := Option.some.inj ((Replay.cells_read ha).symm.trans
    (Replay.cells_read hb))
  have heaps := j.2.2.1.symm.trans jr.2.2.1
  rw [same] at heaps
  have eq : f = r := Prod.ext (j.2.1.trans jr.2.1.symm) (List.append_cancel_left heaps)
  exact eq.symm ▸ frame

/-- Closing a plan with an empty residual discharges the actual leak check. -/
theorem discharge (ok : Reliable D check) (step : takeOX check need s = some out)
    (done : out.mem = []) (guard : Guard Env Raw) :
    Discharged resources guard (pathOf D s) (chunk D need) := by
  refine ⟨available ok step, ?_⟩
  intro _ ρ f h
  have mem := (path_iff.mp (residual ok step ρ f h)).2.2.2.2
  rw [done] at mem
  exact Option.some.inj (Replay.cells_read mem).symm

/-- Reproduction after a UX match preserves the source denotation, including
the shared store and the disjoint residual heap. -/
theorem restore (step : takeUX need s = some out) :
    Front.Entails (pathOf D (put need out)) (pathOf D s) := by
  intro ρ x h
  obtain ⟨a, f, j, ha, hf⟩ := put_iff.mp h
  exact take_ux step ρ f hf a x j ha

end Papers.arxiv_2611_28916.Check.Plan
