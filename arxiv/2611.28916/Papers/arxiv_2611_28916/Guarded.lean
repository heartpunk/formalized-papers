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


public import Papers.arxiv_2611_28916.Outcomes

public section

namespace Papers.arxiv_2611_28916.Check.Search

open Enc SelectCell

/-! CSE/theories/CPInstantiation.v:17–22,295–299,321–332 (Figshare v2).
Check already substituted inputs in implication mode before each positive
cell demand. The wrapper keeps failed implication separate from absence. -/

/-- The input test uses check_impl_without_ste (SMTInterface.v:88).
Both counterexample queries must return UNSAT (SMTSexp.v:24–28). -/
@[expose] def authorized (check : Checker) (s : Plan.View) (a : Expr) : Bool :=
  let e := Expr.test a .dyn
  let empty : Ctx := fun _ => none
  decide (check empty (.bin .and s.pc (.un .neg (.test e .bool))) = .unsat ∧
    check empty (.bin .and s.pc (.un .neg e)) = .unsat)

/-- Terminal status of a list of positive resource requests. -/
inductive Exit where
  /-- All requests have been consumed. -/
  | done
  /-- Input validity was not established. The current request was never issued. -/
  | input (request : Expr)
  /-- Keep the memory branch as evidence. The plan consumer returns the pre-lookup state. -/
  | missing (request : Expr) (branch : Plan.View)

/-- Run one checked request at a time. The middle component records successful
reads for replay, even on abort. Only a successful hit reaches the recursive call. -/
@[expose] noncomputable def guarded (D : Decl) (check : Checker) :
    List Expr → Plan.View → List (Exit × List Expr × Plan.View)
  | [], s => [(.done, [], s)]
  | a :: rest, s =>
    if authorized check s a then
      (run D check [a] s).flatMap fun (_, pending, vs, t) =>
        match pending with
        | [] => (guarded D check rest t).map fun (k, ys, u) => (k, vs ++ ys, u)
        | _ :: _ => [(.missing a t, [], s)]
    else [(.input a, [], s)]

variable {D : Decl} {θ : Env} {s : Plan.View} {a : Expr} {v : V}
  {store : List (String × V)} {μ : Heap} {check : Checker}

/-- Passing the input check implies a genuine source value in each model. -/
theorem authorized_value (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (h : authorized check s a = true) : Member D (eval D θ a) .dyn := by
  let u : Plan.View := { s with types := fun _ => none }
  obtain ⟨l, _, p, st, m⟩ := Plan.path_iff.mp model
  have frame : Plan.pathOf D u θ (store, μ) :=
    Plan.path_iff.mpr ⟨l, (fun _ _ e => by cases e), p, st, m⟩
  unfold authorized at h
  rw [decide_eq_true_eq] at h
  exact membership.mp (entails_sound ok (s := u) (e := .test a .dyn)
    h frame)

/-- Even on an empty heap, an undefined request stops before any lookup,
without disturbing the caller or testing any subsequent request. -/
theorem undefined_input (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (bad : eval D θ a = none) (rest : List Expr) :
    guarded D check (a :: rest) s = [(.input a, [], s)] := by
  rw [guarded, ite_eq_right]
  intro h
  obtain ⟨_, e, _⟩ := authorized_value ok model h
  cases bad.symm.trans e

private theorem addressCases (v : V) (μ : Heap) :
    (∃ n, v = .nat n ∧ n ∈ μ.map Prod.fst) ∨
      (∀ n ∈ μ.map Prod.fst, v ≠ .nat n) := by
  cases v with
  | nat n =>
    by_cases h : n ∈ μ.map Prod.fst
    · exact .inl ⟨n, rfl, h⟩
    · exact .inr fun i hi e => h ((V.nat.inj e).symm ▸ hi)
  | _ => exact .inr fun _ _ h => by cases h

/-- Generalize the natural-key absence lemma to values of any source type.
The conjunction is evaluated over exactly the represented rows. -/
theorem absent_value {cs : Cells} (mem : Represents D (rowsAt D θ cs) μ)
    (ha : eval D θ a = some v) :
    Holds D θ (miss a cs).1 ↔ ∀ n ∈ μ.map Prod.fst, v ≠ .nat n := by
  induction cs generalizing μ with
  | nil =>
    change Represents D [] μ at mem
    cases mem
    simp [miss, all_iff]
  | cons c cs ih =>
    change Represents D ((eval D θ c.1, eval D θ c.2) :: rowsAt D θ cs) μ at mem
    generalize hb : eval D θ c.1 = b at mem
    generalize eval D θ c.2 = y at mem
    cases mem with
    | @add _ m n w rows _ _ =>
      have head : Holds D θ (different a c.1) ↔ v ≠ .nat n := by
        rw [different, negation, eval, ha, hb]
        simp [Binary.eval]
      change Holds D θ (.bin .and (different a c.1) (miss a cs).1) ↔ _
      rw [conjunction, head, ih rows]
      simp

/-- A defined value distinct from every live address gives a real miss,
including when the value is not a natural number. -/
theorem value_miss (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (ha : eval D θ a = some v) (apart : ∀ n ∈ μ.map Prod.fst, v ≠ .nat n) :
    ([], [a], [], stop [a] s) ∈ run D check [a] s ∧
      Plan.pathOf D (stop [a] s) θ (store, μ) := by
  have mem := (Plan.path_iff.mp model).2.2.2.2
  have post : Plan.pathOf D (stop [a] s) θ (store, μ) :=
    Plan.pure_iff.mpr ⟨(absent_value mem ha).mpr apart, model⟩
  have candidate : ([], [a], [], stop [a] s) ∈ attempts [a] s :=
    attempts_iff.mpr ⟨rfl, s, List.mem_singleton_self _, rfl⟩
  exact ⟨List.mem_filter.mpr ⟨candidate,
    bne_iff_ne.mpr (state_ox ok (linear_support D).1 ⟨_, _, post⟩)⟩, post⟩

/-- Concrete evidence for a surviving branch. An input abort only says
that implication failed. A missing-cell abort proves genuine absence. -/
inductive ReplayPath (D : Decl) (check : Checker) (θ : Env) :
    List Expr → Plan.View → Heap → Exit → List Expr → Plan.View → Heap → Prop where
  /-- Consumption of the empty plan preserves the complete state. -/
  | done {u m} : ReplayPath D check θ [] u m .done [] u m
  /-- Failed implication leaves this request and the heap untouched. -/
  | input {e es u m} : authorized check u e = false →
      ReplayPath D check θ (e :: es) u m (.input e) [] u m
  /-- The value exists but coincides with no live key. -/
  | missing {e es u m value} : authorized check u e = true →
      eval D θ e = some value → (∀ n ∈ m.map Prod.fst, value ≠ .nat n) →
      Holds D θ (miss e u.mem).1 →
      ReplayPath D check θ (e :: es) u m (.missing e (stop [e] u)) [] u m
  /-- Recover the binding read, the remaining heap and the exact next state. -/
  | hit {e es u m n w vs mid g k ys t f} : authorized check u e = true →
      ([e], [], vs, mid) ∈ run D check [e] u →
      readsAt D θ [e] vs [(n, w)] → m.Perm ((n, w) :: g) →
      ReplayPath D check θ es mid g k ys t f →
      ReplayPath D check θ (e :: es) u m k (vs ++ ys) t f

/-- No address hypothesis. Each input model survives at a terminal branch,
including explicit failure of a reached implication query. -/
theorem guarded_total (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (as : List Expr) :
    ∃ k ys t f, (k, ys, t) ∈ guarded D check as s ∧ Plan.pathOf D t θ (store, f) ∧
      ReplayPath D check θ as s μ k ys t f := by
  induction as generalizing s μ with
  | nil => exact ⟨.done, [], s, μ, List.mem_singleton_self _, model, .done⟩
  | cons a rest ih =>
    rw [guarded]
    split
    next h =>
      obtain ⟨v, ha, _⟩ := authorized_value ok model h
      rcases addressCases v μ with ⟨n, rfl, here⟩ | apart
      · obtain ⟨⟨i, w⟩, hw, rfl⟩ := List.mem_map.mp here
        obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp hw
        have split : μ.Perm ([(i, w)] ++ (l ++ r)) := eq.symm ▸ List.perm_middle
        have read : [a].mapM (eval D θ) = some [V.nat i] := by
          simp only [List.mapM_cons, ha, List.mapM_nil]; rfl
        obtain ⟨vs, u, g, pick, values, mid, perm⟩ :=
          retain (as := [a]) (l := [a]) (r := []) ok model rfl split read trivial
        obtain ⟨k, ys, t, f, chosen, out, path⟩ := ih mid
        exact ⟨k, vs ++ ys, t, f, List.mem_flatMap.mpr
          ⟨_, pick, List.mem_map.mpr ⟨_, chosen, rfl⟩⟩, out,
          .hit h pick values (split.trans (perm.symm.cons _)) path⟩
      · obtain ⟨pick, post⟩ := value_miss ok model ha apart
        exact ⟨_, _, _, _, List.mem_flatMap.mpr ⟨_, pick, List.mem_singleton_self _⟩, model,
          .missing h ha apart (Plan.pure_iff.mp post).1⟩
    next h => exact ⟨.input a, [], s, μ, List.mem_singleton_self _, model,
      .input (Bool.eq_false_iff.mpr h)⟩

end Papers.arxiv_2611_28916.Check.Search
