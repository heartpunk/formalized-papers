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

public import Papers.arxiv_2611_28916.SearchTyping

public section

namespace Papers.arxiv_2611_28916.Check.Search

open Enc SelectCell

/-! ## Run a whole sequence without supplying the failing position

CSE/theories/Instantiation/LinearMemoryModel.v:619–650 (Figshare v2).
Iterate LCR_pos_cell and stop on LCR_cell_miss. The remaining requests
include the one that failed. Earlier outputs are kept for replay only.
This is consumption of positive, single-address resources in live memory.
-/

/-- Every cut, including failure on the first request and total success. -/
@[expose] def cuts : List Expr → List (List Expr × List Expr)
  | [] => [([], [])]
  | a :: as => ([], a :: as) :: (cuts as).map fun (l, r) => (a :: l, r)

/-- The enumerated cuts are exactly the prefix and suffix pairs that
reconstruct the original request sequence in order. -/
theorem cuts_iff {l r as : List Expr} : (l, r) ∈ cuts as ↔ as = l ++ r := by
  induction as generalizing l with
  | nil => simp [cuts]
  | cons a as ih =>
    rw [cuts, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨⟨p, q⟩, h, e⟩)
      · cases h; rfl
      · cases e; rw [ih.mp h]; rfl
    · cases l with
      | nil => intro h; exact .inl (by simp [h])
      | cons b l =>
        intro h
        obtain ⟨rfl, eq⟩ := List.cons.inj h
        exact .inr ⟨(l, r), ih.mpr eq, rfl⟩

/-- The failed request does not delete a cell. The suffix is never executed. -/
@[expose] def stop : List Expr → Plan.View → Plan.View
  | [], t => t
  | a :: _, t => Plan.assumePure (miss a t.mem).1 t

/-- Only the failing operation's diagnostic is returned on abort. -/
@[expose] def outputs (vs : List Expr) : List Expr → List Expr
  | [] => vs
  | a :: _ => (miss a []).2.2

/-- Each candidate records requests consumed, requests pending, replay values
and the final state. Guards decide whether any model reaches this cut. -/
@[expose] def attempts (as : List Expr) (s : Plan.View) :=
  (cuts as).flatMap fun (l, r) =>
    (plans l s).map fun (vs, t) => (l, r, vs, stop r t)

/-- Only UNSAT can remove a candidate in OX. -/
@[expose] noncomputable def run (D : Decl) (check : Checker) (as : List Expr) (s : Plan.View) :=
  (attempts as s).filter fun p => stateSat check (linear D) .ox p.2.2.2 != .unsat

variable {D : Decl} {θ : Env} {s t : Plan.View} {as l r vs : List Expr}
  {store : List (String × V)} {μ f taken : Heap} {check : Checker}

/-- Every consumed prefix has exactly the requested suffix at the stopping point. -/
theorem attempts_iff :
    (l, r, vs, t) ∈ attempts as s ↔ as = l ++ r ∧
      ∃ u, (vs, u) ∈ plans l s ∧ t = stop r u := by
  rw [attempts, List.mem_flatMap]
  constructor
  · rintro ⟨⟨p, q⟩, h, out⟩
    obtain ⟨⟨ys, u⟩, plan, e⟩ := List.mem_map.mp out
    cases e
    exact ⟨cuts_iff.mp h, u, plan, rfl⟩
  · rintro ⟨eq, u, plan, rfl⟩
    exact ⟨(l, r), cuts_iff.mpr eq, List.mem_map.mpr ⟨(vs, u), plan, rfl⟩⟩

/-- No further request, or the next requested address is absent. -/
@[expose] def terminal (D : Decl) (θ : Env) (f : Heap) : List Expr → Prop
  | [] => True
  | a :: _ => ∃ n, eval D θ a = some (.nat n) ∧ n ∉ f.map Prod.fst

/-- The successful prefix is fully justified, and an abort is the first
missing address. In particular a model of the residual cannot invent a
missing cell by forgetting a constraint on a previously removed cell. -/
theorem explain (chosen : (l, r, vs, t) ∈ run D check as s)
    (args : ∀ e tail, r = e :: tail → ∃ n, eval D θ e = some (.nat n))
    (post : Plan.pathOf D t θ (store, f)) :
    as = l ++ r ∧ terminal D θ f r ∧
      ∃ cells m, readsAt D θ l vs cells ∧ Plan.pathOf D s θ (store, m) ∧
        Fresh.split cells f m := by
  obtain ⟨eq, u, plan, rfl⟩ := attempts_iff.mp (List.mem_filter.mp chosen).1
  refine ⟨eq, ?_⟩
  cases r with
  | nil => exact ⟨trivial, sound plan post⟩
  | cons a tail =>
    obtain ⟨guard, frame⟩ := Plan.pure_iff.mp post
    obtain ⟨n, ha⟩ := args a tail rfl
    have mem := (Plan.path_iff.mp frame).2.2.2.2
    exact ⟨⟨n, ha, (absent mem ha).mp guard⟩, sound plan frame⟩

/-- A complete or first-failing concrete run survives symbolic enumeration
and OX checking, even when the next request aliases a previous one. -/
theorem retain (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (eq : as = l ++ r) (split : μ.Perm (taken ++ f))
    (input : l.mapM (eval D θ) = some (taken.map fun p => V.nat p.1))
    (last : terminal D θ f r) :
    ∃ ys u g, (l, r, ys, u) ∈ run D check as s ∧ readsAt D θ l ys taken ∧
      Plan.pathOf D u θ (store, g) ∧ g.Perm f := by
  obtain ⟨ys, u, g, plan, read, frame, perm⟩ := complete model split input
  have post : Plan.pathOf D (stop r u) θ (store, g) := by
    cases r with
    | nil => exact frame
    | cons a tail =>
      obtain ⟨n, ha, missing⟩ := last
      have mem := (Plan.path_iff.mp frame).2.2.2.2
      exact Plan.pure_iff.mpr ⟨(absent mem ha).mpr
        (fun h => missing ((perm.map Prod.fst).mem_iff.mp h)), frame⟩
  refine ⟨ys, stop r u, g, List.mem_filter.mpr ⟨?_, ?_⟩, read, post, perm⟩
  · exact attempts_iff.mpr ⟨eq, u, plan, rfl⟩
  · exact bne_iff_ne.mpr (state_ox ok (linear_support D).1 ⟨_, _, post⟩)

/-- Derive the cut from natural-valued requests and the concrete memory.
The only case distinction uses decidable membership of a natural address. -/
theorem divide (μ : Heap) (args : ∀ e ∈ as, ∃ n, eval D θ e = some (.nat n)) :
    ∃ l r taken f, as = l ++ r ∧ μ.Perm (taken ++ f) ∧
      l.mapM (eval D θ) = some (taken.map fun p => V.nat p.1) ∧ terminal D θ f r := by
  induction as generalizing μ with
  | nil => exact ⟨[], [], [], μ, rfl, List.Perm.refl _, rfl, trivial⟩
  | cons a as ih =>
    obtain ⟨n, ha⟩ := args a List.mem_cons_self
    by_cases h : n ∈ μ.map Prod.fst
    · obtain ⟨⟨k, v⟩, here, rfl⟩ := List.mem_map.mp h
      obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp here
      obtain ⟨l, r, cells, g, eq, perm, read, last⟩ :=
        ih (p ++ q) (fun e he => args e (.tail _ he))
      refine ⟨a :: l, r, (k, v) :: cells, g, congrArg (a :: ·) eq,
        List.perm_middle.trans (perm.cons _), ?_, last⟩
      simp only [List.mapM_cons, ha, read, List.map_cons]
      rfl
    · exact ⟨[], a :: as, [], μ, rfl, List.Perm.refl _, rfl, n, ha, h⟩

/-- No split, failing address, head position or fuel is required. -/
theorem total (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (args : ∀ e ∈ as, ∃ n, eval D θ e = some (.nat n)) :
    ∃ l r ys u g taken, (l, r, ys, u) ∈ run D check as s ∧
      Plan.pathOf D u θ (store, g) ∧ as = l ++ r ∧ terminal D θ g r ∧
      readsAt D θ l ys taken ∧ Fresh.split taken g μ := by
  obtain ⟨l, r, cells, f, eq, split, read, last⟩ := divide μ args
  obtain ⟨ys, u, g, chosen, _, frame, _⟩ := retain ok model eq split read last
  have next : ∀ e tail, r = e :: tail → ∃ n, eval D θ e = some (.nat n) := by
    intro e tail h
    exact args e (by rw [eq, h]; exact List.mem_append.mpr (.inr List.mem_cons_self))
  obtain ⟨_, stopHere, taken, m, values, pre, join⟩ := explain chosen next frame
  have old := (Plan.path_iff.mp model).2.2.2.2
  have new := (Plan.path_iff.mp pre).2.2.2.2
  have same : μ = m := Option.some.inj ((Replay.cells_read old).symm.trans
    (Replay.cells_read new))
  exact ⟨l, r, ys, u, g, taken, chosen, frame, eq, stopHere, values, same.symm ▸ join⟩

/-- Decoding reports the successful values or exactly the diagnostic of
LCR_cell_miss, with the failing address evaluated in the original valuation. -/
theorem report (chosen : (l, r, vs, t) ∈ run D check as s)
    (args : ∀ e tail, r = e :: tail → ∃ n, eval D θ e = some (.nat n))
    (model : Plan.pathOf D s θ (store, μ))
    (post : Plan.pathOf D t θ (store, f)) :
    ∃ cells, as = l ++ r ∧ readsAt D θ l vs cells ∧ Fresh.split cells f μ ∧
      (match r with
       | [] => (outputs vs r).mapM (eval D θ) = some (cells.map Prod.snd)
       | a :: _ => ∃ n, eval D θ a = some (.nat n) ∧ n ∉ f.map Prod.fst ∧
           (outputs vs r).mapM (eval D θ) = some [.str "MissingCell", .nat n]) := by
  obtain ⟨eq, last, cells, m, read, pre, split⟩ := explain chosen args post
  have old := (Plan.path_iff.mp model).2.2.2.2
  have new := (Plan.path_iff.mp pre).2.2.2.2
  have same : μ = m := Option.some.inj ((Replay.cells_read old).symm.trans
    (Replay.cells_read new))
  refine ⟨cells, eq, read, same.symm ▸ split, ?_⟩
  cases r with
  | nil => exact read.2
  | cons a tail =>
    obtain ⟨n, ha, missing⟩ := last
    refine ⟨n, ha, missing, ?_⟩
    have ok : HasType D (.str "MissingCell") .dyn := .dyn .str
    change [Expr.lit (.str "MissingCell"), a].mapM (eval D θ) = _
    rw [List.mapM_cons, List.mapM_cons, ha, Enc.eval, ite_eq_left ok]
    rfl

namespace Example

open NextCell

/-- Address one is consumed and requested again. Even the two remaining
cells cannot satisfy the second request. The third is never reached. -/
theorem repeated {c : Checker} (ok : Reliable lang c) (later : Expr) :
    ∃ ys u g, ([address], [address, later], ys, u) ∈
        run lang c [address, address, later] initial ∧
      readsAt lang env [address] ys [(1, .nat 7)] ∧
      Plan.pathOf lang u env ([], g) ∧ g.Perm [(0, .null), (2, .bool false)] := by
  have ha := address_eval (show env "i" = some (.nat 0) from rfl)
  refine retain ok model rfl ?_ ?_ ?_
  · exact List.perm_middle (l₁ := [(0, V.null), (2, V.bool false)]) (l₂ := [])
  · simp only [List.mapM_cons, ha, List.mapM_nil]; rfl
  · exact ⟨1, ha, by decide⟩

/-- The alias is detected by the semantic checker even when the remaining
request is not a natural address. -/
theorem diagnostic :
    ∃ ys u g, ([address], [address, .lit .null], ys, u) ∈
        run lang (Fresh.test lang) [address, address, .lit .null] initial ∧
      Plan.pathOf lang u env ([], g) ∧ g.Perm [(0, .null), (2, .bool false)] ∧
      (outputs ys [address, .lit .null]).mapM (eval lang env) =
        some [.str "MissingCell", .nat 1] := by
  have ok : Reliable lang (Fresh.test lang) := Fresh.sound (Front.Data.good valid wf)
  obtain ⟨ys, u, g, chosen, _, post, perm⟩ := repeated ok (.lit .null)
  have ha := address_eval (show env "i" = some (.nat 0) from rfl)
  obtain ⟨_, _, _, _, n, hn, _, out⟩ :=
    report chosen (by intro e tail h; cases h; exact ⟨1, ha⟩) model post
  cases hn.symm.trans ha
  exact ⟨ys, u, g, chosen, post, perm, out⟩

end Example

end Papers.arxiv_2611_28916.Check.Search
