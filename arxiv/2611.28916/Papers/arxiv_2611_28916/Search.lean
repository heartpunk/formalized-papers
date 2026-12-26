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

public import Papers.arxiv_2611_28916.SelectCell

public section

namespace Papers.arxiv_2611_28916.Check.Search

open Enc SelectCell

/-! ## Iteration of live-cell matching with the residual heap in arbitrary order

Keep the implicit constraints of each previous heap before deleting a cell.
Otherwise a satisfying residual would not necessarily determine a legal input.
The plan supplies the requested addresses. Search infers the outputs, one
symbolic value per request. No preselected permutation or fuel is supplied.
-/

/-- Retain both the hit equation and the implicit constraints before deletion. -/
@[expose] def branch (s : Plan.View) (a b : Expr) (r : Cells) : Plan.View :=
  Plan.assumePure (.bin .and (hit a b) (heapPC s.mem)) { s with mem := r }

/-- All successful branch candidates. Unsatisfiable guards are left to the checker. -/
@[expose] def plans : List Expr → Plan.View → List (List Expr × Plan.View)
  | [], s => [([], s)]
  | a :: as, s => (choices s.mem).flatMap fun (b, x, r) =>
      (plans as (branch s a b r)).map fun (vs, t) => (x :: vs, t)

/-- Address and output channels refer to exactly the same sequence of cells. -/
@[expose] def readsAt (D : Decl) (θ : Env) (as vs : List Expr) (m : Heap) : Prop :=
  as.mapM (eval D θ) = some (m.map fun p => V.nat p.1) ∧
    vs.mapM (eval D θ) = some (m.map Prod.snd)

variable {D : Decl} {θ : Env} {s t : Plan.View} {a b x : Expr} {r : Cells}
  {store : List (String × V)} {μ f taken : Heap} {as vs : List Expr}

/-- Invert one successful branch using the old constraints and the actual
enumerated deletion. The input demand need not have been statically typed. -/
theorem restore (pick : (b, x, r) ∈ choices s.mem)
    (post : Plan.pathOf D (branch s a b r) θ (store, f)) :
    ∃ n w m, eval D θ a = some (.nat n) ∧ eval D θ x = some w ∧
      Plan.pathOf D s θ (store, m) ∧ Fresh.split [(n, w)] f m := by
  obtain ⟨guard, frame⟩ := Plan.pure_iff.mp post
  obtain ⟨eq, old⟩ := conjunction.mp guard
  obtain ⟨m, mem⟩ := (heapPC_iff _).mp old
  obtain ⟨l, h, e, _⟩ := choice_iff.mp pick
  have inHeap : (b, x) ∈ s.mem := List.mem_iff_append.mpr ⟨l, h, e⟩
  have ok := (mem.condition.2 _ (List.mem_map_of_mem inHeap)).1
  obtain ⟨_, hb, ty⟩ := ok
  cases ty with
  | @nat n =>
    have ha := (Plan.equal_values eq).trans hb
    obtain ⟨v, g, hv, hg, join⟩ := remove mem pick ha eq
    obtain ⟨hl, ht, pc, st, hf⟩ := Plan.path_iff.mp frame
    have same : f = g := Option.some.inj ((Replay.cells_read hf).symm.trans
      (Replay.cells_read hg))
    exact ⟨n, v, m, ha, hv, Plan.path_iff.mpr ⟨hl, ht, pc, st, mem⟩, same.symm ▸ join⟩

/-- Soundness for every length, with all returned outputs and a disjoint frame. -/
theorem sound (plan : (vs, t) ∈ plans as s) (post : Plan.pathOf D t θ (store, f)) :
    ∃ cells m, readsAt D θ as vs cells ∧ Plan.pathOf D s θ (store, m) ∧
      Fresh.split cells f m := by
  induction as generalizing s vs with
  | nil =>
    cases List.mem_singleton.mp plan
    exact ⟨[], f, ⟨rfl, rfl⟩, post, List.Perm.refl _, by simp⟩
  | cons a as ih =>
    rw [plans, List.mem_flatMap] at plan
    obtain ⟨⟨b, x, r⟩, pick, out⟩ := plan
    obtain ⟨⟨ys, u⟩, tail, e⟩ := List.mem_map.mp out
    cases e
    obtain ⟨cells, mid, ⟨ads, vals⟩, hm, perm, dis⟩ := ih tail
    obtain ⟨n, w, m, ha, hx, pre, first, sep⟩ := restore pick hm
    refine ⟨(n, w) :: cells, m, ⟨?_, ?_⟩, pre, first.trans (perm.cons (n, w)), ?_⟩
    · simp only [List.mapM_cons, ha, ads, List.map_cons]; rfl
    · simp only [List.mapM_cons, hx, vals, List.map_cons]; rfl
    · intro i hi hf
      rcases List.mem_cons.mp hi with rfl | rest
      · apply sep _ List.mem_cons_self
        apply (perm.map Prod.fst).mem_iff.mpr
        rw [List.map_append]
        exact List.mem_append.mpr (.inr hf)
      · exact dis i rest hf

/-- Conversely any decomposition of the represented heap selects an actual
branch, up to the unobservable order of the residual enumeration. -/
theorem complete (model : Plan.pathOf D s θ (store, μ)) (split : μ.Perm (taken ++ f))
    (input : as.mapM (eval D θ) = some (taken.map fun p => V.nat p.1)) :
    ∃ ys u g, (ys, u) ∈ plans as s ∧ readsAt D θ as ys taken ∧
      Plan.pathOf D u θ (store, g) ∧ g.Perm f := by
  induction as generalizing s μ taken with
  | nil =>
    cases taken with
    | nil => exact ⟨[], s, μ, List.mem_singleton_self _, ⟨rfl, rfl⟩, model, split⟩
    | cons => simp at input
  | cons a as ih =>
    rw [List.mapM_cons] at input
    cases ha : eval D θ a with
    | none => simp [ha] at input
    | some addr =>
      cases ht : as.mapM (eval D θ) with
      | none => simp [ha, ht] at input
      | some ns =>
        cases taken with
        | nil => simp [ha, ht] at input
        | cons cell cells =>
          obtain ⟨n, w⟩ := cell
          simp [ha, ht] at input
          obtain ⟨rfl, rfl⟩ := input
          have here : (n, w) ∈ μ := split.mem_iff.mpr List.mem_cons_self
          obtain ⟨hl, ht', pc, st, mem⟩ := Plan.path_iff.mp model
          obtain ⟨b, x, r, pick, eq, hx⟩ := find mem ha here
          obtain ⟨val, mid, hv, hm, perm, _⟩ := remove mem pick ha eq
          cases hv.symm.trans hx
          have step : Plan.pathOf D (branch s a b r) θ (store, mid) :=
            Plan.pure_iff.mpr ⟨conjunction.mpr ⟨eq, (heapPC_iff _).mpr ⟨_, mem⟩⟩,
              Plan.path_iff.mpr ⟨hl, ht', pc, st, hm⟩⟩
          have tail : mid.Perm (cells ++ f) := (perm.symm.trans split).cons_inv
          obtain ⟨ys, u, g, chosen, read, frame, left⟩ := ih step tail ht
          refine ⟨x :: ys, u, g, ?_, ⟨?_, ?_⟩, frame, left⟩
          · rw [plans, List.mem_flatMap]
            exact ⟨(b, x, r), pick, List.mem_map.mpr ⟨(ys, u), chosen, rfl⟩⟩
          · simp only [List.mapM_cons, ha, ht, List.map_cons]; rfl
          · simp only [List.mapM_cons, hx, read.2, List.map_cons]; rfl

/-- OX exploration keeps SAT and UNKNOWN branches, as in the pruning rule. -/
@[expose] noncomputable def explore (D : Decl) (check : Checker) (as : List Expr) (s : Plan.View) :=
  (plans as s).filter fun p => stateSat check (linear D) .ox p.2 != .unsat

/-- UX extraction accepts only positive results of the actual full-state check. -/
@[expose] noncomputable def witnesses (D : Decl) (check : Checker)
    (as : List Expr) (s : Plan.View) :=
  (plans as s).filter fun p => stateSat check (linear D) .ux p.2 == .sat

/-- The OX checker retains a branch for every concrete choice of requested
cells and disjoint remainder. This also covers the final empty heap. -/
theorem covered {check : Checker} (ok : Reliable D check)
    (model : Plan.pathOf D s θ (store, μ)) (split : μ.Perm (taken ++ f))
    (input : as.mapM (eval D θ) = some (taken.map fun p => V.nat p.1)) :
    ∃ ys u g, (ys, u) ∈ explore D check as s ∧ readsAt D θ as ys taken ∧
      Plan.pathOf D u θ (store, g) ∧ g.Perm f := by
  obtain ⟨ys, u, g, plan, read, frame, perm⟩ := complete model split input
  refine ⟨ys, u, g, List.mem_filter.mpr ⟨plan, ?_⟩, read, frame, perm⟩
  exact bne_iff_ne.mpr (state_ox ok (linear_support D).1 ⟨_, _, frame⟩)

/-- A concrete prefix can be followed by a failed request, including
an alias of an address already consumed. The abort survives OX pruning. -/
theorem blocked {check : Checker} {n : Nat} (ok : Reliable D check)
    (model : Plan.pathOf D s θ (store, μ)) (split : μ.Perm (taken ++ f))
    (input : as.mapM (eval D θ) = some (taken.map fun p => V.nat p.1))
    (addr : eval D θ a = some (.nat n)) (missing : n ∉ f.map Prod.fst) :
    ∃ ys u g, (ys, u) ∈ explore D check as s ∧ readsAt D θ as ys taken ∧ g.Perm f ∧
      let failed := Plan.assumePure (miss a u.mem).1 u
      Plan.pathOf D failed θ (store, g) ∧ stateSat check (linear D) .ox failed ≠ .unsat := by
  obtain ⟨ys, u, g, plan, read, frame, perm⟩ := covered ok model split input
  exact ⟨ys, u, g, plan, read, perm,
    (SelectCell.query ok frame addr).2 (fun h => missing ((perm.map Prod.fst).mem_iff.mp h))⟩

/-- Every returned UX candidate came from a sorted, satisfiable packet.
Each solution decodes to the original heap, inferred outputs and disjoint
residual at the same store and assignment. The inputs need no chosen split. -/
theorem generated {R : Type} {B : SMT.Reals R} {F : String → SMT.Definition}
    {solve : Query → Answer}
    (v : Front.Data.Valid (Source.source D F)) (wf : Front.Data.WellFormed (Source.source D F))
    (ar : Source.Arity D F) (ty : SMT.ConsistentDefinitions (Front.Data.backend v) F)
    (solver : Compliant (Query.sorted (Front.Data.backend v))
      (WithEquations B (Front.Data.backend v) F) solve)
    (chosen : (vs, t) ∈ witnesses (Front.Data.backend v)
      (checkSat (Front.Data.backend v) solve) as s) :
    let d := Front.Data.backend v
    ∃ q, translate d t.types (formula (linear d) t) = some q ∧ q.sorted d ∧
      solve q = .sat ∧ (∃ A gs, Replay.Solution B d F q A gs) ∧
      ∀ A gs, Replay.Solution B d F q A gs →
        let θ := Replay.read (Replay.target B d q gs)
        ∃ st g cells m, Replay.materialize d θ t = some (st, g) ∧ readsAt d θ as vs cells ∧
          Plan.pathOf d s θ (st, m) ∧ Fresh.split cells g m := by
  obtain ⟨plan, pos⟩ := List.mem_filter.mp chosen
  have good := Front.Data.good v wf
  have reliable := with_equations good (Source.denotes v ar) ty (Source.wellFounded v ar) solver
  obtain ⟨nil, _, q, sent, sorted, yes⟩ :=
    Replay.issued (state := t) good reliable (eq_of_beq pos)
  refine ⟨q, sent, sorted, yes, solver.yes sorted yes, ?_⟩
  intro A gs solution
  obtain ⟨ht, hl, _, holds⟩ := Replay.expression v wf ar sent solution
  obtain ⟨⟨st, g⟩, result, post⟩ := Replay.state_model (own := Fresh.own) (join := Fresh.split)
    nil ht hl holds
  obtain ⟨cells, m, values, model, split⟩ := sound plan post
  exact ⟨st, g, cells, m, result, values, model, split⟩

end Papers.arxiv_2611_28916.Check.Search
