module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.ReturnExample

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Boundaries

open Core Verify Verify.ReturnExample Synthesis

/-- No specification calls, predicates or implementations are needed. -/
@[expose] def engine : Full.Engine := (noFunctions, fun _ _ => [], opaquePreds, ops)

/-- An explicit store with no resources interprets exactly the state with empty heap. -/
theorem store_iff (u : Store) (σ : State) :
    some (State.mk u empty) = some σ ↔ True ∧ some u = some σ.sto ∧ σ.heap = empty := by
  cases σ
  simp [eq_comm]

/-- Mutation at an absent address with closed, failing RHS (A.2, B.2 and §4.2). -/
@[expose] def write : Cmd := .atom (.mutate (.lit (.nat 0)) divideZero)

/-- A.2 can only miss. Both the miss and the extra error have symbolic models. -/
theorem mutation_outcomes :
    write.pv = [] ∧
    (∀ o z, Run .printed noFunctions write emptyState o z ↔
      o = .miss ∧ z = missingZero "MissingCell") ∧
    (∃ Q, Trace .printed noFunctions write (ground emptyState) .miss Q ∧
      Q.run [] = some (missingZero "MissingCell")) ∧
    (∃ Q, Trace .printed noFunctions write (ground emptyState) .err Q ∧
      Q.run [] = some (put emptyState "err" (evalError divideZero))) := by
  refine ⟨rfl, ?_, ⟨_, .fixed rfl ⟨[], _, rfl⟩, rfl⟩, ⟨_, .extra rfl ⟨[], _, rfl⟩, rfl⟩⟩
  intro o z
  constructor
  · intro run
    cases run with
    | atom h =>
      change some (Outcome.miss, missingZero "MissingCell") = some (o, z) at h
      cases h
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .atom (w := .null) rfl

/-- This UX failure in the appendix completion is independent of folding and err spelling. -/
theorem mutation_ux : ¬ Full.Printed.Theorem3UX engine (.inlineBlock write) := by
  intro sound
  let z := put emptyState "err" (evalError divideZero)
  let s : Sym := ⟨fun _ => some emptyState.sto, [], top⟩
  let t : Sym := ⟨fun _ => some z.sto, [], top⟩
  have step : Full.Printed.Exec engine .ux (.inlineBlock write) s .err t :=
    .block (P := ground emptyState) (fun _ σ => store_iff _ σ)
      (.extra rfl ⟨[], z, rfl⟩) (fun _ σ => store_iff _ σ)
  obtain ⟨σ, h, run⟩ := sound trivial (by intro f q h; cases h) s .err t [] z
    step (by decide) ⟨trivial, rfl, rfl⟩
  have eq : emptyState = σ := Option.some.inj ((store_iff emptyState.sto σ).mpr h)
  subst σ
  exact Outcome.noConfusion ((mutation_outcomes.2.1 _ _).mp run).1

/-- A procedure with one fresh choice and a defined return. -/
@[expose] def choose : Impl := ⟨[], ["x"], .atom (.nondet "x"), .var "x"⟩

/-- Initial local x is null. -/
@[expose] def initial : State :=
  ⟨entry (body .printed noFunctions choose) spec ((seedSub spec).val []), empty⟩

/-- State after choosing v and executing the return assignment. -/
@[expose] def finalState (v : Val) : State := put (put initial "x" v) "ret" v

/-- The fresh symbol is index zero. Only naturals give feasible executions. -/
@[expose] def candidate : Candidate :=
  ⟨.ok, [], ⟨fun e => some (finalState (e[0]?.getD .null)).sto, [],
    fun e => ∃ n, e[0]? = some (.nat n)⟩⟩

/-- The candidate is produced by steps 1–3 with no repair. -/
theorem generated (fix : Repair) (ns : Names) (dom : ns.domain [] = []) :
    choose.wellScoped ∧ synthesise ops (Full.Printed.Exec engine .ux) fix ns
      (blocks (tree (program choose)))
      (body .printed noFunctions choose) spec candidate := by
  let s := (seed (body .printed noFunctions choose) spec).add [] top
  have pc : ∀ e, s.pc e :=
    fun _ => ⟨(by intro x hx; cases hx), trivial, empty, rfl⟩
  have pre : Full.Reads opaquePreds s (ground initial) := by
    intro e σ
    change some initial = some σ ↔ s.pc e ∧ some initial.sto = some σ.sto ∧ σ.heap = empty
    rw [and_iff_right (pc e)]
    exact (store_iff initial.sto σ).trans (and_iff_right trivial)
  let mid : Sym := ⟨fun e => some (put initial "x" (e[0]?.getD .null)).sto, [],
    fun e => ∃ n, e[0]? = some (.nat n)⟩
  have readMid : Full.Reads opaquePreds mid
      ((ground initial).fresh 0 (transfer .printed (.nondet "x") .ok)) := by
    intro e σ
    change e[0]?.bind (transfer .printed (.nondet "x") .ok initial) = some σ ↔
      (∃ n, e[0]? = some (.nat n)) ∧
      some (put initial "x" (e[0]?.getD .null)).sto = some σ.sto ∧ σ.heap = empty
    cases e[0]? with
    | none => simp
    | some v =>
      cases v with
      | nat n =>
        change some (put initial "x" (.nat n)) = some σ ↔ _
        exact (store_iff (put initial "x" (.nat n)).sto σ).trans (by simp)
      | _ => simp [transfer, Atom.step]
  refine ⟨by simp [Impl.wellScoped, choose, Cmd.pv, Atom.pv, Expr.pv],
    s, ⟨[], List.mem_singleton_self _, [], top, .nil, ⟨[], pc []⟩, rfl⟩,
    .next (a := []) (b := []) (t := mid)
      (.base (.block pre (.choice (i := 0) rfl (Nat.le_refl 0)
        ⟨[.nat 0], put initial "x" (.nat 0), rfl⟩) readMid) (.inl rfl))
      (.base (.block readMid (.fixed rfl ⟨[.nat 0], finalState (.nat 0), rfl⟩) ?_) (.inl rfl))
      (Names.apart_empty dom _ _)⟩
  intro e σ
  change (e[0]?.bind (transfer .printed (.nondet "x") .ok initial)).bind
      (fun u => transfer .printed (.assign "ret" (.var "x")) .ok u .null) = some σ ↔
    (∃ n, e[0]? = some (.nat n)) ∧ some (finalState (e[0]?.getD .null)).sto = some σ.sto ∧
      σ.heap = empty
  cases h : e[0]? with
  | none => simp
  | some v =>
    cases v with
    | nat n =>
      change some (finalState (.nat n)) = some σ ↔ _
      exact (store_iff (finalState (.nat n)).sto σ).trans (by simp)
    | _ => simp [transfer, Atom.step]

/-- Both lists support the actual empty anti-frame. Retaining the fresh choice
as an additional free variable suppresses the valid result ret = 1 at valuation [0]. -/
theorem support_gap :
    Supported candidate.anti [] ∧ Supported candidate.anti [0] ∧
    candidate.post opaquePreds spec [] [.nat 0] (finalState (.nat 1)) ∧
    ¬ candidate.post opaquePreds spec [0] [.nat 0] (finalState (.nat 1)) := by
  refine ⟨(by intro e δ a c hc; cases hc), (by intro e δ a c hc; cases hc),
    ⟨[.nat 1], (by intro x hx; cases hx), toAsrt_iff.mpr
      ⟨_, ⟨⟨1, rfl⟩, rfl, rfl⟩, fun _ _ _ h => h⟩⟩, ?_⟩
  rintro ⟨δ, eq, post⟩
  obtain ⟨u, ⟨_, hu, _⟩, obs⟩ := toAsrt_iff.mp post
  have zero : δ[0]? = some (.nat 0) := eq 0 List.mem_cons_self
  change some (finalState (δ[0]?.getD .null)).sto = some u at hu
  rw [zero] at hu
  cases hu
  have bad : some (Val.nat 1) = some (.nat 0) := obs "ret" rfl (.nat 0) rfl
  simp at bad

end Boundaries

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
