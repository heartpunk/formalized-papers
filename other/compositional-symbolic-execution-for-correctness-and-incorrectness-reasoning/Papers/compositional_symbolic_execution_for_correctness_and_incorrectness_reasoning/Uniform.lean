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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Mixed
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Recorded

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Uniform

open Core Full

/-- Inline blocks can execute arbitrary control flow without opening callees. -/
@[expose] def closed : Cmd → Prop
  | .atom _ => True
  | .seq a b | .branch _ a b => closed a ∧ closed b
  | .call .. => False

/-- Require a UX specification at each call, including a failing argument
evaluation. Every other operation, including folds, remains available. -/
@[expose] def modular (Γ : CSE.Context) : Command → Prop
  | .inlineBlock a => closed a
  | .seq a b | .branch _ a b => modular Γ a ∧ modular Γ b
  | .call _ name q _ _ => q ∈ Γ name .ux
  | _ => True

/-- Check the source annotations, independently of path feasibility. -/
@[expose] def modularTree (Γ : CSE.Context) : Tree Command → Prop
  | .leaf c => modular Γ c
  | .seq a b => modularTree Γ a ∧ modularTree Γ b

/-- Change only the implementation context. -/
abbrev replace (E : Engine) (γ : Core.Context) : Engine := (γ, E.Γ, E.d, E.ops)

private theorem trace {γ δ : Core.Context} {c : Cmd} {P Q : Path} {o : Outcome}
    (h : Core.Trace .repaired γ c P o Q) (hc : closed c) :
    Core.Trace .repaired δ c P o Q := by
  induction h with
  | fixed a b => exact .fixed a b
  | choice a b c => exact .choice a b c
  | extra hp => contradiction
  | next _ _ ih jh => exact .next (ih hc.1) (jh hc.2)
  | stop bad _ ih => exact .stop bad (ih hc.1)
  | @branch _ _ _ _ _ v _ _ ih =>
    apply Core.Trace.branch (v := v)
    apply ih
    cases v
    · exact hc.2
    · exact hc.1
  | badTest sat => exact .badTest sat
  | badCall | call => exact False.elim hc

variable {E : Engine} {γ : Core.Context} {c : Command} {s t : Sym} {o : Outcome}

private theorem sameSetup (old : Mixed.Environment .repaired E.γ E.d E.Γ)
    (new : Mixed.Environment .repaired γ E.d E.Γ) {f : String} {q : Spec}
    (mem : q ∈ E.Γ f .ux) : setup E f q = setup (replace E γ) f q := by
  obtain ⟨g, hg, lg, _⟩ := old.2 _ _ _ mem
  obtain ⟨d, hd, ld, _⟩ := new.2 _ _ _ mem
  funext u
  change (enter E.γ f _ ⟨u, empty⟩).map (fun _ => true) =
    (enter γ f (q.args.map Prod.snd) ⟨u, empty⟩).map (fun _ => true)
  cases hv : arguments u (q.args.map Prod.snd) <;> simp [enter, hg, hd, lg, ld, hv, Except.map]

/-- Symbolic executions are invariant under changing implementations with
the same specification interface. Setup errors and aborts are included. -/
theorem exec (old : Mixed.Environment .repaired E.γ E.d E.Γ)
    (new : Mixed.Environment .repaired γ E.d E.Γ)
    (h : Exec E .ux c s o t) (hc : modular E.Γ c) :
    Exec (replace E γ) .ux c s o t := by
  induction h with
  | block pre run post => exact .block pre (trace run hc) post
  | read split read => exact .read split read
  | call mem invoke =>
    rw [sameSetup old new mem] at invoke
    exact .call mem invoke
  | callAbort mem bad =>
    rw [sameSetup old new mem] at bad
    exact .callAbort mem bad
  | @callErr y f q θ n s hs =>
    have same := sameSetup (E := E) old new (show q ∈ E.Γ f .ux from hc)
    rw [same] at hs ⊢
    exact .callErr hs
  | fold h => exact .fold h
  | foldAbort h => exact .foldAbort h
  | unfoldPred h => exact .unfoldPred h
  | unfoldAbort h => exact .unfoldAbort h
  | next _ _ ih jh => exact .next (ih hc.1) (jh hc.2)
  | stop _ bad ih => exact .stop (ih hc.1) bad
  | @branch _ _ _ _ _ _ v sat _ ih =>
    apply ExecWith.branch sat
    apply ih
    cases v
    · exact hc.2
    · exact hc.1
  | badTest sat => exact .badTest sat

/-- Transport readiness as well. Sequencing uses execution invariance in
the reverse direction, so no new readiness assumption is imposed. -/
theorem ready (old : Mixed.Environment .repaired E.γ E.d E.Γ)
    (new : Mixed.Environment .repaired γ E.d E.Γ)
    (h : Ready E .ux c s) (hc : modular E.Γ c) : Ready (replace E γ) .ux c s := by
  induction h with
  | block => exact .block (by intro eq; contradiction)
  | read split exposed => exact .read split exposed
  | call mem args laws _ =>
    rw [sameSetup old new mem] at args laws
    exact .call mem args laws (by intro eq; contradiction)
  | fold introD laws strict modelsIn => exact .fold introD laws strict modelsIn
  | unfoldPred introD laws _ _ =>
    exact .unfoldPred introD laws (by intro eq; contradiction) (by intro eq; contradiction)
  | seq _ _ ih jh =>
    refine .seq (ih hc.1) ?_
    intro u run
    exact jh u (exec (E := replace E γ) (γ := E.γ) new old run hc.1) hc.2
  | branch _ ih =>
    apply Ready.branch
    intro v sat
    apply ih v sat
    cases v
    · exact hc.2
    · exact hc.1

open Synthesis Recorded

/-- Every retry and sequence has the identical result and recorded syntax.
The repair, operations and predicate interpretations are fixed. -/
theorem recorded {fix : Fix} {ns : Names} {tree : Tree Command} {anti : List Planner.Atom}
    (old : Mixed.Environment .repaired E.γ E.d E.Γ)
    (new : Mixed.Environment .repaired γ E.d E.Γ)
    (h : Recorded.Trace (admitted E) fix ns tree s o t anti) (hc : modularTree E.Γ tree) :
    Recorded.Trace (admitted (replace E γ)) fix ns tree s o t anti := by
  induction h with
  | base run done =>
    exact .base ⟨run.1, ready old new run.2.1 hc, exec old new run.2.2 hc⟩ done
  | retry run err repair _ ih =>
    exact .retry ⟨run.1, ready old new run.2.1 hc, exec old new run.2.2 hc⟩ err repair (ih hc)
  | stop _ bad ih => exact .stop (ih hc.1) bad
  | next _ _ apart ih jh => exact .next (ih hc.1) (jh hc.2) apart

/-- §8.3 for one fixed emitted candidate across *all* compatible
implementations, with specification calls rather than inlining of dependencies.
The defined-return premise applies only to transfer to the body. -/
theorem synthesis_all {fix : Fix} {ns : Names} {tree : Tree Command} {anti : List Planner.Atom}
    {f : Impl} {q : Spec} (old : Mixed.Environment .repaired E.γ E.d E.Γ)
    (production : E.ops.prod = Produce) (source : plain tree = program f)
    (hc : modularTree E.Γ tree)
    (init : E.ops.prod [q.pre] (Verify.seedSub q) (Verify.seed (Verify.body .repaired E.γ f) q) s)
    (generated : Recorded.Trace (admitted E) fix ns tree s o t anti) :
    let g := candidate o anti t
    final o ∧ ∀ δ, Mixed.Environment .repaired δ E.d E.Γ →
      g.valid E.d q (Verify.body .repaired δ f) (vars anti) ∧
      (Safe E.d .repaired δ f q g → Internal E.d .repaired δ f q g (vars anti)) := by
  refine ⟨generated.forget.terminal, ?_⟩
  intro δ new
  exact (Recorded.synthesis (E := replace E δ) (q := q)
    (Mixed.engine (E := replace E δ) new .ux) production source init
    (recorded old new generated hc)).2

end Uniform
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
