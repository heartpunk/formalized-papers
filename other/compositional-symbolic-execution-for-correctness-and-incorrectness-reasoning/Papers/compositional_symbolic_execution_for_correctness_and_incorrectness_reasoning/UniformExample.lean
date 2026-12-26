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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Uniform
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.MixedExample

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Uniform.Example

open Core (Impl)
open Synthesis Mixed.Example
open Examples.Call (ops)

/-- Invoke destroy by its specification, with a defined return on the unused success path. -/
@[expose] def wrapper : Impl := ⟨[], ["x"], .call "x" "destroy" [], .lit .null⟩

/-- The caller has no arguments and starts with one null local. -/
@[expose] def initial := Verify.seed (Verify.body .repaired code wrapper) spec

/-- Use the existing matching-plan and production operations. -/
@[expose] def machine : Full.Engine := setup ops

/-- Call through the interface, keeping the implementation opaque. -/
@[expose] def invoke : Full.Command :=
  .call "x" "destroy" spec (fun _ => Verify.seedSub spec) (fun _ => 0)

/-- Annotate the call before appending the return assignment. -/
@[expose] def commands : Tree Full.Command :=
  .seq (.leaf invoke)
    (.leaf (.inlineBlock (.atom (.assign "ret" wrapper.result))))

/-- The precondition is planned, not supplied as a success relation. -/
@[expose] def source : Planner.Atom := .cell (.lit (.nat 0)) (.lit (.nat 7))

/-- The instruction the prototype fragment computes from the source cell. -/
@[expose] def instr := Planner.instruction .glorious [] source

/-- The actual plan is a singleton. -/
theorem selected : Planner.compile .glorious [] [source] = .ok [instr] := rfl

private theorem reads (θ : Sub) (z : Env) :
    chunk θ source.simple z = some (.cell 0 (.live (.nat 7))) := by
  change instr.target.eval _ = _
  rw [← PlanSearch.strict_eq]
  rfl

/-- The exported model used to prevent vacuous validity. -/
@[expose] def result : State :=
  ⟨install "x" .err diagnostic (Verify.entry (Verify.body .repaired code wrapper)
    spec ((Verify.seedSub spec).val [])), dead⟩

/-- A real call, including consumption of the pre-heap and production of the
error post. A single recorded candidate works across the entire environment. -/
theorem generated (fix : Recorded.Fix) (ns : Names) :
    ∃ s t, Produce [spec.pre] (Verify.seedSub spec) initial s ∧
      Recorded.Trace (Full.admitted machine) fix ns commands s .err t [] ∧
      Full.Printed.Exec machine .ux invoke s .err t ∧
      t.holds opaquePreds [diagnostic] result ∧
      (Recorded.candidate .err [] t).post opaquePreds spec [] [] result ∧
      ∀ γ, Mixed.Environment .repaired γ opaquePreds specifications →
        Internal opaquePreds .repaired γ wrapper spec (Recorded.candidate .err [] t) [] := by
  let θ := Verify.seedSub spec
  let x := chunk θ source.simple
  let p : PC := fun e => (∃ v, x e = some v ∧ v ≠ .pure) ∧ True
  let s := initial.add [x] p
  let u := Full.cut s (Full.setup machine "destroy" spec) true
  let z := [diagnostic]
  have hp : s.pc z := by
    refine ⟨(by intro n hn; cases hn), ⟨⟨_, reads θ z, by decide⟩, True.intro⟩, live, ?_⟩
    change models opaquePreds z [x] live
    rw [models_one, show x z = _ from reads θ z]
    rfl
  have start : Produce [spec.pre] θ initial s :=
    ⟨_, List.mem_cons_self, [x], p, .spatial source.simple .nil, ⟨z, hp⟩, rfl⟩
  have wf : s.wf := (produce_sound (d := opaquePreds) start (seed_wf _ _)).2.1
  have pass : u.pc z := ⟨hp, _, rfl, rfl⟩
  have ok : u.wf := ⟨⟨z, pass⟩, fun e h => wf.2 e h.1⟩
  have sub : θ.wf u.pc := by intro _ _ n hn; cases hn
  have laws : Contract ops opaquePreds .ux spec θ u 0 := by
    refine ⟨⟨?_, by intro h; contradiction⟩, ?_⟩
    · rintro _ _ ⟨_, perm, plan, run⟩
      exact consume_sound perm plan ok sub run
    · rintro _ _ ⟨_, perm, plan, run⟩ _ _ _ _
      exact theorem6_produce (consume_sound (d := opaquePreds) perm plan ok sub run).2.1
  let ρ := instr.learn θ x
  let guard := fun e => u.pc e ∧ CSE.ready instr θ e
  let t : Sym := ⟨u.sto, [], fun e => branch instr θ guard x e ∧ checkOut instr θ x e⟩
  have chosen : t.pc z :=
    ⟨⟨⟨pass, .cell 0, rfl⟩, _, reads θ z, rfl⟩, (reads ρ z).trans (reads θ z).symm⟩
  have consumed : ops.cons .ux spec.pre θ u ρ t :=
    ⟨[instr], (Planner.compiled selected).2.2, (Planner.compiled selected).2.1,
      .next (.matched (.ux ⟨_, chosen.1.1⟩) (.spatial (List.Perm.refl _))
        ⟨_, chosen.1⟩ (.ux ⟨_, chosen⟩)) .done⟩
  let sto := Verify.entry (Verify.body .repaired code wrapper) spec (θ.val z)
  have ht : t.holds opaquePreds z ⟨sto, empty⟩ := ⟨chosen, rfl, rfl⟩
  have ens := (post (ρ.val z) .err diagnostic dead).mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨ws, len, model⟩ := ens
  have nil : ws = [] := List.eq_nil_of_length_eq_zero len
  subst ws
  have out : anyOf opaquePreds ((freshSub spec .err ρ 0).val z) (spec.post .err) dead := model
  obtain ⟨r, π, prod, _, _, holds⟩ := produce_complete ht out (left_unit dead)
  let last := finish spec "x" .err 0 (t.add r π)
  have viaSpec : Invoke ops .ux spec "x" θ u 0 .err last :=
    .make (.inr rfl) (Nat.le_refl 0) consumed prod
  have step : Full.admitted machine invoke s .err last :=
    ⟨wf, .call List.mem_cons_self
      ⟨(by intro a h; cases h), (by intro e a he ha b h; cases h)⟩ laws
      (by intro h; contradiction),
      .call List.mem_cons_self viaSpec⟩
  have run : Recorded.Trace (Full.admitted machine) fix ns commands s .err last [] :=
    .stop (.base step (.inr rfl)) (by decide)
  have done := synthesis_all (E := machine) (q := spec) (f := wrapper)
    (environment .repaired) rfl (tree := commands) rfl ⟨List.mem_cons_self, trivial⟩ start run
  have concrete : last.holds opaquePreds z result := ⟨⟨holds.1, by decide⟩, rfl, holds.2.2⟩
  refine ⟨s, last, start, run, .call List.mem_cons_self viaSpec, concrete, ?_, ?_⟩
  · exact ⟨z, (by intro i hi; cases hi), toAsrt_iff.mpr
      ⟨result.sto, concrete, fun _ _ _ h => h⟩⟩
  · intro γ env
    exact (done.2 γ env).2 (fun _ _ _ _ _ _ => ⟨.null, rfl⟩)

/-- The D.1 environment is valid and the very same Figure 5 error result
has no preimage under A.2. The earlier printed theorem assumes the stronger
framed premise, which fails in this environment. -/
theorem printed_gap :
    Mixed.Environment .printed code opaquePreds specifications ∧
    Full.Printed.ExactFolds opaquePreds invoke ∧
    ∃ s t, s.wf ∧ Full.Printed.Exec machine .ux invoke s .err t ∧
      t.holds opaquePreds [diagnostic] result ∧
      ¬∃ σ, s.holds opaquePreds [diagnostic] σ ∧
        Full.Printed.concrete machine invoke σ .err result := by
  obtain ⟨s, t, prod, _, step, model, _⟩ :=
    generated (fun _ => none) ⟨fun _ => [], fun _ => []⟩
  obtain ⟨_, wf, _, r, split, sound⟩ := produce_sound (d := opaquePreds) prod (seed_wf _ _)
  refine ⟨environment _, trivial, s, t, wf, step, model, ?_⟩
  rintro ⟨⟨u, h⟩, ⟨pc, _, hm⟩, run⟩
  change s.res = r at split
  rw [split] at hm
  obtain ⟨l, hl, hp⟩ := sound _ h pc hm
  obtain rfl := List.mem_singleton.mp hl
  obtain rfl := (pre ..).mp hp
  have mismatch : dead = live := congrArg State.heap (printed.mp run).2
  have cell := congrFun mismatch 0
  contradiction

end Uniform.Example
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
