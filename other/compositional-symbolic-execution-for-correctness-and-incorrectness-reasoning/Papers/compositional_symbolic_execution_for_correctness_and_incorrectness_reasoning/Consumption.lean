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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Matching

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- Consume in the planner's chosen order, with learned variables in scope in the tail. -/
inductive Consume (m : Mode) : List Instr → Sub → Sym → Sub → Sym → Prop where
  | done {θ s} : Consume m [] θ s θ s
  | next {i l θ s η u ρ t} (first : Step m i θ s η u) (tail : Consume m l η u ρ t) :
      Consume m (i :: l) θ s ρ t

/-- An OX abort can be reached at any stage, including after a successful prefix. -/
inductive Abort : List Instr → Sub → Sym → Prop where
  | here {i l θ s} (err : Fault i θ s) : Abort (i :: l) θ s
  | later {i l θ s η u} (first : Step .ox i θ s η u) (err : Abort l η u) :
      Abort (i :: l) θ s

/-- The simple assertions in a matching plan. -/
@[expose] def targets (l : List Instr) : List Simple := l.map Instr.target

variable {d : Preds} {m : Mode} {θ ρ : Sub} {s t : Sym}
  {l : List Instr} {q : List Simple} {e : Env}

/-- OX coverage on valuations before choosing a concrete frame. -/
theorem path_coverage (h : ¬Abort l θ s) (hp : s.pc e) :
    ∃ ρ t, Consume .ox l θ s ρ t ∧ t.pc e := by
  induction l generalizing θ s with
  | nil => exact ⟨_, _, .done, hp⟩
  | cons i l ih =>
    obtain ⟨η, u, hr, hu⟩ := step_coverage (fun hf => h (.here hf)) hp
    obtain ⟨ρ, t, ht, hv⟩ := ih (fun hf => h (.later hr hf)) hu
    exact ⟨_, _, .next hr ht, hv⟩

/-- The full successful-consumption invariant. Equality of denotations implies both
soundness and UX completeness of the chosen resource. -/
theorem consume_invariant (pl : planned θ.dom l) (hs : s.wf) (hw : θ.wf s.pc)
    (run : Consume m l θ s ρ t) :
    t.sto = s.sto ∧ t.wf ∧ ρ.wf t.pc ∧ (∀ z, t.pc z → s.pc z) ∧
    θ.le ρ ∧ (∀ x ∈ targets l, ρ.covers x.vars) ∧
    ∃ a, s.res.Perm (a ++ t.res) ∧
      ∀ z, t.pc z → models d z a = allOf d (ρ.val z) (targets l) := by
  induction run with
  | done =>
    exact ⟨rfl, hs, hw, fun _ h => h, Sub.refl _, by simp [targets],
      [], List.Perm.refl _, fun _ _ => rfl⟩
  | @next i l θ s η u ρ t first _ ih =>
    obtain ⟨sto, wu, we, inc, le, cov, pt, a, split, ma⟩ :=
      step_sound (d := d) pl hs hw first
    obtain ⟨sto', wt, wr, inc', le', cov', b, split', mb⟩ := ih pt wu we
    refine ⟨sto'.trans sto, wt, wr, fun z h => inc z (inc' z h), Sub.trans le le',
      ?_, a ++ b, ?_, ?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | ht
      · exact fun y hy => (le' y (cov y hy)).1
      · exact cov' q ht
    · rw [List.append_assoc]
      exact split.trans (split'.append_left a)
    · intro z h
      rw [models_append, ma z (inc' z h), mb z h]
      change star (interp d (η.val z) i.target) _ =
        star (interp d (ρ.val z) i.target) (allOf d (ρ.val z) (targets l))
      rw [interp, interp, Sub.stable le' cov z]

/-- Figure 4's successful consume obligations, including the UX side condition. -/
@[expose] def Removed (d : Preds) (m : Mode) (q : List Simple)
    (θ : Sub) (s : Sym) (ρ : Sub) (t : Sym) : Prop :=
  t.sto = s.sto ∧ t.wf ∧ ρ.wf t.pc ∧ (∀ z, t.pc z → s.pc z) ∧
  θ.le ρ ∧ (∀ x ∈ q, ρ.covers x.vars) ∧
  ∃ a, s.res.Perm (a ++ t.res) ∧
    (∀ z h, t.pc z → models d z a h → allOf d (ρ.val z) q h) ∧
    (m = .ux → ∀ z h, t.pc z → allOf d (ρ.val z) q h →
      models d z a h ∧ ∀ σ k, t.holds d z σ → Join σ.heap h k → s.holds d z ⟨σ.sto, k⟩)

/-- The interface also requires coverage in OX when no branch aborts. -/
@[expose] def ConsumptionContract (d : Preds) (m : Mode) (q : List Simple)
    (θ : Sub) (s : Sym) (run : Sub → Sym → Prop) (abort : Prop) : Prop :=
  (∀ ρ t, run ρ t → Removed d m q θ s ρ t) ∧
  (m = .ox → ¬abort → ∀ z σ, s.holds d z σ →
    ∃ ρ t σf, run ρ t ∧ t.holds d z σf)

/-- Decompose the model of the input heap using the selected resource split.
No already chosen model of the frame is assumed to be compatible with the input. -/
theorem Removed.decompose {σ : State} (rem : Removed d m q θ s ρ t) (hp : t.pc e)
    (hs : s.holds d e σ) :
    ∃ h f, Join h f σ.heap ∧ allOf d (ρ.val e) q h ∧ t.holds d e ⟨σ.sto, f⟩ := by
  obtain ⟨sto, _, _, _, _, _, a, split, ma, _⟩ := rem
  obtain ⟨_, eq, mh⟩ := hs
  rw [models_perm _ _ split, models_append] at mh
  obtain ⟨h, f, j, ha, hf⟩ := mh
  exact ⟨h, f, j, ma _ _ hp ha, hp, sto ▸ eq, hf⟩

/-- Properties 1 through 4 and 6 for any successful run. The planner may permute the
assertions arbitrarily, subject to the static coverage and freshness requirements. -/
theorem consume_sound (order : q.Perm (targets l)) (pl : planned θ.dom l)
    (hs : s.wf) (hw : θ.wf s.pc) (run : Consume m l θ s ρ t) :
    Removed d m q θ s ρ t := by
  obtain ⟨sto, wt, wr, inc, le, cov, a, split, ma⟩ :=
    consume_invariant (d := d) pl hs hw run
  have eq : ∀ z, t.pc z → models d z a = allOf d (ρ.val z) q :=
    fun z h => (ma z h).trans (sep_perm _ order).symm
  refine ⟨sto, wt, wr, inc, le, fun x hx => cov x (order.mem_iff.mp hx),
    a, split, fun z h hp hh => ?_, ?_⟩
  · rw [← eq _ hp]
    exact hh
  · intro _ z h hp hh
    rw [← eq _ hp] at hh
    refine ⟨hh, ?_⟩
    intro σ k ht j
    refine ⟨inc _ hp, sto ▸ ht.2.1, ?_⟩
    rw [models_perm _ _ split, models_append]
    exact ⟨_, _, j.symm, hh, ht.2.2⟩

/-- Theorem 6, consumption half. Property 5 chooses a branch and then takes a compatible
frame from the input model, so predicates need not be strictly exact here. -/
theorem theorem6_consume (order : q.Perm (targets l)) (pl : planned θ.dom l)
    (hs : s.wf) (hw : θ.wf s.pc) :
    ConsumptionContract d m q θ s (Consume m l θ s) (Abort l θ s) := by
  refine ⟨fun _ _ => consume_sound order pl hs hw, ?_⟩
  rintro rfl hn z σ h
  obtain ⟨ρ, t, run, hp⟩ := path_coverage hn h.1
  have rem := consume_sound (d := d) order pl hs hw run
  obtain ⟨_, f, _, _, hf⟩ := rem.decompose hp h
  exact ⟨ρ, t, ⟨σ.sto, f⟩, run, hf⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
