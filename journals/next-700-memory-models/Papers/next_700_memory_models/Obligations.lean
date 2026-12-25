module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Client

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {M H : Type} {D : Model M H} {γ : Impl} {Γ : Context} {m : Mode}

/-- OX obligation per command, after restoring the Rocq entry and exit hypotheses.
Lean's expression syntax has no bound indices. Concrete and symbolic outcomes share
a carrier. Equality to the concrete outcome implements the three outcome_srel cases. -/
@[expose] def OX (D : Model M H) (γ : Impl) (Γ : Context) (m : Mode) (c : Cmd) :=
  FrameOX D → m ≠ .ux → Installed D γ Γ → "err" ∉ c.pv →
  ∀ {s a k q b}, Run .artifact D γ s a c k q b →
  ∀ {θ o t}, (∀ l p u, Steps .artifact D Γ m o t c l p u → SAT D u → Allowed l u) →
    StateWF D t → Init t c → Models D θ s a t →
      ∃ p u η, Agree (support D t) θ η ∧ Steps .artifact D Γ m o t c k p u ∧
        StateWF D u ∧ Models D η q b u

/-- UX obligation per command. The two lists for the final store must be
extensionally equal at all names, including those absent from the symbolic store. -/
@[expose] def UX (D : Model M H) (γ : Impl) (Γ : Context) (m : Mode) (c : Cmd) :=
  FrameUX D → m ≠ .ox → Installed D γ Γ →
  ∀ {o t k p u}, Steps .artifact D Γ m o t c k p u → Allowed k u →
    Init t c → "err" ∉ c.pv → Clean t → ∀ {θ q b}, Models D θ q b u →
      ∃ s a q', Models D θ s a t ∧ Run .artifact D γ s a c k q' b ∧ Same q' q

/-- The full claims with the Lean interfaces remain separate propositions. -/
@[expose] def General (D : Model M H) :=
  ActionOX D → ActionUX D → ConsumeResOX D → ConsumeResUX D →
    ProduceResOX D → ProduceResUX D →
    ∀ γ Γ m c, OX D γ Γ m c ∧ UX D γ Γ m c

/-- Both corrected directions for the direct fragment. The underlying proofs
need no context-validity assumption and work even for exact mode. -/
theorem direct {c} (d : Direct c) : OX model γ Γ m c ∧ UX model γ Γ m c := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ r _ o _ _ wf cov h
    exact ox_wf r d cov wf h Γ m o
  · intro _ _ _ _ _ _ _ _ r _ cov res clean _ _ _ h
    exact ux γ r d cov res clean h

/-- All instance laws hold together, including valid nonempty contexts and
the target-variable checks at the concrete review input. -/
theorem instance_checks :
    FrameOX model ∧ FrameUX model ∧ ActionOX model ∧ ActionUX model ∧
    ConsumeResOX model ∧ ConsumeResUX model ∧ ProduceResOX model ∧ ProduceResUX model ∧
    Installed model program contracts ∧ StateWF model Obstructions.start ∧
    Init Obstructions.start Obstructions.cmd ∧ "err" ∉ Obstructions.cmd.pv ∧
    Clean Obstructions.start := by
  have wf : StateWF model Obstructions.start := by
    intro x h
    have e : support model Obstructions.start = [] := by decide
    rw [e] at h; cases h
  exact ⟨frame_ox, frame_ux, action_ox, action_ux, take_ox, take_ux, give_ox, give_ux,
    valid, wf, start_init, by decide, rfl⟩

/-- The guard discarded by the unfiltered read is false even though the
pre-state is satisfiable. Guard-aware verification can consume this same heap. -/
theorem guarded_difference (o : Oracle) :
    SAT unfiltered caller ∧ ¬ SafeConsume unfiltered .ox (loadSpec.pre []) o caller ∧
      SafeConsume model .ox (loadSpec.pre []) o caller := by
  have h : SAT unfiltered caller := by
    refine ⟨fun _ => none, [("y", .null)], allocated,
      assign_model (s := []) (a := []) (e := .lit .null) (by simp [Realizes]) rfl,
      by simp [caller, SatPC], allocated, _, unfiltered.comm (unfiltered.unit _), ?_, rfl⟩
    exact ⟨0, some (.nat 7), FMap.empty, rfl, .live rfl, model.comm (model.unit _), rfl⟩
  exact ⟨h, discarded h, (consume_load (t := caller) o rfl rfl).1⟩

end Papers.next_700_memory_models.Supported
