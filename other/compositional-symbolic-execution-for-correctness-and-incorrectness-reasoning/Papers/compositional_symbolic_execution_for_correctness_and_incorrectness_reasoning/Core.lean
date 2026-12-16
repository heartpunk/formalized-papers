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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Trace

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

variable {γ : Context} {c : Cmd} {o : Outcome} {s t : State} {P Q : Path} {ε : Env}

/-- OX simulation of individual concrete derivations. A fresh valuation extends the given
valuation, including bindings beyond the support of the input path. -/
theorem ox_simulation (h : Run .repaired γ c s o t) (hm : P.run ε = some s) :
    ∃ Q δ, Extends ε δ ∧ Trace .repaired γ c P o Q ∧ Q.run δ = some t := by
  induction h generalizing P ε with
  | @atom a s t w o step =>
    cases hc : a.chooses with
    | false =>
      have h : (P.lift fun s => transfer .repaired a o s .null).run ε = some t :=
        Path.lift_iff.mpr ⟨s, hm, transfer_iff.mpr ((Atom.constant hc _ _ w).trans step)⟩
      exact ⟨_, ε, .refl ε, .fixed hc ⟨ε, t, h⟩, h⟩
    | true =>
      obtain ⟨i, δ, hi, he, hv⟩ := choose_fresh P ε w
      have h : (P.fresh i (transfer .repaired a o)).run δ = some t :=
        Path.fresh_iff.mpr ⟨s, w, P.stable he hm, hv, transfer_iff.mpr step⟩
      exact ⟨_, δ, he, .choice hc hi ⟨δ, t, h⟩, h⟩
  | next _ _ ih ik =>
    obtain ⟨R, η, he, ha, hr⟩ := ih hm
    obtain ⟨S, δ, hf, hb, hs⟩ := ik hr
    exact ⟨S, δ, he.trans hf, .next ha hb, hs⟩
  | stop hne _ ih =>
    obtain ⟨R, δ, he, ha, hr⟩ := ih hm
    exact ⟨R, δ, he, .stop hne ha, hr⟩
  | @branch a b e s t o v testOK _ ih =>
    have hg : (P.lift fun s => arm v s (test e s)).run ε = some s :=
      Path.lift_iff.mpr ⟨s, hm, arm_iff.mpr ⟨testOK, rfl⟩⟩
    obtain ⟨R, δ, he, ha, hr⟩ := ih hg
    exact ⟨R, δ, he, .branch ha, hr⟩
  | @badTest a b e s v he =>
    have h : (P.lift fun s => diagnostic s (test e s)).run ε = some (put s "err" v) :=
      Path.lift_iff.mpr ⟨s, hm, diagnostic_iff.mpr ⟨v, he, rfl⟩⟩
    exact ⟨_, ε, .refl ε, .badTest ⟨ε, _, h⟩, h⟩
  | @badCall x f args s v he =>
    have h : (P.lift (setupError .repaired γ f args)).run ε = some (put s "err" v) :=
      Path.lift_iff.mpr ⟨s, hm, diagnostic_iff.mpr ⟨v, he, rfl⟩⟩
    exact ⟨_, ε, .refl ε, .badCall ⟨ε, _, h⟩, h⟩
  | @call x f args s t u z o r d he _ hl ih =>
    have h : (P.lift fun s => frame d (enter γ f args s)).run ε = some t :=
      Path.lift_iff.mpr ⟨s, hm, frame_iff.mpr he⟩
    obtain ⟨R, δ, hd, hb, hr⟩ := ih h
    have hh : (P.combine R fun s t => select r (leave .repaired x d s o t)).run δ = some z :=
      Path.combine_iff.mpr ⟨s, u, P.stable hd hm, hr, select_iff.mpr hl⟩
    exact ⟨_, δ, hd, .call hb ⟨δ, _, hh⟩, hh⟩

/-- Every model of a final path replays the same outcome in the concrete semantics.
In particular sequencing uses the same valuation on both sides. -/
theorem ux_simulation (h : Trace .repaired γ c P o Q) (hm : Q.run ε = some t) :
    ∃ s, P.run ε = some s ∧ Run .repaired γ c s o t := by
  induction h generalizing t with
  | fixed _ _ =>
    obtain ⟨s, hs, hf⟩ := Path.lift_iff.mp hm
    exact ⟨s, hs, .atom (transfer_iff.mp hf)⟩
  | choice _ _ _ =>
    obtain ⟨s, w, hs, _, hf⟩ := Path.fresh_iff.mp hm
    exact ⟨s, hs, .atom (transfer_iff.mp hf)⟩
  | extra hp _ => contradiction
  | next _ _ ih ik =>
    obtain ⟨u, hu, hb⟩ := ik hm
    obtain ⟨s, hs, ha⟩ := ih hu
    exact ⟨s, hs, .next ha hb⟩
  | stop hne _ ih =>
    obtain ⟨s, hs, ha⟩ := ih hm
    exact ⟨s, hs, .stop hne ha⟩
  | branch _ ih =>
    obtain ⟨u, hu, ha⟩ := ih hm
    obtain ⟨s, hs, hv⟩ := Path.lift_iff.mp hu
    obtain ⟨ht, rfl⟩ := arm_iff.mp hv
    exact ⟨s, hs, .branch ht ha⟩
  | badTest _ =>
    obtain ⟨s, hs, hv⟩ := Path.lift_iff.mp hm
    obtain ⟨v, he, rfl⟩ := diagnostic_iff.mp hv
    exact ⟨s, hs, .badTest he⟩
  | badCall _ =>
    obtain ⟨s, hs, hv⟩ := Path.lift_iff.mp hm
    obtain ⟨v, he, rfl⟩ := diagnostic_iff.mp hv
    exact ⟨s, hs, .badCall he⟩
  | call _ _ ih =>
    obtain ⟨s, u, hs, hu, hl⟩ := Path.combine_iff.mp hm
    obtain ⟨z, hz, hb⟩ := ih hu
    obtain ⟨s', hs', hd⟩ := Path.lift_iff.mp hz
    have : s = s' := Option.some.inj (hs.symm.trans hs')
    subst s'
    exact ⟨s, hs, .call (frame_iff.mp hd) hb (select_iff.mp hl)⟩

/-- Theorem 1 under the consistent conventions. The literal appendix claims are tested
separately in Discrepancies. -/
theorem theorem1_repaired (γ : Context) (c : Cmd) (P : Path) :
    OX .repaired γ c P ∧ UX .repaired γ c P := by
  constructor
  · intro posts hc ε s o t hm hr
    obtain ⟨Q, δ, he, ht, hq⟩ := ox_simulation hr hm
    exact ⟨Q, δ, he, (hc o Q).mpr ht, hq⟩
  · intro o Q ε t ht hm
    exact ux_simulation ht hm

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
