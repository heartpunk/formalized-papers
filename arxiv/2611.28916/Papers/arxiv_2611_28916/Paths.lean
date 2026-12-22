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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontVerify
public import Papers.arxiv_2611_28916.FrontLinear

public section

namespace Papers.arxiv_2611_28916.Front

variable {W S : Type}

/-- Sufficient conditions for successful OX paths, by recursion on executable commands.
No ghost command is admitted by this fragment. Calls consult the actual specification table. -/
@[expose] def wp (e : Engine W S) (θ : W) : Cmd W S → S → (S → Prop) → Prop
  | .prim a, s, q => ¬ a.hidden s ∧ ∀ k t, a.step s k t → k = .ok ∧ q t
  | .seq a b, s, q => wp e θ a s (fun t => wp e θ b t q)
  | .branch test a b, s, q => if test s then wp e θ a s q else wp e θ b s q
  | .call f, s, q => e.specs f.spec ∧ e.mode = .ox ∧ f.spec.pre (f.args θ s) (f.enter s) ∧
      ∀ k t, f.spec.post k (f.args θ s) t → k = .ok ∧ q (f.leave s k t)
  | .ghost _, _, _ => False

private theorem ghost_input {d : Resources S} {Λ : Lemmas W S} {m p u a k}
    (r : GExec d Λ m a p k u) : Sat u → Sat p := by
  induction r with
  | skip | fail | badUse | badFold | badUnfold => exact id
  | badTest => exact fun ⟨θ, s, h, _⟩ => ⟨θ, s, h⟩
  | check z => cases z; exact id
  | use _ | fold _ | unfold _ =>
    rintro ⟨θ, _, _, _, _, _, s, _, h, _⟩
    exact ⟨θ, s, h⟩
  | seq _ _ ih jh => exact fun h => ih (jh h)
  | stop _ ih => exact ih
  | branch _ _ ih =>
    intro h
    obtain ⟨θ, s, hs, _⟩ := ih h
    exact ⟨θ, s, hs⟩

theorem wp_exec {e : Engine W S} {p u : Path W S} {c k flag}
    (run : Exec e c p k flag u) {q : Path W S}
    (h : ∀ θ s, p θ s → wp e θ c s (q θ)) :
    ∀ θ t, u θ t → k = .ok ∧ q θ t := by
  induction run generalizing q with
  | prim _ =>
    rintro θ t ⟨s, hs, _, step⟩
    exact (h θ s hs).2 _ _ step
  | miss =>
    rintro θ s ⟨hs, hidden⟩
    exact ((h θ s hs).1 hidden).elim
  | ghost r =>
    intro θ t ht
    obtain ⟨ρ, s, hs⟩ := ghost_input r ⟨θ, t, ht⟩
    exact False.elim (h ρ s hs)
  | @seq a b p u k flag v _ _ ih jh =>
    have mid := ih (q := fun θ s => wp e θ b s (q θ)) h
    exact jh (fun θ s hs => (mid θ s hs).2)
  | @stop a b _ _ _ _ _ bad ih =>
    intro θ s hs
    exact (bad (ih (q := fun ρ t => wp e ρ b t (q ρ)) h θ s hs).1).elim
  | branch v _ ih =>
    apply ih
    rintro θ s ⟨hs, hv⟩
    have b := h θ s hs
    rw [wp, hv] at b
    cases v <;> exact b
  | call _ _ =>
    rintro θ t ⟨s, z, hs, post, rfl⟩
    exact (h θ s hs).2.2.2 _ _ post
  | badCall bad =>
    intro θ s hs
    have b := h θ s hs
    exact (bad ⟨b.1, fun ρ t ht => (h ρ t ht).2.2.1,
      fun m => by cases b.2.1.symm.trans m⟩).elim

/-- Consume the exact postcondition, with precision ensuring no leaked residual heap. -/
theorem wp_verified {e : Engine W S} {f : Spec W S} {c} {V : Type} {ret : Return S V}
    (body : ∀ θ s, f.pre θ s →
      wp e θ c s (fun t => (ret t).isSome ∧ f.post .ok θ t))
    (full : ∀ θ s a b, f.post .ok θ s → e.resources.join a b s →
      f.post .ok θ a → e.resources.empty b) :
    Verified e (exactGuard W S) f c ret := by
  intro k flag u run keep
  have result := wp_exec run (q := fun θ t => (ret t).isSome ∧ f.post .ok θ t)
    (fun θ s h => body θ s (initial.mp h))
  obtain ⟨θ, s, hs⟩ := keep
  refine ⟨(result θ s hs).1, fun ρ t h => (result ρ t h).2.1, ?_, ?_⟩
  · intro ρ t h
    obtain ⟨z, _, j⟩ := e.resources.intro t
    exact ⟨t, z, j, (result ρ t h).2.2⟩
  · rintro _ ρ z ⟨t, x, h, j, hx⟩
    exact full _ _ _ _ (result ρ t h).2.2 j hx

namespace Linear
open Data

variable {D : Enc.Decl} {e : Engine W (State D)} {θ : W} {q : State D → Prop}
  {s t : State D}

theorem wp_atom {a : State D → Result D} (step : a s = .ok t) (post : q t) :
    wp e θ (.prim (atom a)) s q := by
  refine ⟨id, ?_⟩
  intro k b run
  change (a s).Is k b at run
  rw [step] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨rfl, post⟩

end Linear

end Papers.arxiv_2611_28916.Front
