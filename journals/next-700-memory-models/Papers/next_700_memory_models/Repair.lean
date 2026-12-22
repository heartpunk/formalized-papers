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

public import Papers.next_700_memory_models.BiAbduction
public import Papers.next_700_memory_models.DirectUX

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {θ : Env} {s q : Store Val} {t u : Sym Symbolic} {γ : Impl} {Γ : Context}
  {o p : Oracle} {c : Cmd} {m : Mode} {a b : Heap} {k : Outcome}
  {fix : Sym Symbolic → Asrt → Prop} {anti : Asrt}

theorem bi_store (run : BiAt .artifact model Γ fix o t c .ok p u anti)
    (frag : Direct c) (res : "err" ∉ c.pv) (clean : Clean t) :
    Clean u ∧ ∃ l, u.store = l ++ t.store := by
  generalize hk : Outcome.ok = k at run
  induction run with
  | done _ ex _ =>
    cases hk
    exact ⟨clean_ok ex frag res clean, grows ex frag⟩
  | retry _ _ _ _ prod _ ih =>
    have e := production_store prod
    obtain ⟨h, l, eq⟩ := ih frag res (by unfold Clean; rw [e]; exact clean) hk
    exact ⟨h, l, by rw [eq, e]⟩
  | stop => cases hk
  | seq _ _ ih jh =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    obtain ⟨h, l, eq⟩ := ih frag.1 res.1 clean rfl
    obtain ⟨g, r, er⟩ := jh frag.2 res.2 h hk
    exact ⟨g, r ++ l, by rw [er, eq, List.append_assoc]⟩

/-- §5.6 with the artifact action outcome. Retry starts from the original store.
The recovered initial state also satisfies its original path condition. -/
theorem recover (γ : Impl) (run : BiAt .artifact model Γ fix o t c k p u anti)
    (frag : Direct c) (cov : Init t c) (res : "err" ∉ c.pv) (clean : Clean t)
    (h : Models model θ q b u) :
    ∃ s x f w q', Models model θ s x t ∧ Holds model θ anti f ∧
      model.join x f w ∧ Run .artifact model γ s w c k q' b ∧ Same q' q := by
  induction run generalizing q b with
  | done _ exec _ =>
    obtain ⟨s, x, _, pre, step, eq⟩ := ux γ exec frag cov res clean h
    exact ⟨s, x, model.emp, x, _, pre, rfl, model.comm (model.unit _), step, eq⟩
  | retry _ attempt _ _ prod _ ih =>
    have e := production_store prod
    obtain ⟨s, y, f, w, _, hy, hf, jy, step, eq⟩ := ih frag
      (by intro x hx; rw [e]; exact cov x hx) res (by unfold Clean; rw [e]; exact clean) h
    obtain ⟨a, x, j, ha, hx⟩ := produce_ux give_ux prod hy
    obtain ⟨af, jaf, jw⟩ := model.assoc (model.comm j) jy
    exact ⟨s, x, af, w, _, ⟨hx.1, execute_pc attempt hx.2.1, hx.2.2⟩,
      ⟨a, f, jaf, ha, hf⟩, jw, step, eq⟩
  | stop _ ih =>
    obtain ⟨_, _, _, _, _, pre, hf, jw, step, eq⟩ := ih frag.1
      (fun _ hx => cov _ (List.mem_append_left _ hx))
      (fun hx => res (List.mem_append_left _ hx)) clean h
    exact ⟨_, _, _, _, _, pre, hf, jw, .seqFail step (by decide), eq⟩
  | seq first _ ih jh =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    obtain ⟨g, l, el⟩ := bi_store first frag.1 res.1 clean
    obtain ⟨s₂, y, f₂, w₂, _, hy, hf₂, j₂, step₂, eq⟩ := jh frag.2
      (by intro x hx; rw [el]; exact prefix_hit _ (cov _ (List.mem_append_right _ hx))) res.2 g h
    obtain ⟨s₁, x, f₁, w₁, _, hx, hf₁, j₁, step₁, mid⟩ := ih frag.1
      (fun _ hx => cov _ (List.mem_append_left _ hx)) res.1 clean hy
    obtain ⟨w, j, framed⟩ := eval_frame_ux frame_ux step₁ (by decide) j₂
    obtain ⟨f, jf, jw⟩ := model.assoc j₁ j
    obtain ⟨_, step, last⟩ := same_run step₂ (Eq.symm mid)
    exact ⟨s₁, x, f, w, _, hx, ⟨f₁, f₂, jf, hf₁, hf₂⟩, jw, .seq framed step,
      Eq.trans (Eq.symm last) eq⟩

theorem bi_sound (γ : Impl) (run : BiAt .artifact model Γ fix o t c k p u anti)
    (frag : Direct c) (cov : Init t c) (res : "err" ∉ c.pv) (clean : Clean t)
    (h : Models model θ q b u) :
    ∃ s x f w q', Models model θ s x {t with pc := u.pc} ∧ Holds model θ anti f ∧
      model.join x f w ∧ Run .artifact model γ s w c k q' b ∧ Same q' q := by
  obtain ⟨_, _, _, _, _, pre, rest⟩ := recover γ run frag cov res clean h
  exact ⟨_, _, _, _, _, ⟨pre.1, h.2.1, pre.2.2⟩, rest⟩

end Papers.next_700_memory_models.Supported
