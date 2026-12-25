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

public import Papers.next_700_memory_models.Restore

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {θ : Env} {s q : Store Val} {t u : Sym Symbolic}
  {γ : Impl} {Γ : Context} {o p : Oracle} {c : Cmd} {m : Mode} {a b : Heap} {k : Outcome}

theorem split_defined {l r} (h : (defined (l ++ r)).holds θ) :
    (defined l).holds θ ∧ (defined r).holds θ := by
  simp only [defined_iff, vals, List.mapM_append] at *
  cases a : l.mapM (Expr.eval θ) <;> cases b : r.mapM (Expr.eval θ) <;>
    simp_all

private theorem bad_report {g : Condition} {v : Val}
    (r : Models model θ q b (report (check t g) (.lit v))) (clean : Clean t) :
    ∃ s, Models model θ s b t ∧ g.holds θ ∧ Same (fault s v) q := by
  obtain ⟨s, _, hs, e, eq⟩ := undo (e := .lit v) r.1 (no_old clean)
  cases e
  exact ⟨s, ⟨hs, (satPC_cons.mp r.2.1).2, r.2.2⟩, (satPC_cons.mp r.2.1).1, eq⟩

/-- Every modeled direct result replays. The execution returns a representative
of the requested finite map. The equality tests every key. -/
theorem ux (γ : Impl) (run : Steps .artifact model Γ m o t c k p u)
    (frag : Direct c) (cov : Init t c) (res : "err" ∉ c.pv) (clean : Clean t)
    (r : Models model θ q b u) :
    ∃ s a q', Models model θ s a t ∧ Run .artifact model γ s a c k q' b ∧ Same q' q := by
  induction run generalizing q b with
  | skip => exact ⟨_, _, _, r, .localStep .skip, rfl⟩
  | @assign _ _ x e =>
    obtain ⟨prev, pc⟩ := satPC_cons.mp r.2.1
    obtain ⟨s, v, h, ev, eq⟩ := undo r.1 prev
    refine ⟨_, _, _, ⟨h, pc, r.2.2⟩, .localStep (.assign ?_), eq⟩
    exact (eval_sub e (fun _ hx => cov _ (.tail _ hx)) h).symm.trans ev
  | @assignErr _ _ x e =>
    obtain ⟨s, h, g, eq⟩ := bad_report r clean
    refine ⟨_, _, _, h, .localStep (.assignErr ?_), eq⟩
    exact (eval_sub e (fun _ hx => cov _ (.tail _ hx)) h.1).symm.trans (invalid_one.mp g)
  | seq first _ ih jh =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    obtain ⟨s₂, a₂, _, mid, r₂, eq⟩ := jh frag.2
      (stays first frag.1 (fun _ hx => cov _ (List.mem_append_right _ hx))) res.2
      (clean_ok first frag.1 res.1 clean) r
    obtain ⟨_, _, _, h, r₁, eq₁⟩ := ih frag.1
      (fun _ hx => cov _ (List.mem_append_left _ hx)) res.1 clean mid
    obtain ⟨_, r₂', eq₂⟩ := same_run r₂ (Eq.symm eq₁)
    exact ⟨_, _, _, h, .seq r₁ r₂', Eq.trans (Eq.symm eq₂) eq⟩
  | seqFail _ bad ih =>
    obtain ⟨_, _, _, h, r₁, eq⟩ := ih frag.1
      (fun _ hx => cov _ (List.mem_append_left _ hx))
      (fun e => res (List.mem_append_left _ e)) clean r
    exact ⟨_, _, _, h, .seqFail r₁ bad, eq⟩
  | @branch _ _ e v _ _ _ _ _ _ ih =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    obtain ⟨_, _, _, h, step, eq⟩ := ih (by cases v; exact frag.2; exact frag.1)
      (by intro x hx; apply cov; cases v <;> simp_all [Cmd.pv, check])
      (by cases v; exact res.2; exact res.1.2) clean r
    obtain ⟨g, pre⟩ := models_check.mp h
    refine ⟨_, _, _, pre, .branch ?_ step, eq⟩
    rw [← eval_sub e (fun _ hx => cov _ (by simp [Cmd.pv, hx])) pre.1]
    exact (List.cons.inj g).1
  | @branchErr _ _ e =>
    obtain ⟨_, h, g, eq⟩ := bad_report r clean
    refine ⟨_, _, _, h, .localStep (.branchErr ?_), eq⟩
    rw [← eval_sub e (fun _ hx => cov _ (by simp [Cmd.pv, hx])) h.1]
    exact invalid_one.mp g
  | @branchType _ _ e =>
    obtain ⟨_, h, ⟨v, g, bad⟩, eq⟩ := bad_report r clean
    refine ⟨_, _, _, h, .localStep (.typeErr ?_ bad), eq⟩
    rw [← eval_sub e (fun _ hx => cov _ (by simp [Cmd.pv, hx])) h.1]
    exact (List.cons.inj g).1
  | evalErr =>
    obtain ⟨_, h, g, eq⟩ := bad_report r clean
    exact ⟨_, _, _, ⟨h.1, (satPC_append.mp h.2.1).2, h.2.2⟩,
      .localStep (.evalErr ((arg_eq cov h.1).symm.trans
      (invalid_iff.mp g))), eq⟩
  | @act _ t _ _ _ _ _ _ step len =>
    obtain ⟨out, rfl⟩ := single_output step
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len.symm
    obtain ⟨defn, paths⟩ := satPC_cons.mp r.2.1
    obtain ⟨pc, oldPC⟩ := satPC_append.mp paths
    obtain ⟨before, _⟩ := split_defined defn
    obtain ⟨oldX, hi⟩ := split_defined before
    obtain ⟨s, v, hs, hv, eq⟩ := undo (x := x) (e := out) r.1 (by
      cases h : List.lookup x t.store <;> simp [List.filterMap, h] at oldX ⊢ <;> exact oldX)
    obtain ⟨vi, hv'⟩ := defined_iff.mp hi
    obtain ⟨rep, nil⟩ := bare r
    obtain ⟨a, ha, ac⟩ := action_ux step (by decide) hv' pc rep (vals_single.mpr hv)
    exact ⟨_, _, _, state hs oldPC ha nil,
      .act ((arg_eq cov hs).symm.trans hv') ac rfl, eq⟩
  | @nonOk _ t _ _ _ l _ _ _ step bad =>
    obtain ⟨defn, paths⟩ := satPC_cons.mp r.2.1
    obtain ⟨pc, oldPC⟩ := satPC_append.mp paths
    obtain ⟨prev, hi⟩ := split_defined defn
    obtain ⟨s, v, hs, hv, eq⟩ := undo r.1 prev
    rw [pack_eval] at hv
    obtain ⟨vu, ev, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨vi, hv'⟩ := defined_iff.mp hi
    obtain ⟨rep, nil⟩ := bare r
    have ok : l ≠ .abort := by
      intro h; subst l
      have no : ∀ h n i b g es, ¬ SymAction h n i .abort b g es := by
        intro _ _ _ _ _ _ a
        cases a with | base a => cases a
      exact no _ _ _ _ _ _ step
    obtain ⟨a, ha, ac⟩ := action_ux step ok hv' pc rep ev
    exact ⟨_, _, _, state hs oldPC ha nil,
      .nonOk ((arg_eq cov hs).symm.trans hv') ac bad (by simp), eq⟩
  | length step bad =>
    obtain ⟨defn, paths⟩ := satPC_cons.mp r.2.1
    obtain ⟨pc, oldPC⟩ := satPC_append.mp paths
    obtain ⟨hi, hu⟩ := split_defined defn
    obtain ⟨vi, hv⟩ := defined_iff.mp hi
    obtain ⟨vu, ev⟩ := defined_iff.mp hu
    obtain ⟨s, _, hs, he, eq⟩ := undo r.1 (no_old clean)
    cases he
    obtain ⟨rep, nil⟩ := bare r
    obtain ⟨a, ha, ac⟩ := action_ux step (by decide) hv pc rep ev
    exact ⟨_, _, _, state hs (satPC_append.mp oldPC).2 ha nil,
      .length ((arg_eq cov hs).symm.trans hv) ac
      (fun l => bad ((vals_len ev).symm.trans l)), eq⟩
  | call | callAbort | callArity | callEval | callFail | fold | foldFail | foldMissing |
      unfold | unfoldFail | foldMode | unfoldMode => exact False.elim frag

end Papers.next_700_memory_models.Supported
