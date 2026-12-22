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

public import Papers.next_700_memory_models.Entry

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {θ : Env} {s q : Store Val} {t u : Sym Symbolic}
  {γ : Impl} {Γ : Context} {o p : Oracle} {c : Cmd} {m : Mode} {a b : Heap} {k : Outcome}

theorem old_one {x : String} (r : Realizes θ s t.store) :
    ∃ vs, vals θ (t.store.lookup x).toList = some vs := by
  cases eq : t.store.lookup x <;> simpa [List.filterMap, eq] using old (xs := [x]) r

theorem diagnostic_pc (r : Models model θ s a t) :
    SatPC θ (diagnostic .artifact t ++ t.pc) :=
  satPC_cons.mpr ⟨defined_iff.mpr (old_one r.1), r.2.1⟩

theorem arg_eq {es n xs} (cov : Init t (.action xs n es)) (r : Realizes θ s t.store) :
    vals θ (args t es) = vals (lookup s) es :=
  eval_args (fun _ hx => cov _ (List.mem_append_right _ hx)) r

theorem invalid_one {e : Expr} : (invalidArgs [e]).holds θ ↔ e.eval θ = none := by
  rw [invalid_iff]
  cases he : e.eval θ <;> simp [vals, List.mapM_cons, he]

theorem on_branch {e : Expr} {v}
    (r : Models model θ s a t) (h : e.eval θ = some (.bool v)) :
    Models model θ s a (check t (isBool e v)) :=
  ⟨r.1, satPC_cons.mpr ⟨by simp [Condition.holds, isBool, h], r.2.1⟩, r.2.2⟩

theorem fault_model {g : Condition} {v : Val} (h : Models model θ s a t)
    (gok : g.holds θ) :
    Models model θ (fault s v) a (report (check t g) (.lit v)) :=
  ⟨assign_model h.1 (e := .lit v) rfl, satPC_cons.mpr ⟨gok, h.2.1⟩, h.2.2⟩

/-- OX for all direct commands, including evaluation faults, bad result arities and misses.
No abort filter, restricted valuation or existence of a symbolic result is assumed. -/
theorem ox (Γ : Context) (m : Mode) (o : Oracle)
    (run : Run .artifact model γ s a c k q b) (frag : Direct c)
    (cov : Init t c) (h : Models model θ s a t) :
    ∃ p u, Steps .artifact model Γ m o t c k p u ∧ Models model θ q b u := by
  induction run generalizing o t with
  | localStep step =>
    cases step with
    | skip => exact ⟨_, _, .skip, h⟩
    | assign he =>
      have ev := (eval_sub _ (fun x hx => cov x (List.mem_cons_of_mem _ hx)) h.1).trans he
      exact ⟨_, _, .assign, assign_model h.1 ev,
        satPC_cons.mpr ⟨defined_iff.mpr (old_one h.1), h.2.1⟩, h.2.2⟩
    | assignErr he =>
      refine ⟨_, _, .assignErr, fault_model h (invalid_one.mpr ?_)⟩
      exact (eval_sub _ (fun x hx => cov x (List.mem_cons_of_mem _ hx)) h.1).trans he
    | branchErr he =>
      refine ⟨_, _, .branchErr, fault_model h (invalid_one.mpr ?_)⟩
      exact (eval_sub _ (fun x hx => cov x (by simp [Cmd.pv, hx])) h.1).trans he
    | @typeErr e _ _ v he bad =>
      refine ⟨_, _, .branchType, fault_model h ⟨v, ?_, bad⟩⟩
      have ev := (eval_sub e (fun x hx => cov x (by simp [Cmd.pv, hx])) h.1).trans he
      simp [wrongType, ev]
    | evalErr he =>
      exact ⟨_, _, .evalErr, fault_model ⟨h.1, diagnostic_pc h, h.2.2⟩
        (invalid_iff.mpr ((arg_eq cov h.1).trans he))⟩
    | missing | arity | arguments | fold | unfold => exact False.elim frag
  | @act _ _ xs _ _ _ _ _ ev step len =>
    have hi := (arg_eq cov h.1).trans ev
    obtain ⟨rep, nil⟩ := bare h
    obtain ⟨_, _, _, sy, pc, post, hv⟩ := forward step rep hi
    obtain ⟨_, prev⟩ := old (xs := xs) h.1
    exact ⟨_, _, .act sy ((vals_len hv).symm.trans len),
      state (write_model h.1 hv)
        (satPC_cons.mpr ⟨defined_iff.mpr ⟨_, together (together prev hi) hv⟩,
          satPC_append.mpr ⟨pc, h.2.1⟩⟩) post nil⟩
  | length ev step len =>
    have hi := (arg_eq cov h.1).trans ev
    obtain ⟨rep, nil⟩ := bare h
    obtain ⟨_, _, _, sy, pc, post, hv⟩ := forward step rep hi
    exact ⟨_, _, .length sy (fun e => len ((vals_len hv).trans e)),
      state (assign_model h.1 (e := .lit _) rfl)
        (satPC_cons.mpr ⟨defined_iff.mpr ⟨_, together hi hv⟩,
          satPC_append.mpr ⟨pc, diagnostic_pc h⟩⟩) post nil⟩
  | nonOk ev step bad _ =>
    have hi := (arg_eq cov h.1).trans ev
    obtain ⟨rep, nil⟩ := bare h
    obtain ⟨_, _, _, sy, pc, post, hv⟩ := forward step rep hi
    obtain ⟨_, prev⟩ := old_one (x := "err") h.1
    refine ⟨_, _, .nonOk sy bad, state (assign_model h.1 ?_)
      (satPC_cons.mpr ⟨defined_iff.mpr ⟨_, together prev hi⟩,
        satPC_append.mpr ⟨pc, h.2.1⟩⟩) post nil⟩
    rw [pack_eval, hv]; rfl
  | seq _ _ ih jh =>
    obtain ⟨p, v, first, mid⟩ := ih o frag.1 (fun _ h => cov _ (List.mem_append_left _ h)) h
    obtain ⟨_, _, second, post⟩ := jh p frag.2
      (stays first frag.1 (fun _ h => cov _ (List.mem_append_right _ h))) mid
    exact ⟨_, _, .seq first second, post⟩
  | seqFail _ bad ih =>
    obtain ⟨_, _, first, post⟩ := ih o frag.1 (fun _ h => cov _ (List.mem_append_left _ h)) h
    exact ⟨_, _, .seqFail first bad, post⟩
  | @branch _ _ e v _ _ _ _ _ ev _ ih =>
    have he := (eval_sub e (fun x hx => cov x (by simp [Cmd.pv, hx])) h.1).trans ev
    obtain ⟨_, _, inner, post⟩ := ih o (by cases v; exact frag.2; exact frag.1)
      (by intro x hx; apply cov; cases v <;> simp_all [Cmd.pv]) (on_branch h he)
    exact ⟨_, _, .branch inner, post⟩
  | call => exact False.elim frag

end Papers.next_700_memory_models.Supported
