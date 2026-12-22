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

public import Papers.next_700_memory_models.DirectOX

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {θ : Env} {s q : Store Val} {t u : Sym Symbolic}
  {γ : Impl} {Γ : Context} {o p : Oracle} {c : Cmd} {m : Mode} {a b : Heap} {k : Outcome}

/-- The source stores are maps. Concrete lists with hidden shadow entries are
compared by all lookups, including names outside the command. -/
@[expose] def Same (s q : Store Val) := lookup s = lookup q

theorem same_cons {x v} (h : Same s q) : Same ((x,v)::s) ((x,v)::q) := by
  funext y
  have eq := congrFun h y
  simp only [lookup] at eq ⊢
  simp [List.lookup, eq]

theorem same_append (l : Store Val) (h : Same s q) : Same (l ++ s) (l ++ q) := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact same_cons ih

theorem same_run {r : Reading} {M H : Type} {D : Model M H} {x y : M} {s'}
    (step : Run r D γ s x c k q y) (eq : Same s s') :
    ∃ q', Run r D γ s' x c k q' y ∧ Same q q' := by
  induction step generalizing s' with
  | localStep l =>
    cases l with
    | skip => exact ⟨_, .localStep .skip, eq⟩
    | assign h => exact ⟨_, .localStep (.assign (by rw [← eq]; exact h)), same_cons eq⟩
    | assignErr h => exact ⟨_, .localStep (.assignErr (by rw [← eq]; exact h)), same_cons eq⟩
    | branchErr h => exact ⟨_, .localStep (.branchErr (by rw [← eq]; exact h)), same_cons eq⟩
    | typeErr h bad =>
      exact ⟨_, .localStep (.typeErr (by rw [← eq]; exact h) bad), same_cons eq⟩
    | evalErr h => exact ⟨_, .localStep (.evalErr (by rw [← eq]; exact h)), same_cons eq⟩
    | missing h => exact ⟨_, .localStep (.missing h), same_cons eq⟩
    | arity h l => exact ⟨_, .localStep (.arity h l), same_cons eq⟩
    | arguments h l v =>
      exact ⟨_, .localStep (.arguments h l (by rw [← eq]; exact v)), same_cons eq⟩
    | fold => exact ⟨_, .localStep .fold, eq⟩
    | unfold => exact ⟨_, .localStep .unfold, eq⟩
  | act h a l => exact ⟨_, .act (by rw [← eq]; exact h) a l, same_append _ eq⟩
  | length h a l => exact ⟨_, .length (by rw [← eq]; exact h) a l, same_cons eq⟩
  | nonOk h a bad e => exact ⟨_, .nonOk (by rw [← eq]; exact h) a bad e, same_cons eq⟩
  | seq _ _ ih jh =>
    obtain ⟨_, l, e⟩ := ih eq
    obtain ⟨_, r, f⟩ := jh e
    exact ⟨_, .seq l r, f⟩
  | seqFail _ bad ih =>
    obtain ⟨_, l, e⟩ := ih eq
    exact ⟨_, .seqFail l bad, e⟩
  | branch h _ ih =>
    obtain ⟨_, l, e⟩ := ih eq
    exact ⟨_, .branch (by rw [← eq]; exact h) l, e⟩
  | call fn len h body ret _ =>
    rw [show lookup _ = lookup _ from eq] at h
    cases ret with
    | success g => exact ⟨_, .call fn len h body (.success g), same_cons eq⟩
    | fail g => exact ⟨_, .call fn len h body (.fail g), same_cons eq⟩
    | propagate bad g => exact ⟨_, .call fn len h body (.propagate bad g), same_cons eq⟩

/-- Undo a write using the checked old binding, preserving all other concrete entries. -/
theorem undo {st : Store Expr} {x e} (r : Realizes θ q ((x,e)::st))
    (prev : (defined (st.lookup x).toList).holds θ) :
    ∃ s v, Realizes θ s st ∧ e.eval θ = some v ∧ Same ((x,v)::s) q := by
  obtain ⟨v, ev, get⟩ := r x e (by simp)
  have eq : Same ((x,v)::q) q := by
    funext z
    by_cases hz : z = x
    · subst z; simp [lookup, get]
    · simp [lookup, List.lookup, beq_eq_false_iff_ne.mpr hz]
  have other : ∀ y f, y ≠ x → st.lookup y = some f →
      ∃ w, f.eval θ = some w ∧ q.lookup y = some w :=
    fun y f h g => r y f (by simp [List.lookup, beq_eq_false_iff_ne.mpr h, g])
  cases h : st.lookup x with
  | none =>
    exact ⟨q, v, fun y f g => other _ _ (by rintro rfl; cases h.symm.trans g) g, ev, eq⟩
  | some f =>
    obtain ⟨vs, ok⟩ := defined_iff.mp prev
    rw [h] at ok
    cases hv : f.eval θ with
    | none => simp [vals, List.mapM_cons, hv] at ok
    | some w =>
      refine ⟨(x,w)::q, v, ?_, ev, ?_⟩
      · intro y d hd
        by_cases a : y = x
        · subst y
          cases h.symm.trans hd
          exact ⟨_, hv, by simp⟩
        · simpa [List.lookup, beq_eq_false_iff_ne.mpr a] using other _ _ a hd
      · funext y
        by_cases a : y = x
        · subst y; simp [lookup, get]
        · simp [lookup, List.lookup, beq_eq_false_iff_ne.mpr a]

theorem no_old {st : Store Expr} (h : st.lookup "err" = none) :
    (defined (st.lookup "err").toList).holds θ := by
  rw [h]
  exact defined_iff.mpr ⟨[], rfl⟩

theorem single_output {h n i b g es} (r : SymAction h n i .ok b g es) :
    ∃ e, es = [e] := by
  cases r with
  | base a => cases a; exact ⟨_, rfl⟩

theorem clean_ok (run : Steps .artifact model Γ m o t c .ok p u)
    (frag : Direct c) (res : "err" ∉ c.pv) (clean : Clean t) : Clean u := by
  generalize hk : Outcome.ok = k at run
  induction run with
  | skip => exact clean
  | assign =>
    simp [Cmd.pv] at res
    simp only [Clean, update, List.lookup, beq_eq_false_iff_ne.mpr res.1]; exact clean
  | act step len =>
    obtain ⟨v, rfl⟩ := single_output step
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len.symm
    simp [Cmd.pv] at res
    change ((x, v) :: _).lookup "err" = none
    simp only [List.lookup, beq_eq_false_iff_ne.mpr res.1]
    exact clean
  | nonOk _ bad => exact (bad hk.symm).elim
  | seq _ _ ih jh =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    exact jh frag.2 res.2 (ih frag.1 res.1 clean rfl) hk
  | seqFail _ bad _ => exact (bad hk.symm).elim
  | @branch _ _ _ v _ _ _ _ _ _ ih =>
    simp only [Cmd.pv, List.mem_append, not_or] at res
    cases v
    · exact ih frag.2 res.2 clean hk
    · exact ih frag.1 res.1.2 clean hk
  | call | fold | unfold => exact False.elim frag
  | assignErr | branchErr | branchType | length | evalErr | callAbort | callArity |
      callEval | callFail | foldFail | foldMissing | unfoldFail | foldMode | unfoldMode => cases hk

end Papers.next_700_memory_models.Supported
