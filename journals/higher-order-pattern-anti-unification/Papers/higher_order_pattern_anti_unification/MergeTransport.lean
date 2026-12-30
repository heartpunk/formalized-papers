module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3
and the merge phase: preservation of disagreement classes.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.Phases

public section

namespace Papers.higher_order_pattern_anti_unification

/-- The merge phase preserves exactly the set of typed canonical keys in
the stored disagreement collection. -/
theorem Step.merge_key_iff {st st' : State} (h : Step st st') (he : st.pending = [])
    (hs : st.scoped) (k : Ty × Term) :
    (∃ q ∈ st.store, q.mergeKey = k) ↔ (∃ q ∈ st'.store, q.mergeKey = k) := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty hr hl hright hc fr =>
    rw [he] at hp
  | abs q rest a b u v x X wf hp ty hu hv xty fr Xty =>
    rw [he] at hp
  | sol q rest Y b wf hp ty cl fr yty =>
    rw [he] at hp
    exact False.elim (Nat.noConfusion hp.length_eq)
  | mer q r rest f wf hp mat =>
    have hq : q ∈ st.store := hp.mem_iff.mpr List.mem_cons_self
    have hr : r ∈ st.store := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have key := (store_mergeKey_iff st wf hs q r hq hr).mpr ⟨f,mat⟩
    constructor
    · rintro ⟨p,hm,hk⟩
      rcases List.mem_cons.mp (hp.mem_iff.mp hm) with e | hm
      · exact ⟨p,List.mem_cons.mpr (Or.inl e),hk⟩
      · rcases List.mem_cons.mp hm with e | hm
        · exact ⟨q,List.mem_cons_self,key.trans (e ▸ hk)⟩
        · exact ⟨p,List.mem_cons_of_mem _ hm,hk⟩
    · rintro ⟨p,hm,hk⟩
      rcases List.mem_cons.mp hm with e | hm
      · exact ⟨p,e ▸ hq,hk⟩
      · exact ⟨p,hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)),hk⟩

theorem StepsWith.merge_key_iff {st final : State} {n : Nat}
    (h : StepsWith mergePhase st n final) (hs : st.scoped) (k : Ty × Term) :
    (∃ q ∈ st.store, q.mergeKey = k) ↔ (∃ q ∈ final.store, q.mergeKey = k) := by
  induction h with
  | refl => rfl
  | cons hs' phase _ ih =>
    exact (hs'.merge_key_iff phase.1 hs k).trans (ih (hs'.preservesScoped hs))

/-- There is exactly one stored representative in the saturated output
for every disagreement class produced by the decomposition phase. -/
theorem merge_representatives {mid final : State} {n : Nat}
    (h : StepsWith mergePhase mid n final) (hw : mid.wellFormed) (hs : mid.scoped)
    (ht : final.terminal) (q : AUP) (hq : q ∈ mid.store) :
    ∃ r, r ∈ final.store ∧ q.mergeKey = r.mergeKey ∧
      ∀ p, p ∈ final.store → q.mergeKey = p.mergeKey → p = r := by
  have hkeys := h.merge_key_iff hs q.mergeKey
  obtain ⟨r,hr,hkey⟩ := hkeys.mp ⟨q,hq,rfl⟩
  have wf := h.steps.preservesWellFormed hw
  have sc := h.steps.preservesScoped hs
  refine ⟨r,hr,hkey.symm,?_⟩
  intro p hp he
  exact final.saturated_key_unique wf sc (final.terminal_mergeSaturated wf ht)
    p r hp hr (he.symm.trans hkey.symm)


/-- Active generalization variables are still unresolved, i.e. the
accumulated substitution is the identity on each of them. -/
@[expose] def State.activeFixed (st : State) : Prop :=
  ∀ q ∈ st.problems, st.subst.apply q.generalizer = .free q.generalizer

theorem FiniteSubstitution.apply_absent (σ : FiniteSubstitution) (v : Symbol)
    (h : ∀ p ∈ σ, p.1 ≠ v) : σ.apply v = .free v := by
  unfold FiniteSubstitution.apply
  cases e : σ.find? (fun p => decide (p.1 = v)) with
  | none => rfl
  | some p =>
    exact False.elim (h p (List.mem_of_find?_eq_some e)
      (of_decide_eq_true (List.find?_some (p := fun (p : Symbol × Term) => decide (p.1 = v)) e)))

theorem State.fresh_apply {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) : st.subst.apply v = .free v := by
  apply FiniteSubstitution.apply_absent
  intro p hp he
  apply h.2 v hv
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_cons.mpr (Or.inl he.symm)⟩

private theorem fresh_ne_old {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) :
    q.generalizer ≠ v := by
  intro e
  apply h.2 v hv
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_cons.mpr (Or.inl e.symm)⟩

private theorem fixed_singleton {σ : FiniteSubstitution} {w v : Symbol} {rhs : Term}
    (h : σ.apply w = .free w) (ne : v ≠ w) :
    (σ.comp [(v,rhs)]).apply w = .free w := by
  rw [FiniteSubstitution.comp_apply,Substitution.comp,h,Term.substFree]
  simp [FiniteSubstitution.apply,ne]

private theorem pending_survivor (st : State) (q : AUP) (rest : List AUP)
    (hw : st.wellFormed) (hp : st.pending.Perm (q :: rest))
    (p : AUP) (hm : p ∈ rest ++ st.store) :
    p ∈ st.problems ∧ q.generalizer ≠ p.generalizer := by
  have perm : st.problems.Perm (q :: (rest ++ st.store)) :=
    hp.append_right st.store
  have nd := (perm.map AUP.generalizer).nodup_iff.mp hw.2.1
  have no := (List.nodup_cons.mp nd).1
  refine ⟨perm.mem_iff.mpr (List.mem_cons_of_mem _ hm),?_⟩
  intro eq
  exact no (List.mem_map.mpr ⟨p,hm,eq.symm⟩)

private theorem merge_survivor (st : State) (q r : AUP) (rest : List AUP)
    (hw : st.wellFormed) (hp : st.store.Perm (q :: r :: rest))
    (p : AUP) (hm : p ∈ st.pending ++ q :: rest) :
    p ∈ st.problems ∧ r.generalizer ≠ p.generalizer := by
  have perm : st.problems.Perm (st.pending ++ q :: r :: rest) :=
    hp.append_left st.pending
  have perm' : st.problems.Perm (r :: (st.pending ++ q :: rest)) := by
    have a : (st.pending ++ q :: r :: rest).Perm (st.pending ++ r :: q :: rest) :=
      (List.Perm.swap r q rest).append_left st.pending
    have b : (st.pending ++ r :: q :: rest).Perm (r :: (st.pending ++ q :: rest)) := by
      induction st.pending with
      | nil => exact .refl _
      | cons x xs ih => exact (List.Perm.cons x ih).trans (.swap _ _ _)
    exact perm.trans (a.trans b)
  have nd := (perm'.map AUP.generalizer).nodup_iff.mp hw.2.1
  have no := (List.nodup_cons.mp nd).1
  refine ⟨perm'.mem_iff.mpr (List.mem_cons_of_mem _ hm),?_⟩
  intro eq
  exact no (List.mem_map.mpr ⟨p,hm,eq.symm⟩)

/-- The active-generalizer identity property is preserved by every actual
rule. Fresh allocation avoids substitution keys and the selected old
generalizer; only that selected variable is assigned by the rule. -/
theorem Step.preservesActiveFixed {st st' : State} (h : Step st st') (hf : st.activeFixed) :
    st'.activeFixed := by
  intro p hp
  cases h with
  | dec q rest cs head ts ss b wf perm ty rigid l r child fr =>
    change p ∈ (cs ++ rest) ++ st.store at hp
    rw [List.append_assoc] at hp
    rcases List.mem_append.mp hp with hm | hm
    · have hm' : p.generalizer ∈ cs.map AUP.generalizer := List.mem_map.mpr ⟨p,hm,rfl⟩
      exact fixed_singleton (State.fresh_apply fr hm')
        (fresh_ne_old fr hm' q (List.mem_append_left _ (perm.mem_iff.mpr List.mem_cons_self)))
    · obtain ⟨ho,ne⟩ := pending_survivor st q rest wf perm p hm
      exact fixed_singleton (hf p ho) ne
  | abs q rest a b t s v X wf perm ty l r vty fr xty =>
    change p ∈ (absChild q v X b t s :: rest) ++ st.store at hp
    rcases List.mem_cons.mp hp with e | hm
    · subst p
      exact fixed_singleton (State.fresh_apply fr (v := X) (by simp))
        (fresh_ne_old fr (v := X) (by simp) q
          (List.mem_append_left _ (perm.mem_iff.mpr List.mem_cons_self)))
    · obtain ⟨ho,ne⟩ := pending_survivor st q rest wf perm p hm
      exact fixed_singleton (hf p ho) ne
  | sol q rest Y b wf perm ty clash fr yty =>
    change p ∈ rest ++ solChild q Y :: st.store at hp
    rcases List.mem_append.mp hp with hm | hm
    · obtain ⟨ho,ne⟩ := pending_survivor st q rest wf perm p (List.mem_append_left _ hm)
      exact fixed_singleton (hf p ho) ne
    · rcases List.mem_cons.mp hm with e | hm
      · subst p
        exact fixed_singleton (State.fresh_apply fr (v := Y) (by simp))
          (fresh_ne_old fr (v := Y) (by simp) q
            (List.mem_append_left _ (perm.mem_iff.mpr List.mem_cons_self)))
      · obtain ⟨ho,ne⟩ := pending_survivor st q rest wf perm p (List.mem_append_right _ hm)
        exact fixed_singleton (hf p ho) ne
  | mer q r rest f wf perm mat =>
    obtain ⟨ho,ne⟩ := merge_survivor st q r rest wf perm p hp
    exact fixed_singleton (hf p ho) ne

theorem Steps.preservesActiveFixed {st final : State} {n : Nat}
    (h : Steps st n final) (hf : st.activeFixed) : final.activeFixed := by
  induction h with
  | refl => exact hf
  | cons h _ ih => exact ih (h.preservesActiveFixed hf)

theorem initial_activeFixed (X : Symbol) (a : Ty) (t s : Term) :
    (initialState X a t s).activeFixed := by
  intro q hq
  rfl

end Papers.higher_order_pattern_anti_unification
