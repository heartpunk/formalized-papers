module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), §3 Remark 1
and freshness of the opened binders in the rules.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.Invariants

public section

namespace Papers.higher_order_pattern_anti_unification

/-- The opened binder names still represented in argument vectors. -/
@[expose] def State.opened (st : State) : List Symbol :=
  st.problems.flatMap AUP.args

/-- Any occurrence of a tracked opened binder in an AUP's variables belongs
to that AUP's argument vector. This distinguishes those opened binders
from genuinely rigid free symbols. The rule freshness condition lets us
prove the property for reachable states, rather than assuming it of a
general pair of matching problems. -/
@[expose] def State.scopedAt (st : State) (vs : List Symbol) : Prop :=
  ∀ q ∈ st.problems, ∀ v ∈ vs, v ∈ q.variables → v ∈ q.args

/-- All currently tracked opened binder names obey the per-AUP scope-coverage condition. -/
@[expose] def State.scoped (st : State) : Prop := st.scopedAt st.opened

theorem State.scope_mono (st : State) (vs ws : List Symbol)
    (h : st.scopedAt vs) (sub : ∀ v ∈ ws, v ∈ vs) : st.scopedAt ws :=
  fun q hq v hv ho => h q hq v (sub v hv) ho

theorem State.scope_append (st : State) (vs ws : List Symbol)
    (h : st.scopedAt vs) (g : st.scopedAt ws) : st.scopedAt (vs ++ ws) :=
  fun q hq v hv ho => (List.mem_append.mp hv).elim
    (fun e => h q hq v e ho) (fun e => g q hq v e ho)

private theorem State.opened_intro (st : State) (q : AUP) (v : Symbol)
    (hq : q ∈ st.problems) (hv : v ∈ q.args) : v ∈ st.opened :=
  List.mem_flatMap.mpr ⟨q,hq,hv⟩

private theorem State.pending_member {st : State} {q : AUP} {rest : List AUP}
    (p : st.pending.Perm (q :: rest)) : q ∈ st.problems :=
  List.mem_append_left _ (p.mem_iff.mpr List.mem_cons_self)

private theorem State.rest_member {st : State} {q : AUP} {rest : List AUP}
    (p : st.pending.Perm (q :: rest)) {r : AUP} (hr : r ∈ rest) : r ∈ st.problems :=
  List.mem_append_left _ (p.mem_iff.mpr (List.mem_cons_of_mem _ hr))

private theorem State.fresh_not_variables {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) :
    v ∉ q.variables :=
  fun he => h.2 v hv (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ he⟩))

/-- Every tracked binder retains its scope coverage across each step,
even if Sol removes it from every current argument vector. The stronger
coverage of the *old* binder set is used in the closure witness proof. -/
theorem Step.preservesScopedAt {st st' : State} (h : Step st st')
    (vs : List Symbol) (sc : st.scopedAt vs) : st'.scopedAt vs := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    intro u hu v hv ho
    change u ∈ (cs ++ rest) ++ st.store at hu
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_append.mp he with hc | hc
      · rw [child.args u hc]
        exact sc q (State.pending_member hp) v hv (child.variables_subset hc head l r v ho)
      · exact sc u (State.rest_member hp hc) v hv ho
    · exact sc u (List.mem_append_right _ he) v hv ho
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    intro u hu w hw ho
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_cons.mp he with e | e
      · subst u
        rcases absChild_variables q v X a b t s l r w ho with e | e
        · simp [absChild, e]
        · exact List.mem_append_left _ (sc q (State.pending_member hp) w hw e)
      · exact sc u (State.rest_member hp e) w hw ho
    · exact sc u (List.mem_append_right _ he) w hw ho
  | sol q rest Y b wf hp ty clash fr yty =>
    intro u hu w hw ho
    rcases List.mem_append.mp hu with he | he
    · exact sc u (State.rest_member hp he) w hw ho
    · rcases List.mem_cons.mp he with e | e
      · subst u
        have ha := sc q (State.pending_member hp) w hw (solChild_variables q Y w ho)
        simp only [AUP.variables, solChild, List.mem_append, List.mem_filter] at ho ⊢
        rcases ho with (h | h) | h
        · exact h
        · exact ⟨ha,decide_eq_true (Or.inl h)⟩
        · exact ⟨ha,decide_eq_true (Or.inr h)⟩
      · exact sc u (List.mem_append_right _ e) w hw ho
  | mer q r rest f wf hp mat =>
    intro u hu v hv ho
    rcases List.mem_append.mp hu with he | he
    · exact sc u (List.mem_append_left _ he) v hv ho
    · apply sc u (List.mem_append_right _ (hp.mem_iff.mpr _)) v hv ho
      rcases List.mem_cons.mp he with e | e
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

/-- Scope coverage of all currently opened binders is itself preserved:
Abs is the only rule that creates a new binder, and its fresh name cannot
occur among the existing problems. -/
theorem Step.preservesScoped {st st' : State} (h : Step st st')
    (sc : st.scoped) : st'.scoped := by
  have old := h.preservesScopedAt st.opened sc
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    apply State.scope_mono _ _ _ old
    intro v hv
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_append.mp he with hc | hc
      · exact st.opened_intro q v (State.pending_member hp) (child.args u hc ▸ ha)
      · exact st.opened_intro u v (State.rest_member hp hc) ha
    · exact st.opened_intro u v (List.mem_append_right _ he) ha
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    have new : (⟨absChild q v X b t s :: rest, st.store,
        st.subst.comp [(q.generalizer, close (q.args ++ [v])
          (absChild q v X b t s).call)]⟩ : State).scopedAt [v] := by
      intro u hu w hw ho
      have e := List.mem_singleton.mp hw
      subst w
      rcases List.mem_append.mp hu with he | he
      · rcases List.mem_cons.mp he with e | e
        · subst u
          simp [absChild]
        · exact False.elim (State.fresh_not_variables fr (by simp) u (State.rest_member hp e) ho)
      · exact False.elim (State.fresh_not_variables fr (by simp) u (List.mem_append_right _ he) ho)
    apply State.scope_mono _ _ _ (State.scope_append _ _ _ old new)
    intro w hw
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp hw
    apply List.mem_append.mpr
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_cons.mp he with e | e
      · subst u
        rcases List.mem_append.mp ha with h | h
        · exact Or.inl (st.opened_intro q w (State.pending_member hp) h)
        · exact Or.inr h
      · exact Or.inl (st.opened_intro u w (State.rest_member hp e) ha)
    · exact Or.inl (st.opened_intro u w (List.mem_append_right _ he) ha)
  | sol q rest Y b wf hp ty clash fr yty =>
    apply State.scope_mono _ _ _ old
    intro v hv
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hu with he | he
    · exact st.opened_intro u v (State.rest_member hp he) ha
    · rcases List.mem_cons.mp he with e | e
      · subst u
        exact st.opened_intro q v (State.pending_member hp) (List.mem_filter.mp ha).1
      · exact st.opened_intro u v (List.mem_append_right _ e) ha
  | mer q r rest f wf hp mat =>
    apply State.scope_mono _ _ _ old
    intro v hv
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hu with he | he
    · exact st.opened_intro u v (List.mem_append_left _ he) ha
    · apply st.opened_intro u v (List.mem_append_right _ (hp.mem_iff.mpr _)) ha
      rcases List.mem_cons.mp he with e | e
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem Steps.preservesScoped {s u : State} {n : Nat} (h : Steps s n u)
    (sc : s.scoped) : u.scoped := by
  induction h with
  | refl _ => exact sc
  | cons h _ ih => exact ih (h.preservesScoped sc)

theorem initial_scoped (q : AUP) (h : q.args = []) :
    (⟨[q],[],[]⟩ : State).scoped := by
  simp [State.scoped, State.scopedAt, State.opened, State.problems, h]

end Papers.higher_order_pattern_anti_unification
