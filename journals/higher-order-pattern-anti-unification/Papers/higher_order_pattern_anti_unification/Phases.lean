module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1
and the decomposition/merge phase strategy in the complexity proof.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.MergeKeys

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Actual rule derivations constrained by a property on each successive
state pair. No new rewrite rule is introduced. -/
inductive StepsWith (P : State → State → Prop) : State → Nat → State → Prop where
  | refl (st : State) : StepsWith P st 0 st
  | cons {s t u : State} {n : Nat} :
      Step s t → P s t → StepsWith P t n u → StepsWith P s (n+1) u

theorem StepsWith.steps {P : State → State → Prop} {s t : State} {n : Nat}
    (h : StepsWith P s n t) : Steps s n t := by
  induction h with
  | refl s => exact .refl s
  | cons h _ _ ih => exact .cons h ih

theorem Steps.append {s t u : State} {n m : Nat}
    (h : Steps s n t) (h' : Steps t m u) : Steps s (n+m) u := by
  induction h with
  | refl s => simpa using h'
  | cons h _ ih =>
    have hs := Steps.cons h (ih h')
    simpa [Nat.add_assoc,Nat.add_comm 1 m] using hs

/-- A decomposition-phase transition strictly lowers pending weight.
For actual rules this excludes Mer, whose pending collection is unchanged. -/
@[expose] def decompositionPhase (s t : State) : Prop :=
  weight t.pending < weight s.pending

/-- A merge-phase transition starts and ends with empty pending work.
For actual rules only Mer can satisfy this condition. -/
@[expose] def mergePhase (s t : State) : Prop := s.pending = [] ∧ t.pending = []

theorem Step.empty_pending_preserved {s t : State} (h : Step s t) (he : s.pending = []) :
    t.pending = [] := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty hr hl hright hc fr =>
    rw [he] at hp
    exact False.elim (Nat.noConfusion hp.length_eq)
  | abs q rest a b u v x X wf hp ty hu hv xty fr Xty =>
    rw [he] at hp
    exact False.elim (Nat.noConfusion hp.length_eq)
  | sol q rest Y b wf hp ty cl fr yty =>
    rw [he] at hp
    exact False.elim (Nat.noConfusion hp.length_eq)
  | mer q r rest f wf hp mat => exact he

/-- The pending-decomposition phase always reaches an empty pending
collection without performing a Mer transition. -/
theorem State.decomposition_reachable (st : State) (hw : st.wellFormed) :
    ∃ n mid, StepsWith decompositionPhase st n mid ∧ mid.pending = [] := by
  induction st using (_root_.measure (fun s : State => weight s.pending)).wf.induction with
  | h st ih =>
    cases e : st.pending with
    | nil => exact ⟨0,st,.refl _,e⟩
    | cons q qs =>
      obtain ⟨next,hs,hlt⟩ := st.pending_progress_decompose hw q (by simp [e])
      obtain ⟨n,mid,hm,hp⟩ := ih next hlt hs.preservesWellFormed
      exact ⟨n+1,mid,.cons hs hlt hm,hp⟩

/-- Starting from empty pending work, the merge phase always terminates
at a saturated store, without restarting decomposition. -/
theorem State.merge_reachable (st : State) (hw : st.wellFormed) (he : st.pending = []) :
    ∃ n final, StepsWith mergePhase st n final ∧ final.pending = [] ∧ final.terminal := by
  induction st using step_terminates.induction with
  | h st ih =>
    cases e : st.findMerge with
    | none =>
      exact ⟨0,st,.refl _,he,st.terminal_of_pending_empty he (st.findMerge_none hw e)⟩
    | some p =>
      obtain ⟨next,hs⟩ := st.findMerge_some hw p.1 p.2 e
      have hn := hs.empty_pending_preserved he
      obtain ⟨n,final,hsteps,hp,hterm⟩ := ih next hs hs.preservesWellFormed hn
      exact ⟨n+1,final,.cons hs ⟨he,hn⟩ hsteps,hp,hterm⟩

/-- The paper's two-phase schedule exists for the existing actual rules,
with a separate decomposition-only and merge-only derivation. -/
theorem State.two_phase_reachable (st : State) (hw : st.wellFormed) :
    ∃ (n m : Nat) (mid final : State), StepsWith decompositionPhase st n mid ∧
      mid.pending = [] ∧ StepsWith mergePhase mid m final ∧
      final.pending = [] ∧ final.terminal := by
  obtain ⟨n,mid,hd,hp⟩ := st.decomposition_reachable hw
  obtain ⟨m,final,hm,hpf,hterm⟩ := mid.merge_reachable (hd.steps.preservesWellFormed hw) hp
  exact ⟨n,m,mid,final,hd,hp,hm,hpf,hterm⟩

end Papers.higher_order_pattern_anti_unification
