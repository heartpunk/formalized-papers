module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 1.
Actual three-phase reachability; no algorithmic time bound.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.Interleaving

public section
namespace Papers.higher_order_pattern_anti_unification

/-- The first phase consists of Dec/Abs: actual steps decreasing the
pending weight and leaving the store unchanged. -/
@[expose] def decAbsPhase (s t : State) : Prop :=
  weight t.pending < weight s.pending ∧ t.store = s.store

/-- The second phase consists of Sol: actual steps adding precisely one
store entry. The pending weight strictly decreases as well. -/
@[expose] def solPhase (s t : State) : Prop :=
  t.store.length = s.store.length + 1 ∧ weight t.pending < weight s.pending

theorem ready_or_pending (qs : List AUP) :
    (∀ q ∈ qs, q.solReady) ∨ ∃ q ∈ qs, ¬ q.solReady := by
  induction qs with
  | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil h))
  | cons q qs ih =>
    by_cases hr : q.solReady
    · rcases ih with all | ⟨r,hr,hnot⟩
      · refine Or.inl ?_
        intro r hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hr
        · exact all r hm
      · exact Or.inr ⟨r,List.mem_cons_of_mem _ hr,hnot⟩
    · exact Or.inr ⟨q,List.mem_cons_self,hr⟩

/-- Exhaust Dec and Abs without executing Sol or Mer. -/
theorem State.decAbs_reachable (st : State) (hw : st.wellFormed) :
    ∃ n mid, StepsWith decAbsPhase st n mid ∧ (∀ q ∈ mid.pending, q.solReady) := by
  induction st using (_root_.measure (fun s : State => weight s.pending)).wf.induction with
  | h st ih =>
    rcases ready_or_pending st.pending with all | ⟨q,hq,notReady⟩
    · exact ⟨0,st,.refl _,all⟩
    · obtain ⟨next,step,lt,_,same⟩ := st.pending_progress_three_phases hw q hq
      obtain ⟨n,mid,tail,ready⟩ := ih next lt step.preservesWellFormed
      exact ⟨n+1,mid,.cons step ⟨lt,same notReady⟩ tail,ready⟩

/-- Starting with only Sol-ready pending AUPs, exhaust Sol without
performing Dec, Abs or Mer. -/
theorem State.sol_reachable (st : State) (hw : st.wellFormed)
    (ready : ∀ q ∈ st.pending, q.solReady) :
    ∃ n mid, StepsWith solPhase st n mid ∧ mid.pending = [] := by
  induction st using (_root_.measure (fun s : State => weight s.pending)).wf.induction with
  | h st ih =>
    cases e : st.pending with
    | nil => exact ⟨0,st,.refl _,e⟩
    | cons q qs =>
      have hq : q ∈ st.pending := e ▸ List.mem_cons_self
      obtain ⟨next,step,lt,hsol,_⟩ := st.pending_progress_three_phases hw q hq
      obtain ⟨size,sub⟩ := hsol (ready q hq)
      obtain ⟨n,mid,tail,empty⟩ := ih next lt step.preservesWellFormed
        (fun r hr => ready r (sub r hr))
      exact ⟨n+1,mid,.cons step ⟨size,lt⟩ tail,empty⟩

theorem State.three_phase_reachable (st : State) (hw : st.wellFormed) :
    ∃ m n k u v final,
      StepsWith decAbsPhase st m u ∧ (∀ q ∈ u.pending, q.solReady) ∧
      StepsWith solPhase u n v ∧ v.pending = [] ∧
      StepsWith mergePhase v k final ∧ final.terminal := by
  obtain ⟨m,u,da,ready⟩ := st.decAbs_reachable hw
  obtain ⟨n,v,sol,empty⟩ := u.sol_reachable (da.steps.preservesWellFormed hw) ready
  obtain ⟨k,final,mer,_,terminal⟩ := v.merge_reachable
    (sol.steps.preservesWellFormed (da.steps.preservesWellFormed hw)) empty
  exact ⟨m,n,k,u,v,final,da,ready,sol,empty,mer,terminal⟩

/-- Lemma 1: every terminal derivation has an equivalent actual
three-phase derivation, with Dec/Abs exhausted before Sol, and Mer
only after the pending collection is empty. Equivalence is of
the resulting initial generalization, not syntactic state equality. -/
theorem lemma_one (q : AUP) (qw : q.wellFormed) (fresh : q.generalizer ∉ q.variables)
    (s : State) (n : Nat) (h : Steps ⟨[q],[],[]⟩ n s) (hs : s.terminal) :
    ∃ m k l u v final,
      StepsWith decAbsPhase ⟨[q],[],[]⟩ m u ∧ (∀ q ∈ u.pending, q.solReady) ∧
      StepsWith solPhase u k v ∧ v.pending = [] ∧
      StepsWith mergePhase v l final ∧ final.terminal ∧
      GeneralityEquivalent q.metaType (s.subst.apply q.generalizer)
        (final.subst.apply q.generalizer) := by
  obtain ⟨m,k,l,u,v,final,da,ready,sol,empty,mer,terminal⟩ :=
    (⟨[q],[],[]⟩ : State).three_phase_reachable (singleton_initial_wellFormed q qw fresh)
  have all := (da.steps.append sol.steps).append mer.steps
  exact ⟨m,k,l,u,v,final,da,ready,sol,empty,mer,terminal,
    theorem_four q qw fresh s final n (m+k+l) h all hs terminal⟩

/-- Dec/Abs phase preserves the store exactly. -/
theorem StepsWith.decAbs_store_eq {s t : State} {n : Nat} (h : StepsWith decAbsPhase s n t) :
    t.store = s.store := by
  induction h with
  | refl => rfl
  | cons h phase tail ih => exact ih.trans phase.2

/-- Pending input weight is nonincreasing in the first phase. -/
theorem StepsWith.decAbs_weight_le {s t : State} {n : Nat} (h : StepsWith decAbsPhase s n t) :
    weight t.pending ≤ weight s.pending := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons h phase tail ih => exact Nat.le_trans ih (Nat.le_of_lt phase.1)

/-- In this size measure each Sol step moves its full input weight
from the pending collection into the store, without duplication. -/
theorem Step.solPhase_total_weight {s t : State} (h : Step s t) (p : solPhase s t) :
    weight t.pending + weight t.store = weight s.pending + weight s.store := by
  cases h with
  | dec => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) p.1)
  | abs => exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) p.1)
  | sol q rest Y b wf perm ty cl fr yty =>
    have e := weight_perm perm
    simp only [weight_cons] at e ⊢
    rw [sol_weight]
    omega
  | mer q r rest f wf perm mat =>
    have e := perm.length_eq
    have e' := p.1
    simp only [List.length_cons] at e e'
    omega

theorem StepsWith.sol_total_weight {s t : State} {n : Nat} (h : StepsWith solPhase s n t) :
    weight t.pending + weight t.store = weight s.pending + weight s.store := by
  induction h with
  | refl => rfl
  | cons h p tail ih => exact ih.trans (h.solPhase_total_weight p)

/-- The paper's phase-size estimates, independent of representation
cost: phase 1's residual input size is bounded by the initial pair,
and phase 2 transfers exactly this input size to its store. -/
theorem phase_input_sizes (q : AUP) {u v : State} {m n : Nat}
    (da : StepsWith decAbsPhase ⟨[q],[],[]⟩ m u)
    (sol : StepsWith solPhase u n v) (empty : v.pending = []) :
    weight u.pending ≤ q.weight ∧ weight v.store = weight u.pending := by
  have a := da.decAbs_weight_le
  have b := da.decAbs_store_eq
  have c := sol.sol_total_weight
  change u.store = [] at b
  rw [empty,b] at c
  simp [weight] at a c
  exact ⟨a,c⟩

end Papers.higher_order_pattern_anti_unification
