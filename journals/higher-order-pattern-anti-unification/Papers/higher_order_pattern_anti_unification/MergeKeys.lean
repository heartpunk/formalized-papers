module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3 and
Lemma 4, canonical classification of actual stored disagreement pairs.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.OccurrenceAgreement

public section

namespace Papers.higher_order_pattern_anti_unification

/-- The typed canonical closure of a stored disagreement pair. One
first-occurrence order is used on the paired terms, not two separately
chosen orders. The result type is retained in the key. -/
@[expose] def AUP.mergeKey (q : AUP) : Ty × Term :=
  let t := paired q.result q.left q.right
  (q.result,close (selectedOrder q.args [t]) t)

/-- The exact scope invariant derives the freshness hypothesis required
by the corrected Lemma 4 for two actual stored AUPs. -/
theorem store_range_fresh (st : State) (hs : st.scoped)
    (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store) :
    ∀ v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences,
      v ∉ q.args → v ∉ r.args := by
  intro v hv no hm
  have ho : v ∈ st.opened := List.mem_flatMap.mpr
    ⟨r,List.mem_append_right _ hr,hm⟩
  apply no
  apply hs q (List.mem_append_right _ hq) v ho
  rcases List.mem_append.mp hv with hv | hv
  · exact List.mem_append_left _ (List.mem_append_right _ hv)
  · exact List.mem_append_right _ hv

theorem store_args_present (st : State) (hw : st.wellFormed) (q : AUP)
    (hq : q ∈ st.store) : ∀ v ∈ q.args, v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences := by
  intro v hv
  exact List.mem_append.mpr ((hw.2.2.2.2 q hq).2 v hv)

/-- On actual well-formed, scoped stored disagreements, equality of
canonical keys is equivalent to existence of one simultaneous matcher.
The additional Lemma 4 freshness premise follows from reachability. -/
theorem store_mergeKey_iff (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store) :
    q.mergeKey = r.mergeKey ↔
      ∃ f, PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f := by
  have qw := hw.1 q (List.mem_append_right _ hq)
  have rw := hw.1 r (List.mem_append_right _ hr)
  constructor
  · intro eq
    have ty : q.result = r.result := congrArg Prod.fst eq
    have key := congrArg Prod.snd eq
    unfold AUP.mergeKey at key
    simp only at key
    rw [← ty] at key
    have rl := rw.2.2.1
    have rr := rw.2.2.2
    rw [← ty] at rl rr
    exact (fresh_pair_closure_iff q.args r.args q.result q.left q.right r.left r.right
      qw.2.2.1 qw.2.2.2 rl rr
      (store_args_present st hw q hq) (store_args_present st hw r hr)
      (store_range_fresh st hs q r hq hr)).mpr key
  · rintro ⟨f,hf⟩
    have ty := mer_results_equal q r f qw rw hf
    have rl := rw.2.2.1
    have rr := rw.2.2.2
    rw [← ty] at rl rr
    have key := (fresh_pair_closure_iff q.args r.args q.result q.left q.right r.left r.right
      qw.2.2.1 qw.2.2.2 rl rr
      (store_args_present st hw q hq) (store_args_present st hw r hr)
      (store_range_fresh st hs q r hq hr)).mp ⟨f,hf⟩
    exact Prod.ext ty (by
      unfold AUP.mergeKey
      simp only
      rw [← ty]
      exact key)

private theorem select_member (qs : List AUP) (q : AUP) (hq : q ∈ qs) :
    ∃ rest, qs.Perm (q :: rest) := by
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with e | hq
    · subst p
      exact ⟨ps,.refl _⟩
    · obtain ⟨rs,he⟩ := ih hq
      exact ⟨p :: rs,(List.Perm.cons p he).trans (.swap _ _ _)⟩

private theorem select_pair (qs : List AUP) (q r : AUP)
    (hq : q ∈ qs) (hr : r ∈ qs) (ne : q ≠ r) :
    ∃ rest, qs.Perm (q :: r :: rest) := by
  obtain ⟨rest,p⟩ := select_member qs q hq
  rcases List.mem_cons.mp (p.mem_iff.mp hr) with e | hm
  · exact False.elim (ne e.symm)
  · obtain ⟨rs,pr⟩ := select_member rest r hm
    exact ⟨rs,p.trans (.cons q pr)⟩

/-- Saturation identifies each canonical disagreement key with at most
one stored AUP. This follows from the actual Mer rule, not a new
hypothesis that the final store is canonical. -/
theorem State.saturated_key_unique (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (sat : st.mergeSaturated) (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store)
    (he : q.mergeKey = r.mergeKey) : q = r := by
  by_cases ne : q = r
  · exact ne
  · obtain ⟨rest,hp⟩ := select_pair st.store q r hq hr ne
    obtain ⟨f,hf⟩ := (store_mergeKey_iff st hw hs q r hq hr).mp he
    exact False.elim (sat q r rest f hp hf)

/-- A saturated, reachable store admits exactly one representative of
each key present in the store. -/
theorem reachable_terminal_key_unique (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences)
    (final : State) (n : Nat) (h : Steps (initialState X a t s) n final)
    (terminal : final.terminal) :
    ∀ q r, q ∈ final.store → r ∈ final.store → q.mergeKey = r.mergeKey → q = r := by
  have hw := h.preservesWellFormed (initialState_wellFormed X a t s Xty ht hs ft fs)
  have hscope := h.preservesScoped (initial_scoped (initialAUP X a t s) rfl)
  exact final.saturated_key_unique hw hscope (final.terminal_mergeSaturated hw terminal)

end Papers.higher_order_pattern_anti_unification
