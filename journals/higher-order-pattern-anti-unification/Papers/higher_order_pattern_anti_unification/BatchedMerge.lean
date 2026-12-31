module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 6.
Partition integrity and actual batched Mer derivations.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.Indexed

public section
namespace Papers.higher_order_pattern_anti_unification

variable {α : Type}

/-- Multiset of labels represented by a trie, in node/left/right order. -/
@[expose] def BitTrie.allLabels : BitTrie α → List α
  | .empty => []
  | .node labels l r => labels ++ l.allLabels ++ r.allLabels

theorem BitTrie.insert_allLabels_perm (t : BitTrie α) (key : List Bool) (label : α) :
    (t.insert key label).1.allLabels.Perm (label :: t.allLabels) := by
  induction key generalizing t with
  | nil => cases t <;> exact .refl _
  | cons b ks ih =>
    cases b <;> cases t <;> simp only [BitTrie.insert,
      BitTrie.allLabels,List.nil_append,List.append_nil]
    · exact ih _
    · rename_i labels l r
      have p := (ih l).append_right r.allLabels |>.append_left labels
      simpa [List.append_assoc] using p.trans List.perm_middle
    · exact ih _
    · rename_i labels l r
      have p := (ih r).append_left (labels ++ l.allLabels)
      exact p.trans List.perm_middle

theorem BitTrie.insertAll_allLabels_perm (t : BitTrie α) (xs : List (List Bool × α)) :
    (t.insertAll xs).1.allLabels.Perm (xs.map Prod.snd ++ t.allLabels) := by
  induction xs generalizing t with
  | nil => exact .refl _
  | cons p ps ih =>
    obtain ⟨key,label⟩ := p
    simp only [BitTrie.insertAll,List.map_cons,List.cons_append]
    have a := ih (t.insert key label).1
    have b := (t.insert_allLabels_perm key label).append_left (ps.map Prod.snd)
    exact (a.trans b).trans List.perm_middle

theorem BitTrie.collect_flatten_perm (t : BitTrie α) (acc : List (List α)) :
    (t.collect acc).1.flatten.Perm (t.allLabels ++ acc.flatten) := by
  induction t generalizing acc with
  | empty => exact .refl _
  | node labels l r ihl ihr =>
    simp only [BitTrie.collect,BitTrie.allLabels]
    let acc' := if labels.isEmpty then acc else labels :: acc
    have ha : acc'.flatten = labels ++ acc.flatten := by
      cases labels <;> rfl
    have a := ihr (l.collect acc').1
    have b := (ihl acc').append_left r.allLabels
    rw [ha] at b
    have c := a.trans b
    exact c.trans (by
      have p := (List.perm_append_comm (l₁ := r.allLabels) (l₂ :=
        l.allLabels ++ labels)).append_right acc.flatten
      have q := ((List.perm_append_comm (l₁ := l.allLabels) (l₂ :=
        labels)).append_right r.allLabels).append_right acc.flatten
      simpa only [List.append_assoc] using p.trans q)

theorem bitGroups_partition (xs : List (List Bool × α)) :
    (bitGroups xs).1.flatten.Perm (xs.map Prod.snd) := by
  unfold bitGroups
  have a := ((BitTrie.empty : BitTrie α).insertAll xs).1.collect_flatten_perm []
  simp only [List.flatten_nil,List.append_nil] at a
  exact a.trans (by
    simpa [BitTrie.allLabels] using (BitTrie.empty : BitTrie α).insertAll_allLabels_perm xs)

theorem State.groupedStore_partition (st : State) (enc : WordEncoding) :
    (st.groupedStore enc).1.flatten.Perm st.store := by
  unfold State.groupedStore
  simpa [List.map_map,Function.comp_def] using
    bitGroups_partition (st.store.map fun q => (q.mergeBits enc,q))

theorem groupedStore_member {st : State} {enc : WordEncoding} {g : List AUP}
    (hg : g ∈ (st.groupedStore enc).1) {q : AUP} (hq : q ∈ g) : q ∈ st.store :=
  (st.groupedStore_partition enc).mem_iff.mp (List.mem_flatten.mpr ⟨g,hg,hq⟩)

theorem groupedStore_keys {st : State} {enc : WordEncoding}
    (covers : ∀ q ∈ st.store, ∀ t ∈ mergeTokens q.mergeKey, t ∈ enc.alphabet)
    {g : List AUP} (hg : g ∈ (st.groupedStore enc).1)
    {q r : AUP} (hq : q ∈ g) (hr : r ∈ g) : q.mergeKey = r.mergeKey := by
  obtain ⟨k,e,_⟩ := (st.groupedStore_exact enc g).mp hg
  have hq' := hq
  have hr' := hr
  rw [← e] at hq' hr'
  have qe := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hq')).2
  have re := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hr')).2
  exact (q.mergeBits_iff r enc (covers q (groupedStore_member hg hq))
    (covers r (groupedStore_member hg hr))).mp (qe.trans re.symm)

/-- A single group is merged against its first representative, never
retesting unrelated group keys. This executable reference still uses
the paper's relational substitution representation. -/
@[expose] def mergeGroup (q : AUP) (rest : List AUP) (st : State) : List AUP → Option State
  | [] => some st
  | r :: rs => do
    let π ← mergeMatcher q r
    let next : State := ⟨st.pending,q :: rs ++ rest,
      st.subst.comp [(r.generalizer,q.mergeImage r π.apply)]⟩
    mergeGroup q rest next rs

/-- Executing a group of exactly matching stored classes succeeds
and is a sequence of actual Mer rules, one per removed AUP. -/
theorem mergeGroup_correct (q : AUP) (rs rest : List AUP) (st : State)
    (hw : st.wellFormed) (hs : st.scoped) (empty : st.pending = [])
    (perm : st.store.Perm (q :: rs ++ rest))
    (keys : ∀ r ∈ rs, q.mergeKey = r.mergeKey) :
    ∃ final, mergeGroup q rest st rs = some final ∧
      StepsWith mergePhase st rs.length final ∧ final.pending = [] ∧
      final.store.Perm (q :: rest) := by
  induction rs generalizing st with
  | nil => exact ⟨st,rfl,.refl _,empty,perm⟩
  | cons r rs ih =>
    have hq : q ∈ st.store := perm.mem_iff.mpr List.mem_cons_self
    have hr : r ∈ st.store := perm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨f,hf⟩ := (store_mergeKey_iff st hw hs q r hq hr).mp (keys r List.mem_cons_self)
    have present : ∀ v ∈ q.args, v ∈ occurrences (Problem.left [(q.left,
      r.left),(q.right,r.right)]) := by
      intro v hv
      simpa [occurrences,Problem.left] using store_args_present st hw q hq v hv
    obtain ⟨π,e,_⟩ := matcher_complete q.args r.args _ f present hf
    have eq : mergeMatcher q r = some π := e
    let next : State := ⟨st.pending,q :: rs ++ rest,
      st.subst.comp [(r.generalizer,q.mergeImage r π.apply)]⟩
    have fresh := run_active_no_arg st hw q q (List.mem_append_right _ hq)
      (List.mem_append_right _ hq)
    have step : Step st next := by
      have hmat := matcher_sound _ _ _ _ e
      have h := Step.mer st q r (rs ++ rest) π.apply hw perm hmat
      rw [← q.mergeImage_eq r π.apply hmat fresh] at h
      exact h
    have ne : next.pending = [] := empty
    obtain ⟨final,run,tail,ef,pf⟩ := ih next step.preservesWellFormed (step.preservesScoped hs)
      ne (.refl _) (fun p hp => keys p (List.mem_cons_of_mem _ hp))
    refine ⟨final,?_,.cons step ⟨empty,ne⟩ tail,ef,pf⟩
    rw [mergeGroup,eq]
    exact run

/-- One representative per nonempty group. -/
@[expose] def representatives (groups : List (List AUP)) : List AUP :=
  groups.filterMap List.head?

/-- Execute the batch plan: process each group's tail against its
representative, then retain the representative without scanning
other classes. -/
@[expose] def mergeGroups (kept : List AUP) (st : State) : List (List AUP) → Option State
  | [] => some st
  | [] :: gs => mergeGroups kept st gs
  | (q :: rs) :: gs => do
    let next ← mergeGroup q (gs.flatten ++ kept) st rs
    mergeGroups (q :: kept) next gs

/-- Count removed AUPs in the group plan. -/
@[expose] def removedCount (groups : List (List AUP)) : Nat :=
  (groups.map (fun g => g.length-1)).sum

theorem StepsWith.append {P : State → State → Prop} {s t u : State} {n m : Nat}
    (h : StepsWith P s n t) (g : StepsWith P t m u) : StepsWith P s (n+m) u := by
  induction h with
  | refl s => simpa using g
  | cons step phase tail ih =>
    have all := StepsWith.cons step phase (ih g)
    simpa [Nat.add_assoc,Nat.add_comm 1 m] using all

/-- Batch execution succeeds for every correctly classified partition
and follows exactly one real Mer transition per discarded AUP. -/
theorem mergeGroups_correct (groups : List (List AUP)) (kept : List AUP) (st : State)
    (hw : st.wellFormed) (hs : st.scoped) (empty : st.pending = [])
    (perm : st.store.Perm (groups.flatten ++ kept))
    (keys : ∀ g ∈ groups, ∀ q ∈ g, ∀ r ∈ g, q.mergeKey = r.mergeKey) :
    ∃ final, mergeGroups kept st groups = some final ∧
      StepsWith mergePhase st (removedCount groups) final ∧ final.pending = [] ∧
      final.store.Perm (representatives groups ++ kept) := by
  induction groups generalizing st kept with
  | nil => exact ⟨st,rfl,.refl _,empty,perm⟩
  | cons g gs ih =>
    cases g with
    | nil =>
      simpa [mergeGroups,removedCount,representatives,List.filterMap_cons]
        using ih kept st hw hs empty perm (fun g hg => keys g (List.mem_cons_of_mem _ hg))
    | cons q rs =>
      have perm' : st.store.Perm (q :: rs ++ (gs.flatten ++ kept)) := by
        simpa only [List.flatten_cons,List.cons_append,List.append_assoc] using perm
      obtain ⟨next,run,phase,ne,np⟩ := mergeGroup_correct q rs
        (gs.flatten ++ kept) st hw hs empty perm'
        (fun r hr => keys _ List.mem_cons_self q List.mem_cons_self r (List.mem_cons_of_mem _ hr))
      have np' : next.store.Perm (gs.flatten ++ q :: kept) := by
        exact np.trans List.perm_middle.symm
      obtain ⟨final,done,tail,ef,pf⟩ := ih (q :: kept) next
        (phase.steps.preservesWellFormed hw) (phase.steps.preservesScoped hs) ne np'
        (fun g hg => keys g (List.mem_cons_of_mem _ hg))
      have all := phase.append tail
      refine ⟨final,?_,?_,ef,?_⟩
      · rw [mergeGroups,run]
        exact done
      · simpa [removedCount] using all
      · change final.store.Perm (q :: representatives gs ++ kept)
        exact pf.trans List.perm_middle

theorem AUP.nodup_of_generalizers (qs : List AUP) (nd : (qs.map AUP.generalizer).Nodup) :
    qs.Nodup := by
  induction qs with
  | nil => exact List.nodup_nil
  | cons q qs ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun h => hn (List.mem_map.mpr ⟨q,h,rfl⟩),ih hnd⟩

theorem State.groupedStore_complete_class (st : State) (enc : WordEncoding)
    (covers : ∀ q ∈ st.store, ∀ t ∈ mergeTokens q.mergeKey, t ∈ enc.alphabet)
    {g : List AUP} (hg : g ∈ (st.groupedStore enc).1)
    {q r : AUP} (hq : q ∈ st.store) (hr : r ∈ g) (eq : q.mergeKey = r.mergeKey) :
    q ∈ g := by
  obtain ⟨k,e,_⟩ := (st.groupedStore_exact enc g).mp hg
  rw [← e] at hr ⊢
  have re := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hr)).2
  have qe := (q.mergeBits_iff r enc (covers q hq) (covers r
    (groupedStore_member hg (e ▸ hr)))).mpr eq
  exact List.mem_reverse.mpr (List.mem_filter.mpr ⟨hq,decide_eq_true (qe.trans re)⟩)

/-- Distinct representatives have distinct keys, because the groups
are whole key classes and their flattened labels contain no duplicates. -/
theorem representative_keys_nodup (groups : List (List AUP)) (nd : groups.flatten.Nodup)
    (complete : ∀ g ∈ groups, ∀ r ∈ g, ∀ q ∈ groups.flatten,
      q.mergeKey = r.mergeKey → q ∈ g) :
    ((representatives groups).map AUP.mergeKey).Nodup := by
  induction groups with
  | nil => exact List.nodup_nil
  | cons g gs ih =>
    have ⟨hnd,tail,disjoint⟩ := List.nodup_append.mp nd
    have tailnd := ih tail (fun g hg r hr q hq eq =>
      complete g (List.mem_cons_of_mem _ hg) r hr q (List.mem_append_right _ hq) eq)
    cases g with
    | nil => exact tailnd
    | cons q rs =>
      apply List.nodup_cons.mpr
      refine ⟨?_,tailnd⟩
      intro hm
      obtain ⟨r,hr,e⟩ := List.mem_map.mp hm
      obtain ⟨g,hg,he⟩ := List.mem_filterMap.mp hr
      obtain ⟨rrest,eq⟩ := List.head?_eq_some_iff.mp he
      have rq : r ∈ g := eq ▸ List.mem_cons_self
      have qg := complete g (List.mem_cons_of_mem _ hg) r rq q
        (List.mem_append_left _ List.mem_cons_self) e.symm
      exact disjoint q List.mem_cons_self q (List.mem_flatten.mpr ⟨g,hg,qg⟩) rfl

/-- One probe compares one typed token, regardless of payload size.
Return the first rank (length on absence) and actual probes together. -/
@[expose] def rankScan (t : KeyToken) : List KeyToken → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    if x = t then (0, 1) else
      let r := rankScan t xs
      (r.1 + 1, r.2 + 1)

theorem rankScan_spec (t : KeyToken) (xs : List KeyToken) :
    (rankScan t xs).1 = xs.findIdx (fun x => decide (x = t)) ∧
    (rankScan t xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    by_cases h : x = t
    · simp [rankScan, List.findIdx_cons, h]
    · simp [rankScan, List.findIdx_cons, h, ih.1, ih.2]

/-- The cost of a successful search includes the matching cell itself. -/
theorem rankScan_hit (t : KeyToken) (xs : List KeyToken) (h : t ∈ xs) :
    (rankScan t xs).2 = (rankScan t xs).1 + 1 := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases e : x = t
    · simp [rankScan, e]
    · have m := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simp [rankScan, e, ih m]

/-- Emit a whole word from one lookup, sharing the rank across bit positions. -/
@[expose] def rankedWords (a : List KeyToken) (w : Nat) :
    List KeyToken → List Bool × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r := rankScan x a
    let v := BitVec.ofNat w r.1
    let rest := rankedWords a w xs
    (List.ofFn (fun i : Fin w => v.getLsbD i) ++ rest.1, r.2 + rest.2)

theorem rankedWords_spec (a ts : List KeyToken) :
    let out := rankedWords a (a.length.log2 + 1) ts
    out.1 = (WordEncoding.ofAlphabet a).words ts ∧ out.2 ≤ ts.length * a.length := by
  induction ts with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨eq, le⟩ := ih
    constructor
    · simp only [rankedWords, eq, (rankScan_spec x a).1, WordEncoding.words,
        List.flatMap_cons, WordEncoding.ofAlphabet]
    · simp only [rankedWords, List.length_cons, Nat.succ_mul]
      have h := (rankScan_spec x a).2
      omega

/-- A new leading token adds exactly one comparison to every miss past it. -/
theorem rankedWords_skip (x : KeyToken) (a ts : List KeyToken) (w : Nat) (h : x ∉ ts) :
    (rankedWords (x :: a) w ts).2 = (rankedWords a w ts).2 + ts.length := by
  induction ts with
  | nil => rfl
  | cons y ys ih =>
    have ne : x ≠ y := fun e => h (List.mem_cons.mpr (.inl e))
    have rest := ih (fun m => h (List.mem_cons.mpr (.inr m)))
    simp only [rankedWords, rankScan, ite_eq_right ne, List.length_cons] at *
    omega

/-- Exact triangular comparison count for encoding a duplicate-free vocabulary
against itself. This diagnoses the reference ranker on token streams, without
asserting that all such streams arise from reachable stores. -/
theorem rankedWords_distinct (a : List KeyToken) (w : Nat) (h : a.Nodup) :
    2 * (rankedWords a w a).2 = a.length * (a.length + 1) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, nd⟩ := List.nodup_cons.mp h
    have prev := ih nd
    have one : (rankScan x (x :: xs)).2 = 1 := by simp [rankScan]
    simp only [rankedWords, one]
    change 2 * (1 + (rankedWords (x :: xs) w xs).2) =
      (xs.length + 1) * (xs.length + 1 + 1)
    rw [rankedWords_skip x xs xs w hx, Nat.succ_mul xs.length,
      Nat.mul_succ xs.length (xs.length + 1)]
    omega

/-- Compute the canonical token sequence once per equation for reuse in
both the alphabet and the encoding pass. -/
@[expose] def rows (qs : List AUP) : List (List KeyToken × AUP) :=
  qs.map fun q => (mergeTokens q.mergeKey, q)

/-- Encode cached rows, accumulating token comparisons separately from trie visits. -/
@[expose] def rankRows (a : List KeyToken) (w : Nat) :
    List (List KeyToken × AUP) → List (List Bool × AUP) × Nat
  | [] => ([], 0)
  | (ts, q) :: rest =>
    let bits := rankedWords a w ts
    let tail := rankRows a w rest
    ((bits.1, q) :: tail.1, bits.2 + tail.2)

theorem rankRows_spec (a : List KeyToken) (qs : List AUP) :
    let out := rankRows a (a.length.log2 + 1) (rows qs)
    out.1 = qs.map (fun q => (q.mergeBits (.ofAlphabet a), q)) ∧
    out.2 ≤ ((rows qs).flatMap Prod.fst).length * a.length := by
  induction qs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨eq, le⟩ := ih
    obtain ⟨same, cost⟩ := rankedWords_spec a (mergeTokens q.mergeKey)
    simp only [rows, List.map_cons, rankRows, List.flatMap_cons, List.length_append,
      Nat.add_mul] at *
    refine ⟨?_, Nat.add_le_add cost le⟩
    rw [same, eq]
    rfl

/-- Reference scan classification, instrumented with rank probes. -/
@[expose] def State.rankGroups (st : State) : (List (List AUP) × Nat) × Nat :=
  let rs := rows st.store
  let a := rs.flatMap Prod.fst
  let r := rankRows a (a.length.log2 + 1) rs
  (bitGroups r.1, r.2)

theorem State.rankGroups_spec (st : State) :
    st.rankGroups.1 = st.groupedStoreConcrete ∧
    st.rankGroups.2 ≤ (5 * weight st.store) * (5 * weight st.store) := by
  have a : (rows st.store).flatMap Prod.fst = st.keyAlphabet := by
    simp [rows, List.flatMap_map, State.keyAlphabet]
  unfold State.rankGroups
  simp only [a]
  obtain ⟨eq, le⟩ := rankRows_spec st.keyAlphabet st.store
  rw [a] at le
  exact ⟨congrArg bitGroups eq, Nat.le_trans le (Nat.mul_le_mul st.keyAlphabet_length_le
    st.keyAlphabet_length_le)⟩

namespace Indexed

/-- Emit all bit rows from one dictionary and count all lookup visits. -/
@[expose] def encodeRows (d : BitTrie (List Bool)) :
    List (List KeyToken × AUP) → List (List Bool × AUP) × Nat
  | [] => ([], 0)
  | (ts, q) :: rs =>
    let h := emit d ts
    let t := encodeRows d rs
    ((h.1, q) :: t.1, h.2 + t.2)

theorem encodeRows_spec (a : List KeyToken) (qs : List AUP)
    (cov : ∀ q ∈ qs, ∀ t ∈ mergeTokens q.mergeKey, t ∈ a) :
    encodeRows (build (a.length.log2 + 1) 0 a).1 (rows qs) =
      (qs.map (fun q => (q.mergeBits (.ofAlphabet a), q)),
        volume ((rows qs).flatMap Prod.fst)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have e := ih (fun r m => cov r (List.mem_cons_of_mem _ m))
    have h := emit_spec a _ (cov q List.mem_cons_self)
    simp only [rows, List.map_cons, encodeRows, List.flatMap_cons] at *
    rw [h, e]
    simp [volume, AUP.mergeBits]

end Indexed

/-- Build the dictionary once for the store, then share it across all rows. -/
@[expose] def State.indexGroups (st : State) : (List (List AUP) × Nat) × Nat :=
  let rs := rows st.store
  let a := rs.flatMap Prod.fst
  let d := Indexed.build (a.length.log2 + 1) 0 a
  let r := Indexed.encodeRows d.1 rs
  (bitGroups r.1, d.2 + r.2)

theorem State.indexGroups_spec (st : State) :
    st.indexGroups = (st.groupedStoreConcrete, 2 * Indexed.volume st.keyAlphabet) := by
  have a : (rows st.store).flatMap Prod.fst = st.keyAlphabet := by
    simp [rows, List.flatMap_map, State.keyAlphabet]
  unfold State.indexGroups
  simp only [a]
  rw [Indexed.encodeRows_spec st.keyAlphabet st.store st.keyEncoding_covers,
    Indexed.build_visits, a, Nat.two_mul]
  rfl

/-- Dictionary and grouping trie visits only. This excludes preparing keys,
constructing rank words and executing the substitutions. -/
theorem State.indexGroups_visits (st : State) :
    st.indexGroups.2 + st.indexGroups.1.2 ≤ 2 * Indexed.volume st.keyAlphabet +
      (3 * (st.keyEncoding.width * (5 * weight st.store) + st.store.length) + 1) := by
  rw [st.indexGroups_spec]
  exact Nat.add_le_add_left (st.groupedStore_visits_bound st.keyEncoding) _

/-- Shared slices of the most recently changed store. The suffix is kept
as a list of groups until the final state is requested. -/
structure StoreView where
  /-- Remaining current class, or the initial store. -/
  front : List AUP
  /-- Classes yet to be processed at the last removal. -/
  later : List (List AUP)
  /-- Earlier representatives in reverse order. -/
  kept : List AUP

/-- Reconstruct the final store in the order of the relational executor. -/
@[expose] def StoreView.expand (v : StoreView) := v.front ++ (v.later.flatten ++ v.kept)

/-- Each link points to the retained and discarded AUPs and records their
computed permutation. No intermediate substitution or store is expanded. -/
structure MerLink where
  /-- Retained representative. -/
  target : AUP
  /-- Eliminated disagreement. -/
  source : AUP
  /-- Matcher computed for this pair. -/
  perm : Permutation

/-- Interpret one link as a singleton substitution update. -/
@[expose] def MerLink.apply (l : MerLink) (s : FiniteSubstitution) : FiniteSubstitution :=
  s.comp [(l.source.generalizer, l.target.mergeImage l.source l.perm.apply)]

/-- Deferred store and substitution updates for the entire Mer phase. -/
structure MerPlan where
  /-- Last store update. -/
  view : StoreView
  /-- Substitution updates, newest first. -/
  links : List MerLink

/-- Materialize the final store and apply the links in execution order. -/
@[expose] def MerPlan.expand (st : State) (p : MerPlan) : State :=
  ⟨st.pending, p.view.expand, p.links.foldr MerLink.apply st.subst⟩

/-- Record one link per removal, retaining the shared suffix. -/
@[expose] def planGroup (q : AUP) (later : List (List AUP)) (kept : List AUP) :
    MerPlan → List AUP → Option MerPlan
  | p, [] => some p
  | p, r :: rs => do
    let π ← mergeMatcher q r
    planGroup q later kept ⟨⟨q :: rs, later, kept⟩, ⟨q, r, π⟩ :: p.links⟩ rs

/-- Thread the plan through the classes, retaining each first member. -/
@[expose] def planGroups : List AUP → MerPlan → List (List AUP) → Option MerPlan
  | _, p, [] => some p
  | kept, p, [] :: gs => planGroups kept p gs
  | kept, p, (q :: rs) :: gs => do
    let next ← planGroup q gs kept p rs
    planGroups (q :: kept) next gs

theorem planGroup_expand (st : State) (q : AUP) (later : List (List AUP))
    (kept : List AUP) (p : MerPlan) (rs : List AUP) :
    (planGroup q later kept p rs).map (MerPlan.expand st) =
      mergeGroup q (later.flatten ++ kept) (MerPlan.expand st p) rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rw [planGroup, mergeGroup]
    cases mergeMatcher q r with
    | none => rfl
    | some π => exact ih ⟨⟨q :: rs, later, kept⟩, ⟨q, r, π⟩ :: p.links⟩

theorem planGroups_expand (st : State) (kept : List AUP) (p : MerPlan)
    (gs : List (List AUP)) :
    (planGroups kept p gs).map (MerPlan.expand st) =
      mergeGroups kept (MerPlan.expand st p) gs := by
  induction gs generalizing p kept with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | nil => exact ih kept p
    | cons q rs =>
      rw [planGroups, mergeGroups, ← planGroup_expand]
      cases planGroup q gs kept p rs with
      | none => rfl
      | some next => exact ih (q :: kept) next

theorem planGroup_length (q : AUP) (later : List (List AUP)) (kept : List AUP)
    (p : MerPlan) (rs : List AUP) (out : MerPlan)
    (run : planGroup q later kept p rs = some out) :
    out.links.length = rs.length + p.links.length := by
  induction rs generalizing p with
  | nil => cases run; simp
  | cons r rs ih =>
    rw [planGroup] at run
    cases h : mergeMatcher q r with
    | none => rw [h] at run; cases run
    | some π =>
      rw [h] at run
      have eq := ih ⟨⟨q :: rs, later, kept⟩, ⟨q, r, π⟩ :: p.links⟩ run
      simpa [Nat.succ_add, Nat.add_assoc] using eq

theorem planGroups_length (kept : List AUP) (p : MerPlan) (gs : List (List AUP))
    (out : MerPlan) (run : planGroups kept p gs = some out) :
    out.links.length = removedCount gs + p.links.length := by
  induction gs generalizing kept p with
  | nil => cases run; simp [removedCount]
  | cons g gs ih =>
    cases g with
    | nil => simpa [removedCount] using ih kept p run
    | cons q rs =>
      rw [planGroups] at run
      cases h : planGroup q gs kept p rs with
      | none => rw [h] at run; cases run
      | some next =>
        rw [h] at run
        rw [ih (q :: kept) next run, planGroup_length _ _ _ _ _ _ h]
        simp [removedCount, Nat.add_assoc, Nat.add_left_comm]

/-- Compute the residual store view and substitution links after Sol. -/
@[expose] def State.merPlan (st : State) :=
  planGroups [] ⟨⟨st.store, [], []⟩, []⟩ st.indexGroups.1.1

theorem State.merPlan_length (st : State) (p : MerPlan) (run : st.merPlan = some p) :
    p.links.length = removedCount st.groupedStoreConcrete.1 := by
  unfold State.merPlan at run
  rw [st.indexGroups_spec] at run
  exact planGroups_length _ _ _ _ run

theorem State.merPlan_expand (st : State) :
    st.merPlan.map (MerPlan.expand st) = mergeGroups [] st st.indexGroups.1.1 := by
  unfold State.merPlan
  rw [planGroups_expand]
  simp [MerPlan.expand, StoreView.expand]

/-- Batch the concrete, finite-vocabulary trie classification and
execute each group's removals. -/
@[expose] def State.mergeBatched (st : State) : Option State :=
  st.merPlan.map (MerPlan.expand st)

/-- Functional part of Lemma 6: executable grouping and batch removal
yield an actual saturated Mer derivation, with one representative
per key. This does not assert a linear execution cost for the reference
list-based substitutions or matcher. -/
theorem State.mergeBatched_correct (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (empty : st.pending = []) :
    ∃ final, st.mergeBatched = some final ∧
      StepsWith mergePhase st (removedCount st.groupedStoreConcrete.1) final ∧
      final.terminal ∧ final.store.Perm (representatives st.groupedStoreConcrete.1) := by
  let gs := st.groupedStoreConcrete.1
  let enc := st.keyEncoding
  have perm : gs.flatten.Perm st.store := st.groupedStore_partition enc
  have ndg : (st.store.map AUP.generalizer).Nodup := by
    simpa [State.problems,empty] using hw.2.1
  have nd := perm.nodup_iff.mpr (AUP.nodup_of_generalizers _ ndg)
  have keys : ∀ g ∈ gs, ∀ q ∈ g, ∀ r ∈ g, q.mergeKey = r.mergeKey :=
    fun g hg q hq r hr => groupedStore_keys st.keyEncoding_covers hg hq hr
  have complete : ∀ g ∈ gs, ∀ r ∈ g, ∀ q ∈ gs.flatten, q.mergeKey = r.mergeKey → q ∈ g :=
    fun g hg r hr q hq eq => st.groupedStore_complete_class enc st.keyEncoding_covers hg
      (perm.mem_iff.mp hq) hr eq
  have distinct := representative_keys_nodup gs nd complete
  obtain ⟨final,run,steps,ef,pf⟩ := mergeGroups_correct gs [] st hw hs empty
    (by simpa using perm.symm) keys
  have rep : final.store.Perm (representatives gs) := by simpa using pf
  have fn : (final.store.map AUP.mergeKey).Nodup := (rep.map _).nodup_iff.mpr distinct
  have fw := steps.steps.preservesWellFormed hw
  have fs := steps.steps.preservesScoped hs
  have sat : final.mergeSaturated := by
    intro q r rest f p hm
    have hq : q ∈ final.store := p.mem_iff.mpr List.mem_cons_self
    have hr : r ∈ final.store := p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    have eq := (store_mergeKey_iff final fw fs q r hq hr).mpr ⟨f,hm⟩
    have nn := (p.map AUP.mergeKey).nodup_iff.mp fn
    simp only [List.map_cons] at nn
    exact (List.nodup_cons.mp nn).1 (List.mem_cons.mpr (Or.inl eq))
  unfold State.mergeBatched
  rw [st.merPlan_expand, st.indexGroups_spec]
  exact ⟨final,run,steps,final.terminal_of_pending_empty ef sat,rep⟩

/-- The actual indexed planner succeeds on every scoped, well-formed
solved state. Its links correspond in number to the real Mer steps. -/
theorem State.merPlan_correct (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (empty : st.pending = []) :
    ∃ p, st.merPlan = some p ∧
      StepsWith mergePhase st p.links.length (MerPlan.expand st p) ∧
      (MerPlan.expand st p).terminal := by
  obtain ⟨final, run, steps, term, _⟩ := st.mergeBatched_correct hw hs empty
  unfold State.mergeBatched at run
  cases h : st.merPlan with
  | none => rw [h] at run; cases run
  | some p =>
    rw [h] at run
    cases run
    exact ⟨p, rfl, by rw [st.merPlan_length p h]; exact steps, term⟩

/-- AUPs discarded by the batch plan, with one tail per group. -/
@[expose] def discarded (groups : List (List AUP)) : List AUP :=
  groups.flatMap List.tail

theorem batch_weight_partition (groups : List (List AUP)) :
    weight groups.flatten = weight (representatives groups) + weight (discarded groups) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | nil =>
      change weight gs.flatten = weight (representatives gs) + weight (discarded gs)
      exact ih
    | cons q rs =>
      simp only [List.flatten_cons,List.cons_append,weight_cons,weight_append,
        representatives,List.filterMap_cons,List.head?_cons,
          discarded,List.flatMap_cons,List.tail_cons]
      change q.weight + (weight rs + weight gs.flatten) =
        q.weight + weight (representatives gs) + (weight rs + weight (discarded gs))
      rw [ih]
      omega

/-- Structural input weight of discarded disagreements is bounded by
the original store weight; there is one actual Mer per discarded
disagreement. The cost of materializing each Mer is a separate concern. -/
theorem State.batch_discarded_weight_le (st : State) :
    weight (discarded st.groupedStoreConcrete.1) ≤ weight st.store := by
  have e := batch_weight_partition st.groupedStoreConcrete.1
  have p := st.groupedStore_partition st.keyEncoding
  rw [← weight_perm p]
  change _ ≤ weight st.groupedStoreConcrete.1.flatten
  rw [e]
  exact Nat.le_add_left _ _

/-- The actual third-phase derivation transfers exactly the charged
removed-equation input weight out of the stored collection. -/
theorem State.mergeBatched_weight_eq (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (empty : st.pending = []) (final : State) (run : st.mergeBatched = some final) :
    weight st.store = weight final.store + weight (discarded st.groupedStoreConcrete.1) := by
  obtain ⟨f,eq,_,_,perm⟩ := st.mergeBatched_correct hw hs empty
  have e : f = final := Option.some.inj (eq.symm.trans run)
  subst f
  rw [← weight_perm (st.groupedStore_partition st.keyEncoding),
    batch_weight_partition,weight_perm perm]
  rfl

end Papers.higher_order_pattern_anti_unification
