module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
End-to-end word-input algorithm and shared-output correctness. -/
public import Papers.higher_order_pattern_anti_unification.WordRows
public import Papers.higher_order_pattern_anti_unification.Output

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- The ordered membership of a class fixes both the representative and
its full call descriptor, irrespective of the order among classes. -/
theorem unique_link (b : Batch) (j : Nat) (c d : Template)
    (hc : Link b j c) (hd : Link b j d) : c = d := by
  obtain ⟨q,r,hq,hr,_,pc,lc,_,ic,_⟩ := hc
  obtain ⟨u,v,hu,hv,_,pd,ld,_,id,_⟩ := hd
  have er := Option.some.inj (hv.symm.trans hr)
  subst v
  have ei := Option.some.inj (id.symm.trans ic)
  rw [ei] at hu
  have eq := Option.some.inj (hu.symm.trans hq)
  subst u
  have eb := Ty.base.inj (Option.some.inj (lc.hasType.symm.trans ld.hasType))
  have ep := pc.trans pd.symm
  cases c
  cases d
  simp only [Template.mk.injEq]
  exact ⟨ei.symm,eb,ep⟩

theorem slots_eq {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (xs : List KeyToken) :
    let b := batch t s
    let r := link b (groups xs b)
    r.1 = b.templates ∧ r.2 ≤ 20*(t.nodeSize+s.nodeSize)+2 := by
  let b := batch t s
  let gs := groups xs b
  have sub : ∀ g ∈ gs, g ∈ b.groups.1 := fun g => (groups_eq _ _ _).mp
  have all : Covered b gs (Array.replicate b.holes.length none) := by
    intro j hj
    obtain ⟨g,hg,m⟩ := groups_cover ht hs j _ (List.getElem?_eq_getElem hj)
    exact .inl ⟨g,(groups_eq _ _ _).mpr hg,m⟩
  obtain ⟨v,run,sz,ok⟩ := assign_spec ht hs gs sub
    (Array.replicate (measureWidth b.holes) 0) (by simp [b]) _ (by simp [b]) all
  obtain ⟨w,original,size,valid⟩ := templates_spec ht hs
  obtain ⟨same,cost⟩ := link_spec ht hs gs sub (groups_cost ht hs xs)
  have eq : v = w := by
    apply Array.ext (sz.trans size.symm)
    intro j hj hk
    have lt := Nat.lt_of_lt_of_eq hj sz
    obtain ⟨c,hc,linkC⟩ := (ok j lt).resolve_left (by simp)
    obtain ⟨d,hd,linkD⟩ := valid j lt
    rw [Array.getElem?_eq_getElem hj] at hc
    rw [Array.getElem?_eq_getElem hk] at hd
    exact Option.some.inj ((hc.trans (congrArg (some ∘ some) (unique_link b j c d linkC linkD)))
      |>.trans hd.symm)
  exact ⟨same.trans (run.trans ((congrArg some eq).trans original.symm)),cost⟩

/-- Run from pointer-labelled input trees through a shared solution.
Ingestion, rendering fresh names and η-expansion do not occur here. -/
@[expose] def run (x y : Ref) : Option Solution × Nat :=
  let batchResult := prepareWords x y
  let b := batchResult.1
  let rs := issue b batchResult.2
  let gs := Sparse.partition rs.1
  let slots := link b gs.1
  (slots.1.map (fun v => ⟨b.frame,b.holes,v⟩),b.visits + rs.2 + gs.2 + slots.2 + 1)

/-- Ingest an arbitrary typed syntax-tree pair, then run from word input.
The count returned by run covers only the latter part. -/
@[expose] def execute (t s : Term) : Option Solution × Nat :=
  let p := encode t s
  run p.1 p.2

theorem run_namespace (xs : List KeyToken) {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (covers : Covers xs t s) :
    let r := run (ref xs t) (ref xs s)
    r.1 = solve t s ∧ r.2 ≤ 128*(t.nodeSize+s.nodeSize)+4*xs.length+4 := by
  obtain ⟨eq,_⟩ := prepare_namespace xs t s covers
  obtain ⟨ids,ec⟩ := issue_namespace xs ht hs
  have bc := (batch_spec ht hs).2
  have pc := partition_namespace xs ht hs covers
  obtain ⟨slots,sc⟩ := slots_eq ht hs xs
  simp only [groups] at slots sc
  simp only [run,eq,ids,slots]
  constructor
  · dsimp only [solve]
    cases (batch t s).templates <;> rfl
  · omega

theorem run_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let p := encode t s
    let r := run p.1 p.2
    r.1 = solve t s ∧ r.2 ≤ 132*(t.nodeSize+s.nodeSize)+4 := by
  obtain ⟨eq,_⟩ := prepareWords_spec t s
  obtain ⟨ids,ec⟩ := issue_spec ht hs
  have bc := (batch_spec ht hs).2
  have pc := partition_bound ht hs
  obtain ⟨slots,sc⟩ := slots_eq ht hs (vocabulary t s)
  simp only [groups] at slots sc
  simp only [run,eq,ids,slots]
  constructor
  · dsimp only [solve]
    cases (batch t s).templates <;> rfl
  · omega

/-- Same-typed η-long β-normal inputs produce a compact least pattern
generalization with a linear word visit bound, before decoding. -/
theorem run_least {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let input := encode t s
    let result := run input.1 input.2
    result.2 ≤ 132*(t.nodeSize+s.nodeSize)+4 ∧
    ∃ (v : Solution) (p : Term), result.1 = some v ∧
      v.decode (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences)) = some p ∧
      Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨eq,cost⟩ := run_spec ht hs
  refine ⟨cost,?_⟩
  rw [eq]
  exact solve_least ht hs

end Papers.higher_order_pattern_anti_unification.Compact.Words
