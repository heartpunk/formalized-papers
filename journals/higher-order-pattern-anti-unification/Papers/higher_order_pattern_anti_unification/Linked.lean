module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §6, third phase.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Linking the typed template of each class to the concrete frame holes. -/
public import Papers.higher_order_pattern_anti_unification.Calls

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

theorem measureWidth_valid (qs : List Hole) (q : Hole) (h : q ∈ qs) (i : Nat)
    (hi : i ∈ q.support) : i < measureWidth qs := by
  induction qs with
  | nil => cases h
  | cons r rs ih =>
    rw [measureWidth]
    rcases List.mem_cons.mp h with rfl | h
    · rw [show q.support = _ from q.indices_spec.1.symm] at hi
      exact Nat.lt_of_lt_of_le ((Sparse.extent_spec _).2 _ hi) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

theorem live_nodup (q : Hole) : (restrictTo q.ctx.length q.support).Nodup := by
  unfold restrictTo
  apply (List.reverse_perm _).nodup_iff.mpr
  have aux (n : Nat) : (List.range n).Nodup := by
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [List.range_succ,List.nodup_append]
      refine ⟨ih,by simp,?_⟩
      intro i hi j hj e
      have := List.mem_range.mp hi
      have := List.mem_singleton.mp hj
      omega
  exact (aux _).filter _

theorem group_hole {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (g : List Nat) (hg : g ∈ (batch t s).groups.1) (i : Nat) (hi : i ∈ g) :
    ∃ q, (batch t s).holes[i]? = some q := by
  obtain ⟨x,rfl,_⟩ := (groups_exact _ _).mp hg
  rw [exact_class,(batch_spec ht hs).1,List.getElem?_map] at hi
  cases e : (batch t s).holes[i]? with
  | none => rw [e] at hi; cases hi
  | some q => exact ⟨_,rfl⟩

theorem hole_info {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (q : Hole) (h : q ∈ (batch t s).holes) :
    q.scoped ∧ ∃ b, LongNormal q.ctx q.left (.base b) ∧ LongNormal q.ctx q.right (.base b) := by
  rw [batch_holes] at h
  have ok := (prepare_valid ht hs q h).2
  rw [q.indices_spec.1] at ok
  obtain ⟨_,_,_,_,_,_,_,hw,_,_,_,_,pairs,sol,pend,_⟩ := compile_inputs ht hs
  rw [pend,List.append_nil] at h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,b,tree⟩ := sol _ hz
  obtain ⟨hl,hr,_⟩ := tree.normal hw
  exact ⟨ok,b,hl,hr⟩

/-- The head row of the class of a signature, used in the proof of
coherence. No repeated lookup by signature occurs in the executor. -/
@[expose] def Batch.leader (b : Batch) (k : Signature) :=
  (Sparse.labels (digits k.tokens) (numberRows b.keys)).head?

/-- A valid link names an actual class representative, uses its narrowed
arguments, and yields a pattern of the type of both member inputs. -/
@[expose] def Link (b : Batch) (j : Nat) (c : Template) : Prop :=
  ∃ q r, b.holes[c.id]? = some q ∧ b.holes[j]? = some r ∧
    q.signature = r.signature ∧ c.params = specs q (restrictTo q.ctx.length q.support) ∧
    LongNormal r.ctx r.left (.base c.result) ∧ LongNormal r.ctx r.right (.base c.result) ∧
    b.leader r.signature = some c.id ∧ ∀ limit, Pattern r.ctx (c.call limit r) (.base c.result)

theorem fetch_valid {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (i : Nat) (is : List Nat) (hg : i :: is ∈ (batch t s).groups.1)
    (scratch : Array Nat) (width : scratch.size = measureWidth (batch t s).holes) :
    let b := batch t s
    ∃ c next, fetch b.holes.toArray b.keys.toArray b.arguments i scratch = some (c,next) ∧
      next.size = scratch.size ∧ ∀ j ∈ i :: is, Link b j c := by
  obtain ⟨q,hq⟩ := group_hole ht hs _ hg i List.mem_cons_self
  have m := List.mem_of_getElem? hq
  obtain ⟨scope,b,hl,_⟩ := hole_info ht hs _ m
  let args := restrictTo q.ctx.length q.support
  have live : ∀ j ∈ args, j ∈ q.support := fun j hj => ((restrictTo_mem _ _ _).mp hj).2
  have fits : ∀ j ∈ q.support, j < scratch.size := by
    rw [width]
    exact measureWidth_valid _ q m
  refine ⟨⟨i,b,specs q args⟩,(positions scratch 0 q.support).1,?_,(positions_spec _ _ _).1,?_⟩
  · simp only [fetch, List.getElem?_toArray, (batch_spec ht hs).1,List.getElem?_map,hq,
      batch_arguments ht hs i q hq, Option.map_some]
    exact congrArg some (create_spec i q b args scratch hl live fits)
  · intro j hj
    obtain ⟨r,hr⟩ := group_hole ht hs _ hg j hj
    obtain ⟨ρ,h⟩ := (groups_iff ht hs _ hg i j List.mem_cons_self q r hq hr).mp hj
    have same := h.signature scope
    have l := hl.renamePartial r.ctx ρ (fun x hx => h.1.typed _ (List.mem_append_left _ hx))
    rw [h.2.1] at l
    obtain ⟨_,d,other,right⟩ := hole_info ht hs r (List.mem_of_getElem? hr)
    have e := Ty.base.inj (Option.some.inj (l.hasType.symm.trans other.hasType))
    subst d
    have leader : (batch t s).leader r.signature = some i := by
      obtain ⟨k,e,_⟩ := (groups_exact _ _).mp hg
      have mem : i ∈ Sparse.labels (digits k.tokens) (numberRows (batch t s).keys) :=
        e.symm ▸ List.mem_cons_self
      rw [exact_class,(batch_spec ht hs).1,List.getElem?_map,hq] at mem
      have eq : r.signature = k := same.symm.trans (Option.some.inj mem)
      rw [Batch.leader,eq,e]
      rfl
    exact ⟨q,r,hq,hr,same,rfl,l,right,leader,fun limit =>
      call_pattern q r i limit b args same scope (live_nodup q) live⟩

/-- Slots hold pointers to class templates in frame order. -/
abbrev Slots := Array (Option Template)

theorem attach_size (c : Template) (is : List Nat) (out : Slots) :
    (attach c is out).size = out.size := by
  induction is generalizing out with
  | nil => rfl
  | cons i is ih => rw [attach,ih,Array.size_modify]

theorem attach_lookup (c : Template) (is : List Nat) (out : Slots) (j : Nat) (h : j < out.size) :
    (attach c is out)[j]? = if j ∈ is then some (some c) else out[j]? := by
  induction is generalizing out with
  | nil => simp [attach]
  | cons i is ih =>
    rw [attach,ih _ (by simpa),Array.getElem?_modify]
    by_cases e : j = i
    · subst i; simp [Array.getElem?_eq_getElem h]
    · simp [e, Ne.symm e]

/-- Each row already has a valid link or belongs to a remaining class. -/
@[expose] def Covered (b : Batch) (gs : List (List Nat)) (out : Slots) : Prop :=
  ∀ j, j < b.holes.length → (∃ g ∈ gs, j ∈ g) ∨ (∃ c, out[j]? = some (some c) ∧ Link b j c)

theorem assign_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (gs : List (List Nat)) (sub : ∀ g ∈ gs, g ∈ (batch t s).groups.1)
    (scratch : Array Nat) (width : scratch.size = measureWidth (batch t s).holes)
    (out : Slots) (size : out.size = (batch t s).holes.length)
    (covered : Covered (batch t s) gs out) :
    let b := batch t s
    ∃ v, assign b.holes.toArray b.keys.toArray b.arguments gs scratch out = some v ∧
      v.size = b.holes.length ∧ Covered b [] v := by
  induction gs generalizing scratch out with
  | nil => exact ⟨_,rfl,size,covered⟩
  | cons g gs ih =>
    have hg := sub _ List.mem_cons_self
    cases g with
    | nil =>
      obtain ⟨_,_,ne⟩ := (groups_exact _ _).mp hg
      exact False.elim (ne rfl)
    | cons i is =>
      obtain ⟨c,next,fetchEq,nextSize,links⟩ := fetch_valid ht hs i is hg scratch width
      let updated := attach c (i :: is) out
      have ok : Covered (batch t s) gs updated := by
        intro j h
        have hj : j < out.size := size.symm ▸ h
        by_cases m : j ∈ i :: is
        · exact .inr ⟨c, (attach_lookup c _ _ j hj).trans (ite_eq_left m), links j m⟩
        · rcases covered j h with ⟨g,mem,hit⟩ | ⟨d,hd,ld⟩
          · exact .inl ⟨g,(List.mem_cons.mp mem).resolve_left (fun e => m (e ▸ hit)),hit⟩
          · exact .inr ⟨d, (attach_lookup c _ _ j hj).trans ((ite_eq_right m).trans hd),ld⟩
      obtain ⟨v,run,sv,cv⟩ := ih (fun _ h => sub _ (List.mem_cons_of_mem _ h))
        next (nextSize.trans width) updated ((attach_size _ _ _).trans size) ok
      refine ⟨v,?_,sv,cv⟩
      rw [assign,fetchEq]
      exact run

/-- All slots are filled, and each points to a representative that generated
a typed Miller pattern using exactly its live parameter positions. -/
theorem templates_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    ∃ v, b.templates = some v ∧ v.size = b.holes.length ∧
      ∀ j, j < b.holes.length → ∃ c, v[j]? = some (some c) ∧ Link b j c := by
  let b := batch t s
  have all : Covered b b.groups.1 (Array.replicate b.holes.length none) := by
    intro j hj
    exact .inl (groups_cover ht hs j _ (List.getElem?_eq_getElem hj))
  obtain ⟨v,run,size,covered⟩ := assign_spec ht hs b.groups.1 (fun _ h => h)
    (Array.replicate (measureWidth b.holes) 0) (by simp [b]) _ (by simp [b]) all
  exact ⟨v,run,size,fun j h => (covered j h).resolve_left (by simp)⟩

end Papers.higher_order_pattern_anti_unification.Compact
