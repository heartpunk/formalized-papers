module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), the argument
occurrence criterion of Sol and the dependency argument of Theorem 3.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.DecompositionTrees

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Remove index zero from an occurrence list and lower all other
indices, when exiting a binder. -/
@[expose] def exitBinder : List Nat → List Nat
  | [] => []
  | 0 :: xs => exitBinder xs
  | (i+1) :: xs => i :: exitBinder xs

theorem exitBinder_mem (xs : List Nat) (i : Nat) :
    i ∈ exitBinder xs ↔ i+1 ∈ xs := by
  induction xs with
  | nil => simp [exitBinder]
  | cons x xs ih =>
    cases x with
    | zero => simp [exitBinder,ih]
    | succ x => simp [exitBinder,ih]

theorem exitBinder_append (xs ys : List Nat) :
    exitBinder (xs ++ ys) = exitBinder xs ++ exitBinder ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [exitBinder,ih]

theorem exitBinder_lift_map (ρ : BinderMap) (xs : List Nat) :
    exitBinder (xs.map ρ.lift) = (exitBinder xs).map ρ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [exitBinder,BinderMap.lift,ih]

/-- External binder-index occurrences of a raw term, in syntactic order.
The local index zero of each lambda is discarded on exiting its scope. -/
@[expose] def Term.boundSupport : Term → List Nat
  | .bound i => [i]
  | .free _ | .const _ => []
  | .lam _ t => exitBinder t.boundSupport
  | .app f x => f.boundSupport ++ x.boundSupport

theorem Term.boundSupport_rename (t : Term) (ρ : BinderMap) :
    (t.renameBound ρ).boundSupport = t.boundSupport.map ρ := by
  induction t generalizing ρ with
  | bound i | free i | const i => rfl
  | lam a t ih => simp [Term.renameBound,Term.boundSupport,ih,exitBinder_lift_map]
  | app f x ihf ihx => simp [Term.renameBound,Term.boundSupport,ihf,ihx]

theorem Term.renameBound_agree_support (t : Term) (ρ τ : BinderMap)
    (h : ∀ i ∈ t.boundSupport, ρ i = τ i) : t.renameBound ρ = t.renameBound τ := by
  induction t generalizing ρ τ with
  | bound i => exact congrArg Term.bound (h i (by simp [Term.boundSupport]))
  | free v | const v => rfl
  | lam a t ih =>
    simp only [Term.renameBound]
    congr 1
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      exact congrArg (·+1) (h i ((exitBinder_mem t.boundSupport i).mpr hi))
  | app f x ihf ihx =>
    simp only [Term.renameBound]
    rw [ihf _ _ (fun i hi => h i (List.mem_append_left _ hi)),
      ihx _ _ (fun i hi => h i (List.mem_append_right _ hi))]

theorem Typed.boundSupport_valid {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (i : Nat) (hi : i ∈ t.boundSupport) : i < Γ.length := by
  induction d generalizing i with
  | bound ht =>
    have e := List.mem_singleton.mp hi
    subst i
    exact (List.getElem?_eq_some_iff.mp ht).1
  | free _ _ | const _ _ => simp [Term.boundSupport] at hi
  | lam body ih =>
    exact Nat.lt_of_succ_lt_succ (ih (i+1) ((exitBinder_mem _ _).mp hi))
  | app f x ihf ihx =>
    rcases List.mem_append.mp hi with h | h
    · exact ihf i h
    · exact ihx i h

theorem Term.closed_support (t : Term) (a : Ty) (h : t.typeOf [] = some a) :
    t.boundSupport = [] := by
  cases e : t.boundSupport with
  | nil => rfl
  | cons i is =>
    have hm : i ∈ t.boundSupport := by rw [e]; exact List.mem_cons_self
    have lt := (Typed.ofType [] t a h).boundSupport_valid i hm
    exact False.elim (Nat.not_lt_zero _ lt)

theorem exitBinder_map_succ (xs : List Nat) : exitBinder (xs.map (·+1)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [exitBinder,ih]

theorem etaExpand_boundSupport (a : Ty) (t : Term) :
    (etaExpand a t).boundSupport = t.boundSupport := by
  induction a generalizing t with
  | base b => rfl
  | arr a b iha ihb =>
    simp only [etaExpand,Term.boundSupport,ihb,iha]
    rw [Term.shift_as_rename,Term.boundSupport_rename,exitBinder_append]
    have e : shiftMap 0 = (·+1) := by funext i; simp [shiftMap]
    rw [e,exitBinder_map_succ]
    simp [exitBinder]

theorem Term.boundSupport_apps (h : Term) (xs : List Term) :
    (h.apps xs).boundSupport = h.boundSupport ++ xs.flatMap Term.boundSupport := by
  induction xs generalizing h with
  | nil => simp [Term.apps]
  | cons x xs ih =>
    change ((Term.app h x).apps xs).boundSupport = _
    rw [ih]
    simp [Term.boundSupport,List.append_assoc]

/-- The support of a bound-argument vector is exactly its selected indices. -/
theorem BoundArguments.support {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) : args.flatMap Term.boundSupport = is := by
  induction h with
  | nil => rfl
  | @cons i a arg is args ht he ha ih =>
    rw [he.functional]
    simp [etaExpand_boundSupport,Term.boundSupport,ih]

/-- A normal instance of a free head depends on no external binder
outside the arguments actually selected by that head.

This stronger support statement converts the earlier semantic
renaming-invariance property into a syntactic dependency criterion. -/
theorem free_head_support_subset {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (v : Symbol) (σ : Substitution)
    (hσ : (σ v).typeOf [] = some v.ty) (u : Term) (b : Ty)
    (hu : LongNormal Γ u b) (h : Conv Γ b (((Term.free v).apps args).substFree σ) u) :
    ∀ i ∈ u.boundSupport, i ∈ is := by
  intro i hi
  by_cases hm : i ∈ is
  · exact hm
  · let ρ : BinderMap := fun k => if k = i then u.boundSupport.length + k + 1 else k
    have eq : is.map ρ = is := by
      calc
        _ = is.map id := by
          apply List.map_congr_left
          intro k hk
          have ne : k ≠ i := fun e => hm (e ▸ hk)
          simp [ρ,ne]
        _ = _ := List.map_id _
    have hr := free_head_depends_only_on_args ha v σ hσ u b hu h ρ eq
    have hs := congrArg Term.boundSupport hr
    rw [Term.boundSupport_rename] at hs
    -- Use the aligned occurrence positions, not merely a set equality.
    have he := List.map_inj_left.mp (hs.trans (List.map_id u.boundSupport).symm) i hi
    change ρ i = i at he
    simp [ρ] at he
    omega


/-- Inserting a binder shifts pre-existing external indices and converts
precisely the selected free-symbol occurrences into that new index. -/
theorem abstractFree_support (v : Symbol) (k : Nat) (t : Term) (i : Nat) :
    i ∈ (abstractFree v k t).boundSupport ↔
      (∃ j ∈ t.boundSupport, shiftMap k j = i) ∨
        (i = k ∧ v ∈ t.freeOccurrences) := by
  induction t generalizing k i with
  | bound j => simp [abstractFree,Term.boundSupport,shiftMap,Term.freeOccurrences,eq_comm]
  | free w =>
    by_cases e : v = w
    · subst w
      simp [abstractFree,Term.boundSupport,Term.freeOccurrences]
    · simp [abstractFree,e,Term.boundSupport,Term.freeOccurrences]
  | const w => simp [abstractFree,Term.boundSupport,Term.freeOccurrences]
  | app f x ihf ihx =>
    simp only [abstractFree,Term.boundSupport,Term.freeOccurrences,List.mem_append,ihf,ihx]
    constructor
    · rintro ((⟨j,hj,e⟩ | ⟨e,hv⟩) | (⟨j,hj,e⟩ | ⟨e,hv⟩))
      · exact Or.inl ⟨j,Or.inl hj,e⟩
      · exact Or.inr ⟨e,Or.inl hv⟩
      · exact Or.inl ⟨j,Or.inr hj,e⟩
      · exact Or.inr ⟨e,Or.inr hv⟩
    · rintro (⟨j,hj | hj,e⟩ | ⟨e,hv | hv⟩)
      · exact Or.inl (Or.inl ⟨j,hj,e⟩)
      · exact Or.inr (Or.inl ⟨j,hj,e⟩)
      · exact Or.inl (Or.inr ⟨e,hv⟩)
      · exact Or.inr (Or.inr ⟨e,hv⟩)
  | lam a t ih =>
    simp only [abstractFree,Term.boundSupport,Term.freeOccurrences,exitBinder_mem,ih]
    constructor
    · rintro (⟨j,hj,e⟩ | ⟨e,hv⟩)
      · cases j with
        | zero =>
          have eq : shiftMap (k+1) 0 = 0 := ite_eq_left (Nat.zero_lt_succ k)
          rw [eq] at e
          exact False.elim (Nat.noConfusion e)
        | succ j =>
          have he : shiftMap k j = i := by
            have eq := congrFun (shiftMap_lift k) (j+1)
            change shiftMap k j + 1 = shiftMap (k+1) (j+1) at eq
            rw [e] at eq
            exact Nat.succ.inj eq
          exact Or.inl ⟨j,hj,he⟩
      · exact Or.inr ⟨Nat.succ.inj e,hv⟩
    · rintro (⟨j,hj,e⟩ | ⟨e,hv⟩)
      · have eq := congrFun (shiftMap_lift k) (j+1)
        change shiftMap k j + 1 = shiftMap (k+1) (j+1) at eq
        rw [e] at eq
        exact Or.inl ⟨j+1,hj,eq.symm⟩
      · exact Or.inr ⟨congrArg (·+1) e,hv⟩

theorem bindLams_freeOccurrences (vs : List Symbol) (t : Term) :
    (bindLams vs t).freeOccurrences = t.freeOccurrences := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

theorem abstractAll_freeOccurrences_iff (vs : List Symbol) (t : Term) (v : Symbol) :
    v ∈ (abstractAll vs t).freeOccurrences ↔ v ∈ t.freeOccurrences ∧ v ∉ vs := by
  have h := freeOccurrences_close_iff vs t v
  rw [close_bindLams,bindLams_freeOccurrences] at h
  exact h

theorem binderIndex_cons_old (v w : Symbol) (vs : List Symbol) (h : w ∈ vs) :
    binderIndex (v :: vs) w = binderIndex vs w := by
  unfold binderIndex
  rw [binderSlot]
  rw [binderIndex_slot vs w h]

theorem binderIndex_cons_new (v : Symbol) (vs : List Symbol) (h : v ∉ vs) :
    binderIndex (v :: vs) v = vs.length := by
  have e : binderSlot vs v = none := by
    cases hs : binderSlot vs v with
    | none => rfl
    | some j => exact False.elim (h ((binderSlot_mem vs v).mp (by simp [hs])))
  simp [binderIndex,binderSlot,e]

/-- For a well-typed opened term, abstracting a distinct named binder
vector introduces exactly the indices of the selected symbols that
actually occur freely in the term. -/
theorem abstractAll_support (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) (nd : vs.Nodup) (i : Nat) :
    i ∈ (abstractAll vs t).boundSupport ↔
      ∃ v ∈ vs, v ∈ t.freeOccurrences ∧ binderIndex vs v = i := by
  induction vs generalizing i with
  | nil => simp [abstractAll,Term.closed_support t a ht]
  | cons v vs ih =>
    have hn := List.nodup_cons.mp nd
    have hty : (abstractAll vs t).typeOf (binderTypes vs) = some a := by
      have h := abstractAll_typeOf vs t []
      simpa using h.trans ht
    have valid (j : Nat) (hj : j ∈ (abstractAll vs t).boundSupport) : j < vs.length := by
      have h := (Typed.ofType _ _ _ hty).boundSupport_valid j hj
      simpa [binderTypes] using h
    rw [abstractAll,abstractFree_support]
    constructor
    · rintro (⟨j,hj,e⟩ | ⟨e,hv⟩)
      · have he : j = i := by simpa [shiftMap,valid j hj] using e
        obtain ⟨w,hw,hocc,hidx⟩ := (ih hn.2 j).mp hj
        exact ⟨w,List.mem_cons_of_mem _ hw,hocc,
          (binderIndex_cons_old v w vs hw).trans (hidx.trans he)⟩
      · have hocc := (abstractAll_freeOccurrences_iff vs t v).mp hv
        exact ⟨v,List.mem_cons_self,hocc.1,(binderIndex_cons_new v vs hn.1).trans e.symm⟩
    · rintro ⟨w,hw,hocc,hidx⟩
      rcases List.mem_cons.mp hw with e | hw
      · subst w
        rw [binderIndex_cons_new v vs hn.1] at hidx
        exact Or.inr ⟨hidx.symm,(abstractAll_freeOccurrences_iff vs t v).mpr ⟨hocc,hn.1⟩⟩
      · rw [binderIndex_cons_old v w vs hw] at hidx
        have hj := (ih hn.2 i).mpr ⟨w,hw,hocc,hidx⟩
        exact Or.inl ⟨i,hj,by simp [shiftMap,valid i hj]⟩

/-- Embedding a selected subvector's body into the enclosing binder vector
maps each selected variable index to that variable's enclosing index. -/
theorem binderSubvector_index (vs ws : List Symbol) (w : Symbol)
    (hw : w ∈ ws) :
    (BinderMap.bindArgs id (ws.map (binderIndex vs))) (binderIndex ws w) = binderIndex vs w := by
  have he := binderIndex_lookup ws w hw
  have lt : binderIndex ws w < ws.length := by
    simpa using (List.getElem?_eq_some_iff.mp he).1
  rw [BinderMap.bindArgs_lookup id _ _ (by simpa using lt)]
  simp only [← List.map_reverse,List.getElem_map]
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp he
  rw [e]


theorem bindLams_inj (vs : List Symbol) (t u : Term)
    (h : bindLams vs t = bindLams vs u) : t = u := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih (Term.lam.inj h).2

/-- Opening a source λ at a fresh name and extending its named binder
vector reconstructs exactly its bound-coordinate body. -/
theorem abstractAll_open_lam (vs : List Symbol) (v : Symbol) (t : Term)
    (fresh : v ∉ t.freeOccurrences) :
    abstractAll vs (.lam v.ty t) = .lam v.ty (abstractAll (vs ++ [v]) (openAt v 0 t)) := by
  apply bindLams_inj vs
  rw [← close_bindLams, ← close_one_open v t fresh,← close_append,close_bindLams,bindLams_append]
  rfl


/-- External binder indices occurring on either side of an AUP, after
both sides are interpreted in the same named binder vector. -/
@[expose] def AUP.inputSupport (q : AUP) : List Nat :=
  (abstractAll q.args q.left).boundSupport ++ (abstractAll q.args q.right).boundSupport

theorem AUP.inputSupport_named (q : AUP) (qw : q.wellFormed) (i : Nat) :
    i ∈ q.inputSupport ↔
      ∃ v ∈ q.args, v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences ∧
        binderIndex q.args v = i := by
  simp only [AUP.inputSupport,List.mem_append,
    abstractAll_support q.args q.left q.result qw.2.2.1.hasType qw.2.1,
    abstractAll_support q.args q.right q.result qw.2.2.2.hasType qw.2.1]
  constructor
  · rintro (⟨v,hv,hocc,e⟩ | ⟨v,hv,hocc,e⟩)
    · exact ⟨v,hv,Or.inl hocc,e⟩
    · exact ⟨v,hv,Or.inr hocc,e⟩
  · rintro ⟨v,hv,ho | ho,e⟩
    · exact Or.inl ⟨v,hv,ho,e⟩
    · exact Or.inr ⟨v,hv,ho,e⟩

private theorem leaf_support (mid final : State) (mw : mid.wellFormed)
    (sub : ∀ r ∈ final.store, r ∈ mid.store)
    (q r : AUP) (f : Symbol → Symbol) (hq : q ∈ mid.store) (hr : r ∈ final.store)
    (hf : PermutingMatcher r.args q.args [(r.left,q.left),(r.right,q.right)] f) (i : Nat) :
    i ∈ (abstractAll q.args (r.call.renameFree f)).boundSupport ↔ i ∈ q.inputSupport := by
  have qw := mw.1 q (List.mem_append_right _ hq)
  have rw := mw.1 r (List.mem_append_right _ (sub r hr))
  have hty := (Term.renameFree_typeOf [] f r.call hf.preservesType).trans (r.call_typed rw.1)
  rw [abstractAll_support q.args _ r.result hty qw.2.1,AUP.inputSupport_named q qw]
  constructor
  · rintro ⟨v,hv,_,e⟩
    exact ⟨v,hv,store_args_present mid mw q hq v hv,e⟩
  · rintro ⟨v,hv,_,e⟩
    obtain ⟨w,hw,eq⟩ := hf.onto v hv
    refine ⟨v,hv,?_,e⟩
    rw [freeOccurrences_rename]
    exact List.mem_map.mpr ⟨w,(r.call_occurrences w).mpr (Or.inr hw),eq⟩

private theorem dec_children_support (q : AUP) (cs : List AUP) (ts ss : List Term)
    (hc : DecChildren q ts ss cs) (i : Nat) :
    i ∈ cs.flatMap AUP.inputSupport ↔
      i ∈ (ts.map (abstractAll q.args)).flatMap Term.boundSupport ++
        (ss.map (abstractAll q.args)).flatMap Term.boundSupport := by
  rw [← hc.lefts,← hc.rights,List.map_map,List.map_map,List.mem_append]
  constructor
  · intro hm
    obtain ⟨c,hc',hi⟩ := List.mem_flatMap.mp hm
    rcases List.mem_append.mp hi with h | h
    · apply Or.inl
      apply List.mem_flatMap.mpr
      exact ⟨abstractAll q.args c.left,List.mem_map.mpr ⟨c,hc',rfl⟩,by rwa [← hc.args c hc']⟩
    · apply Or.inr
      apply List.mem_flatMap.mpr
      exact ⟨abstractAll q.args c.right,List.mem_map.mpr ⟨c,hc',rfl⟩,by rwa [← hc.args c hc']⟩
  · rintro (hm | hm)
    · obtain ⟨t,ht,hi⟩ := List.mem_flatMap.mp hm
      obtain ⟨c,hc',e⟩ := List.mem_map.mp ht
      subst t
      exact List.mem_flatMap.mpr ⟨c,hc',List.mem_append_left _ (by rwa [hc.args c hc'])⟩
    · obtain ⟨t,ht,hi⟩ := List.mem_flatMap.mp hm
      obtain ⟨c,hc',e⟩ := List.mem_map.mp ht
      subst t
      exact List.mem_flatMap.mpr ⟨c,hc',List.mem_append_right _ (by rwa [hc.args c hc'])⟩

private theorem sol_support_embed (q : AUP) (Y : Symbol) (qw : q.wellFormed)
    (cw : (solChild q Y).wellFormed) (i : Nat) :
    i ∈ ((solChild q Y).inputSupport.map
        (BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args)))) ↔
      i ∈ q.inputSupport := by
  let c := solChild q Y
  rw [List.mem_map,q.inputSupport_named qw i]
  constructor
  · rintro ⟨j,hj,e⟩
    obtain ⟨v,hv,ho,eq⟩ := (c.inputSupport_named cw j).mp hj
    refine ⟨v,(List.mem_filter.mp hv).1,ho,?_⟩
    rw [← eq,binderSubvector_index q.args c.args v hv] at e
    exact e
  · rintro ⟨v,hv,ho,e⟩
    have hv' : v ∈ c.args := List.mem_filter.mpr ⟨hv,decide_eq_true (List.mem_append.mp ho)⟩
    refine ⟨binderIndex c.args v,(c.inputSupport_named cw _).mpr ⟨v,hv',ho,rfl⟩,?_⟩
    rw [binderSubvector_index q.args c.args v hv']
    exact e

/-- The global decomposition tree introduces no external binder support
beyond those occurring in its two inputs, and loses none of those
dependencies. This derives Sol's filtering property across the whole
actual tree and is independent of the order used to merge its leaves. -/
theorem DecompTree.support {mid final : State} {q : AUP} {p : Term}
    (tree : DecompTree mid final q p) (mw : mid.wellFormed)
    (sub : ∀ r ∈ final.store, r ∈ mid.store) :
    q.wellFormed → ∀ i, i ∈ p.boundSupport ↔ i ∈ q.inputSupport := by
  exact DecompTree.rec
    (motive_1 := fun q p _ => q.wellFormed → ∀ i, i ∈ p.boundSupport ↔ i ∈ q.inputSupport)
    (motive_2 := fun qs ps _ => (∀ q ∈ qs, q.wellFormed) → ∀ i,
      i ∈ ps.flatMap Term.boundSupport ↔ i ∈ qs.flatMap AUP.inputSupport)
    (fun q r f hq hr hf _ i => leaf_support mid final mw sub q r f hq hr hf i)
    (fun q cs head ts ss ps b ty rigid l r child _ ih qw i => by
      have hs := ih child.typed i
      have hc := dec_children_support q cs ts ss child i
      unfold AUP.inputSupport
      rw [l,r,abstractAll_apps,abstractAll_apps,Term.boundSupport_apps,Term.boundSupport_apps,
        Term.boundSupport_apps]
      simp only [List.mem_append]
      rw [hs,hc,List.mem_append]
      constructor <;> intro h
      · rcases h with h | (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rcases h with (h | h) | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
    (fun q a b t s v X p ty l r vty fresh cw tree ih qw i => by
      have ft : v ∉ t.freeOccurrences := fun hm => fresh (List.mem_append_left _
        (List.mem_append_right _ (by simpa [l,Term.freeOccurrences] using hm)))
      have fs : v ∉ s.freeOccurrences := fun hm => fresh (List.mem_append_right _
        (by simpa [r,Term.freeOccurrences] using hm))
      unfold AUP.inputSupport
      rw [l,r,← vty,abstractAll_open_lam q.args v t ft,abstractAll_open_lam q.args v s fs]
      simp only [Term.boundSupport,List.mem_append,exitBinder_mem]
      have he := ih cw (i+1)
      simpa [AUP.inputSupport,absChild] using he)
    (fun q Y p b ty cl cw tree ih qw i => by
      rw [Term.boundSupport_rename, List.mem_map]
      have he : (∃ j ∈ p.boundSupport,
          BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args)) j = i) ↔
          ∃ j ∈ (solChild q Y).inputSupport,
          BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args)) j = i := by
        constructor
        · rintro ⟨j,hj,e⟩
          exact ⟨j,(ih cw j).mp hj,e⟩
        · rintro ⟨j,hj,e⟩
          exact ⟨j,(ih cw j).mpr hj,e⟩
      rw [he,← List.mem_map]
      exact sol_support_embed q Y qw cw i)
    (fun _ i => by simp)
    (fun {q} {p} {qs} {ps} _ _ ih ihs hw i => by
      simp only [List.flatMap_cons,List.mem_append]
      rw [ih (hw q List.mem_cons_self) i,
        ihs (fun q hm => hw q (List.mem_cons_of_mem _ hm)) i])
    tree

end Papers.higher_order_pattern_anti_unification
