module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3.
Covariance of canonical decomposition subtrees under partial typed
binder correspondences.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.BoundTrees

public section

namespace Papers.higher_order_pattern_anti_unification

/-- A binder map is typed and injective on precisely the indices in the
specified support, without making demands on unused context indices. -/
structure PartialBinderMap (Γ Δ : Context) (support : List Nat) (ρ : BinderMap) : Prop where
  typed : ∀ i ∈ support, ∀ a, Γ[i]? = some a → Δ[ρ i]? = some a
  inj : ∀ i ∈ support, ∀ j ∈ support, ρ i = ρ j → i = j

theorem PartialBinderMap.restrict {Γ Δ : Context} {s t : List Nat} {ρ : BinderMap}
    (h : PartialBinderMap Γ Δ t ρ) (sub : ∀ i ∈ s, i ∈ t) :
    PartialBinderMap Γ Δ s ρ :=
  ⟨fun i hi a ht => h.typed i (sub i hi) a ht,
    fun i hi j hj => h.inj i (sub i hi) j (sub j hj)⟩

theorem PartialBinderMap.lift {Γ Δ : Context} {s : List Nat} {ρ : BinderMap}
    (h : PartialBinderMap Γ Δ (exitBinder s) ρ) (a : Ty) :
    PartialBinderMap (a :: Γ) (a :: Δ) s ρ.lift := by
  refine ⟨?_,?_⟩
  · intro i hi b ht
    cases i with
    | zero => exact ht
    | succ i => exact h.typed i ((exitBinder_mem s i).mpr hi) b ht
  · intro i hi j hj eq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim (Nat.noConfusion eq)
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.noConfusion eq)
      | succ j =>
        exact congrArg Nat.succ (h.inj i ((exitBinder_mem s i).mpr hi)
          j ((exitBinder_mem s j).mpr hj) (Nat.succ.inj eq))

theorem PartialBinderMap.ofFull {Γ Δ : Context} {s : List Nat} {ρ : BinderMap}
    (typed : ρ.typed Γ Δ) (inj : ρ.injOn Γ) (valid : ∀ i ∈ s, i < Γ.length) :
    PartialBinderMap Γ Δ s ρ :=
  ⟨fun i _ a h => typed i a h, fun i hi j hj => inj i (valid i hi) j (valid j hj)⟩

theorem Term.renameBound_head (t : Term) (ρ : BinderMap) :
    (t.renameBound ρ).head = t.head.renameBound ρ := by
  induction t with
  | bound i | const i | free i | lam _ _ => rfl
  | app f x ihf ihx => exact ihf

theorem Term.head_bound_mem (t : Term) (i : Nat) (h : t.head = .bound i) :
    i ∈ t.boundSupport := by
  induction t with
  | bound j => cases h; exact List.mem_cons_self
  | free _ | const _ | lam _ _ => cases h
  | app f x ihf ihx => exact List.mem_append_left _ (ihf h)

theorem neutral_head_atom {Γ : Context} {t : Term} {a : Ty} (h : Neutral Γ t a) :
    ∃ b, HeadAtom Γ t.head b := by
  obtain ⟨head,args,e,ha,_⟩ := h.spine
  rw [e,Term.head_apps,ha.head_eq]
  exact ⟨_,ha⟩

theorem head_distinct_under_partial {Γ Δ : Context} {l r : Term} {b : String}
    (hl : LongNormal Γ l (.base b)) (hr : LongNormal Γ r (.base b))
    (ρ : BinderMap) (hm : PartialBinderMap Γ Δ (l.boundSupport ++ r.boundSupport) ρ)
    (ne : l.head ≠ r.head) : l.head.renameBound ρ ≠ r.head.renameBound ρ := by
  intro eq
  apply ne
  obtain ⟨a,al⟩ := neutral_head_atom hl.base_inv
  obtain ⟨a',ar⟩ := neutral_head_atom hr.base_inv
  -- Use inversion of the three head atom constructors, avoiding
  -- dependent elimination on the enclosing term itself.
  have aux : ∀ (x y : Term) (a a' : Ty), HeadAtom Γ x a → HeadAtom Γ y a' →
      (∀ i, x = .bound i → i ∈ l.boundSupport) →
      (∀ i, y = .bound i → i ∈ r.boundSupport) →
      x.renameBound ρ = y.renameBound ρ → x = y := by
    intro x y a a' ax ay hx hy e
    cases ax with
    | bound i ai ht =>
      cases ay with
      | bound j aj ht' =>
        have ee := Term.bound.inj e
        exact congrArg Term.bound (hm.inj i (List.mem_append_left _ (hx i rfl))
          j (List.mem_append_right _ (hy j rfl)) ee)
      | free _ | const _ => contradiction
    | free v =>
      cases ay <;> first | exact e | contradiction
    | const v =>
      cases ay <;> first | exact e | contradiction
  exact aux _ _ _ _ al ar (fun i e => l.head_bound_mem i e)
    (fun i e => r.head_bound_mem i e) eq

theorem boundClash_rename {Γ Δ : Context} {l r : Term} {b : String}
    (hl : LongNormal Γ l (.base b)) (hr : LongNormal Γ r (.base b))
    (ρ : BinderMap) (hm : PartialBinderMap Γ Δ (l.boundSupport ++ r.boundSupport) ρ)
    (hc : boundClash l r) : boundClash (l.renameBound ρ) (r.renameBound ρ) := by
  rw [boundClash,Term.renameBound_head,Term.renameBound_head]
  rcases hc with ne | ⟨v,e,e'⟩
  · exact Or.inl (head_distinct_under_partial hl hr ρ hm ne)
  · exact Or.inr ⟨v,by rw [e]; rfl,by rw [e']; rfl⟩

/-- A typed store leaf is a clash in any typed injective embedding. -/
theorem boundTree_leaf_clash (final : State) (hw : final.wellFormed) (cl : final.storeClashes)
    (Γ : Context) (q : AUP) (ρ : BinderMap) (b : String) (hq : q ∈ final.store)
    (ty : q.result = .base b) (ht : ρ.typed (binderTypes q.args) Γ)
      (hi : ρ.injOn (binderTypes q.args)) :
    boundClash ((abstractAll q.args q.left).renameBound ρ)
      ((abstractAll q.args q.right).renameBound ρ) := by
  have qw := hw.1 q (List.mem_append_right _ hq)
  have hl := qw.2.2.1.abstractAll q.args
  have hr := qw.2.2.2.abstractAll q.args
  rw [ty] at hl hr
  have valid : ∀ i ∈ q.inputSupport, i < (binderTypes q.args).length := by
    intro i hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (Typed.ofType _ _ _ hl.hasType).boundSupport_valid i hm
    · exact (Typed.ofType _ _ _ hr.hasType).boundSupport_valid i hm
  exact boundClash_rename hl hr ρ (PartialBinderMap.ofFull ht hi valid)
    (abstracted_clash q (cl q hq))

theorem boundClash_rigid_apps_false (Γ : Context) (h : Term) (a : Ty)
    (ha : HeadAtom Γ h a) (rigid : Rigid h) (ts ss : List Term) :
    ¬ boundClash (h.apps ts) (h.apps ss) := by
  rw [boundClash,Term.head_apps,Term.head_apps,ha.head_eq]
  rintro (ne | ⟨v,he,_⟩)
  · exact ne rfl
  · rw [he] at rigid
    cases rigid


theorem store_support_complete (st : State) (hw : st.wellFormed) (q : AUP) (hq : q ∈ st.store) :
    ∀ i, i < (binderTypes q.args).length → i ∈ q.inputSupport := by
  intro i hi
  have hi' : i < q.args.reverse.length := by simpa [binderTypes] using hi
  let v := q.args.reverse[i]
  have ev : q.args.reverse[i]? = some v := List.getElem?_eq_getElem hi'
  have hv : v ∈ q.args := List.mem_reverse.mp (List.mem_of_getElem? ev)
  have qw := hw.1 q (List.mem_append_right _ hq)
  exact (q.inputSupport_named qw i).mpr ⟨v,hv,store_args_present st hw q hq v hv,
    binderIndex_of_lookup q.args qw.2.1 i v ev⟩

theorem store_support_valid (st : State) (hw : st.wellFormed) (q : AUP) (hq : q ∈ st.store) :
    ∀ i ∈ q.inputSupport, i < (binderTypes q.args).length := by
  intro i hi
  have qw := hw.1 q (List.mem_append_right _ hq)
  rcases List.mem_append.mp hi with hm | hm
  · exact (Typed.ofType _ _ _ (qw.2.2.1.abstractAll q.args).hasType).boundSupport_valid i hm
  · exact (Typed.ofType _ _ _ (qw.2.2.2.abstractAll q.args).hasType).boundSupport_valid i hm

/-- Choose the inverse of an injective finite binder map on its image.
Outside that image its value is irrelevant. -/
@[expose] def BinderMap.inverseOn (n : Nat) (ρ : BinderMap) : BinderMap :=
  fun j => ((List.range n).find? (fun i => decide (ρ i = j))).getD 0

theorem BinderMap.inverseOn_image (n : Nat) (ρ : BinderMap) (j : Nat)
    (h : ∃ i, i < n ∧ ρ i = j) :
    ρ (ρ.inverseOn n j) = j ∧ ρ.inverseOn n j < n := by
  obtain ⟨i,hi,eq⟩ := h
  unfold BinderMap.inverseOn
  cases e : (List.range n).find? (fun i => decide (ρ i = j)) with
  | none =>
    have he := List.find?_eq_none.mp e i (List.mem_range.mpr hi)
    exact False.elim (he (by simp [eq]))
  | some i =>
    have hm := List.mem_of_find?_eq_some e
    have he := of_decide_eq_true (List.find?_some (p := fun i => decide (ρ i = j)) e)
    exact ⟨he,List.mem_range.mp hm⟩

theorem BinderMap.inverseOn_left (Γ : Context) (ρ : BinderMap) (inj : ρ.injOn Γ)
    (i : Nat) (hi : i < Γ.length) :
    ρ.inverseOn Γ.length (ρ i) = i := by
  obtain ⟨he,lt⟩ := ρ.inverseOn_image Γ.length (ρ i) ⟨i,hi,rfl⟩
  exact inj _ lt _ hi he

/-- A partial binder correspondence on a stored pair whose support
contains every source index becomes a full typed injection after
composition with that pair's embedding. -/
theorem embedded_partial_full (st : State) (hw : st.wellFormed) (q : AUP)
    (hq : q ∈ st.store) (Γ Δ : Context) (η ρ : BinderMap)
    (ht : η.typed (binderTypes q.args) Γ) (hi : η.injOn (binderTypes q.args))
    (hm : PartialBinderMap Γ Δ
      (((abstractAll q.args q.left).renameBound η).boundSupport ++
       ((abstractAll q.args q.right).renameBound η).boundSupport) ρ) :
    BinderMap.typed (ρ ∘ η) (binderTypes q.args) Δ ∧
      BinderMap.injOn (ρ ∘ η) (binderTypes q.args) := by
  have mem (i : Nat) (h : i < (binderTypes q.args).length) :
      η i ∈ ((abstractAll q.args q.left).renameBound η).boundSupport ++
       ((abstractAll q.args q.right).renameBound η).boundSupport := by
    rw [Term.boundSupport_rename,Term.boundSupport_rename,← List.map_append]
    exact List.mem_map.mpr ⟨i,store_support_complete st hw q hq i h,rfl⟩
  refine ⟨?_,?_⟩
  · intro i a h
    exact hm.typed _ (mem i (List.getElem?_eq_some_iff.mp h).1) a (ht i a h)
  · intro i hi' j hj' eq
    exact hi i hi' j hj' (hm.inj _ (mem i hi') _ (mem j hj') eq)

/-- Two embedded stored pairs with identical bound-coordinate terms
must use the same representative in a saturated store, and their
embedded normalized calls are equal. The key equivalence uses the
proved actual scope invariant and simultaneous matcher, not an
assumption that representative labels were canonical. -/
theorem embedded_stored_pair_unique (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (sat : st.mergeSaturated) (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store)
    (Γ : Context) (η θ : BinderMap)
    (ht : η.typed (binderTypes q.args) Γ) (hi : η.injOn (binderTypes q.args))
    (ht' : θ.typed (binderTypes r.args) Γ) (hi' : θ.injOn (binderTypes r.args))
    (l : (abstractAll q.args q.left).renameBound η = (abstractAll r.args r.left).renameBound θ)
    (ri : (abstractAll q.args q.right).renameBound η = (abstractAll r.args r.right).renameBound θ) :
    (abstractAll q.args q.call).renameBound η = (abstractAll r.args r.call).renameBound θ := by
  have hl := congrArg Term.boundSupport l
  have hr' := congrArg Term.boundSupport ri
  rw [Term.boundSupport_rename,Term.boundSupport_rename] at hl hr'
  have eq : q.inputSupport.map η = r.inputSupport.map θ := by
    simp only [AUP.inputSupport,List.map_append,hl,hr']
  have toTarget (i : Nat) (hi : i < (binderTypes q.args).length) :
      ∃ j, j < (binderTypes r.args).length ∧ θ j = η i := by
    have he : η i ∈ r.inputSupport.map θ := by
      rw [← eq]
      exact List.mem_map.mpr ⟨i,store_support_complete st hw q hq i hi,rfl⟩
    obtain ⟨j,hj,e⟩ := List.mem_map.mp he
    exact ⟨j,store_support_valid st hw r hr j hj,e⟩
  have toSource (j : Nat) (hj : j < (binderTypes r.args).length) :
      ∃ i, i < (binderTypes q.args).length ∧ η i = θ j := by
    have he : θ j ∈ q.inputSupport.map η := by
      rw [eq]
      exact List.mem_map.mpr ⟨j,store_support_complete st hw r hr j hj,rfl⟩
    obtain ⟨i,hi,e⟩ := List.mem_map.mp he
    exact ⟨i,store_support_valid st hw q hq i hi,e⟩
  let κ := θ.inverseOn (binderTypes r.args).length
  let ρ : BinderMap := κ ∘ η
  have target (i : Nat) (hi : i < (binderTypes q.args).length) :
      θ (ρ i) = η i ∧ ρ i < (binderTypes r.args).length :=
    θ.inverseOn_image _ _ (toTarget i hi)
  have source (j : Nat) (hj : j < (binderTypes r.args).length) : κ (θ j) = j :=
    θ.inverseOn_left _ hi' j hj
  have typed : ρ.typed (binderTypes q.args) (binderTypes r.args) := by
    intro i a ha
    have ⟨e,lt⟩ := target i (List.getElem?_eq_some_iff.mp ha).1
    have e' := ht' (ρ i) (binderTypes r.args)[ρ i] (List.getElem?_eq_getElem lt)
    rw [e,ht i a ha] at e'
    have ea := Option.some.inj e'
    rw [List.getElem?_eq_getElem lt,ea.symm]
  have inj : ρ.injOn (binderTypes q.args) := by
    intro i hi' j hj e
    apply hi i hi' j hj
    rw [← (target i hi').1,← (target j hj).1,e]
  have onto : ∀ j, j < (binderTypes r.args).length →
      ∃ i, i < (binderTypes q.args).length ∧ ρ i = j := by
    intro j hj
    obtain ⟨i,hi,e⟩ := toSource j hj
    refine ⟨i,hi,?_⟩
    change κ (η i) = j
    rw [e]
    exact source j hj
  have qwf := hw.1 q (List.mem_append_right _ hq)
  have rwf := hw.1 r (List.mem_append_right _ hr)
  have abstractLeft : (abstractAll q.args q.left).renameBound ρ = abstractAll r.args r.left := by
    change (abstractAll q.args q.left).renameBound (κ ∘ η) = _
    rw [← Term.renameBound_comp,l,Term.renameBound_comp]
    calc
      _ = (abstractAll r.args r.left).renameBound id :=
        ((rwf.2.2.1.abstractAll r.args).renameBound_agree _ _
          (fun j hj => source j hj))
      _ = _ := Term.renameBound_id _
  have abstractRight : (abstractAll q.args q.right).renameBound ρ = abstractAll r.args r.right := by
    change (abstractAll q.args q.right).renameBound (κ ∘ η) = _
    rw [← Term.renameBound_comp,ri,Term.renameBound_comp]
    calc
      _ = (abstractAll r.args r.right).renameBound id :=
        ((rwf.2.2.2.abstractAll r.args).renameBound_agree _ _
          (fun j hj => source j hj))
      _ = _ := Term.renameBound_id _
  have mat := bound_pair_matcher q r qwf rwf ρ typed inj onto
    (store_range_fresh st hs q r hq hr) abstractLeft abstractRight
  have key := (store_mergeKey_iff st hw hs q r hq hr).mpr ⟨_,mat⟩
  have same := st.saturated_key_unique hw hs sat q r hq hr key
  subst r
  have agree : ∀ i, i < (binderTypes q.args).length → η i = θ i :=
    fun i hi => List.map_inj_left.mp eq i (store_support_complete st hw q hq i hi)
  have fresh : q.generalizer ∉ q.args := by
    intro hm
    exact hw.2.2.1 q (List.mem_append_right _ hq) q (List.mem_append_right _ hq)
      (List.mem_append_left _ (List.mem_append_left _ hm))
  exact (abstractedCall_pattern q.args q fresh qwf.2.1
    (fun _ h => h) qwf.1).1.renameBound_agree _ _ agree

theorem HeadAtom.renamePartial {Γ Δ : Context} {h : Term} {a : Ty}
    (ha : HeadAtom Γ h a) (ρ : BinderMap) (supp : List Nat)
    (hm : PartialBinderMap Γ Δ supp ρ)
    (mem : ∀ i, h = .bound i → i ∈ supp) :
    HeadAtom Δ (h.renameBound ρ) a := by
  cases ha with
  | bound i a ht => exact .bound _ _ (hm.typed i (mem i rfl) _ ht)
  | const v => exact .const _
  | free v => exact .free _

/-- Renaming on precisely the input support preserves the canonical
bound decomposition tree, without requiring unused bindings to match. -/
theorem BoundTree.renamePartial {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (h : BoundTree final Γ a t s p) (hw : final.wellFormed) :
    ∀ Δ ρ, PartialBinderMap Γ Δ (t.boundSupport ++ s.boundSupport) ρ →
      BoundTree final Δ a (t.renameBound ρ) (s.renameBound ρ) (p.renameBound ρ) :=
  BoundTree.rec
    (motive_1 := fun Γ a t s p _ => ∀ Δ ρ,
      PartialBinderMap Γ Δ (t.boundSupport ++ s.boundSupport) ρ →
      BoundTree final Δ a (t.renameBound ρ) (s.renameBound ρ) (p.renameBound ρ))
    (motive_2 := fun Γ as ts ss ps _ => ∀ Δ ρ,
      PartialBinderMap Γ Δ (ts.flatMap Term.boundSupport ++ ss.flatMap Term.boundSupport) ρ →
      BoundTreeList final Δ as (ts.map (Term.renameBound ρ)) (ss.map (Term.renameBound ρ))
        (ps.map (Term.renameBound ρ)))
    (fun Γ q η b hq ty ht hi Δ ρ hm => by
      have ⟨typed,inj⟩ := embedded_partial_full final hw q hq Γ Δ η ρ ht hi hm
      simp only [Term.renameBound_comp]
      exact .leaf Δ q (ρ ∘ η) b hq ty typed inj)
    (fun _ ih Δ ρ hm => by
      apply BoundTree.lam
      apply ih
      apply PartialBinderMap.lift
      rw [exitBinder_append]
      exact hm)
    (fun Γ b head as ts ss ps ha rigid _ ih Δ ρ hm => by
      simp only [Term.renameBound_apps]
      have hd := ha.renamePartial ρ _ hm (fun i he => by
        apply List.mem_append_left
        rw [Term.boundSupport_apps,he]
        exact List.mem_append_left _ List.mem_cons_self)
      apply BoundTree.dec Δ b _ as _ _ _ hd (rigid.renameBound ρ)
      apply ih
      apply hm.restrict
      intro i hi
      rw [Term.boundSupport_apps,Term.boundSupport_apps]
      rcases List.mem_append.mp hi with hl | hr
      · exact List.mem_append_left _ (List.mem_append_right _ hl)
      · exact List.mem_append_right _ (List.mem_append_right _ hr))
    (fun Γ Δ ρ hm => .nil _)
    (fun _ _ ih ihs Δ ρ hm => by
      apply BoundTreeList.cons
      · apply ih
        apply hm.restrict
        intro i hi
        rcases List.mem_append.mp hi with hl | hr
        · exact List.mem_append_left _ (List.mem_append_left _ hl)
        · exact List.mem_append_right _ (List.mem_append_left _ hr)
      · apply ihs
        apply hm.restrict
        intro i hi
        rcases List.mem_append.mp hi with hl | hr
        · exact List.mem_append_left _ (List.mem_append_right _ hl)
        · exact List.mem_append_right _ (List.mem_append_right _ hr))
    h

/-- Ordered argument list of a left-associated application spine. -/
@[expose] def Term.spineArgs : Term → List Term
  | .app f x => f.spineArgs ++ [x]
  | _ => []

theorem Term.spineArgs_apps (h : Term) (xs : List Term) :
    (h.apps xs).spineArgs = h.spineArgs ++ xs := by
  induction xs generalizing h with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    change ((Term.app h x).apps xs).spineArgs = _
    rw [ih]
    simp [Term.spineArgs,List.append_assoc]

theorem HeadAtom.spineArgs_nil {Γ : Context} {h : Term} {a : Ty}
    (ha : HeadAtom Γ h a) : h.spineArgs = [] := by cases ha <;> rfl

theorem HeadAtom.apps_inj {Γ : Context} {h k : Term} {a b : Ty}
    (ha : HeadAtom Γ h a) (hb : HeadAtom Γ k b) (xs ys : List Term)
    (eq : h.apps xs = k.apps ys) : h = k ∧ xs = ys := by
  have heads := congrArg Term.head eq
  rw [Term.head_apps,Term.head_apps,ha.head_eq,hb.head_eq] at heads
  have args := congrArg Term.spineArgs eq
  rw [Term.spineArgs_apps,Term.spineArgs_apps,ha.spineArgs_nil,hb.spineArgs_nil] at args
  exact ⟨heads,args⟩

/-- A saturated actual store determines its decomposition uniquely in
each binder context. -/
theorem BoundTree.unique {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (h : BoundTree final Γ a t s p) (hw : final.wellFormed) (hs : final.scoped)
    (cl : final.storeClashes) (sat : final.mergeSaturated) :
    ∀ l r q, BoundTree final Γ a l r q → t = l → s = r → p = q :=
  BoundTree.rec
    (motive_1 := fun Γ a t s p _ => ∀ l r q, BoundTree final Γ a l r q →
      t = l → s = r → p = q)
    (motive_2 := fun Γ as ts ss ps _ => ∀ ls rs qs, BoundTreeList final Γ as ls rs qs →
      ts = ls → ss = rs → ps = qs)
    (fun Γ q η b hq ty ht hi l r p h' el er => by
      cases h' with
      | leaf _ q' θ _ hq' ty' ht' hi' =>
        exact embedded_stored_pair_unique final hw hs sat q q' hq hq' Γ η θ ht hi ht' hi' el er
      | dec _ _ head as ts ss ps ha rig hlist =>
        have c := boundTree_leaf_clash final hw cl Γ q η b hq ty ht hi
        rw [el,er] at c
        exact False.elim (boundClash_rigid_apps_false Γ head _ ha rig ts ss c))
    (fun _ ih l r p h' el er => by
      cases h' with
      | lam h' =>
        exact congrArg (Term.lam _) (ih _ _ _ h' (Term.lam.inj el).2 (Term.lam.inj er).2))
    (fun Γ b head as ts ss ps ha rig _ ih l r p h' el er => by
      cases h' with
      | leaf _ q' θ _ hq' ty' ht' hi' =>
        have c := boundTree_leaf_clash final hw cl Γ q' θ b hq' ty' ht' hi'
        rw [← el,← er] at c
        exact False.elim (boundClash_rigid_apps_false Γ head _ ha rig ts ss c)
      | dec _ _ head' as' ts' ss' ps' ha' rig' hlist =>
        obtain ⟨he,els⟩ := ha.apps_inj ha' ts ts' el
        obtain ⟨_,ers⟩ := ha.apps_inj ha' ss ss' er
        subst head'
        have htypes := foldr_arr_base_inj as as' b (Option.some.inj
          (ha.typeOf.symm.trans ha'.typeOf))
        subst as'
        exact congrArg (Term.apps head) (ih _ _ _ hlist els ers))
    (fun Γ ls rs qs h' el er => by cases h'; rfl)
    (fun _ _ ih ihs ls rs qs h' el er => by
      cases h' with
      | cons h' hrest =>
        have ⟨el,els⟩ := List.cons.inj el
        have ⟨er,ers⟩ := List.cons.inj er
        rw [ih _ _ _ h' el er,ihs _ _ _ hrest els ers])
    h

/-- The same pair at two support-related occurrences has the same
computed output, up to that binder correspondence. -/
theorem BoundTree.covariance {final : State} {Γ Δ : Context} {a : Ty}
    {t s p l r q : Term} (h : BoundTree final Γ a t s p)
    (h' : BoundTree final Δ a l r q) (hw : final.wellFormed) (hs : final.scoped)
    (cl : final.storeClashes) (sat : final.mergeSaturated) (ρ : BinderMap)
    (hm : PartialBinderMap Γ Δ (t.boundSupport ++ s.boundSupport) ρ)
    (el : t.renameBound ρ = l) (er : s.renameBound ρ = r) :
    p.renameBound ρ = q :=
  (h.renamePartial hw Δ ρ hm).unique hw hs cl sat _ _ _ h' el er

theorem store_call_support (st : State) (hw : st.wellFormed) (q : AUP)
    (hq : q ∈ st.store) (i : Nat) :
    i ∈ (abstractAll q.args q.call).boundSupport ↔ i ∈ q.inputSupport := by
  have qw := hw.1 q (List.mem_append_right _ hq)
  rw [abstractAll_support q.args _ q.result (q.call_typed qw.1) qw.2.1,
    AUP.inputSupport_named q qw]
  constructor
  · rintro ⟨v,hv,_,e⟩
    exact ⟨v,hv,store_args_present st hw q hq v hv,e⟩
  · rintro ⟨v,hv,_,e⟩
    exact ⟨v,hv,(q.call_occurrences v).mpr (Or.inr hv),e⟩

/-- In any bound coordinate context, the computed subtree has exactly
the external dependencies of its input pair. -/
theorem BoundTree.support {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (h : BoundTree final Γ a t s p) (hw : final.wellFormed) :
    ∀ i, i ∈ p.boundSupport ↔ i ∈ t.boundSupport ++ s.boundSupport :=
  BoundTree.rec
    (motive_1 := fun Γ a t s p _ => ∀ i, i ∈ p.boundSupport ↔ i ∈ t.boundSupport ++ s.boundSupport)
    (motive_2 := fun Γ as ts ss ps _ => ∀ i, i ∈ ps.flatMap Term.boundSupport ↔
      i ∈ ts.flatMap Term.boundSupport ++ ss.flatMap Term.boundSupport)
    (fun Γ q η b hq ty ht hi i => by
      rw [Term.boundSupport_rename,Term.boundSupport_rename,Term.boundSupport_rename,
        ← List.map_append]
      constructor
      · intro hm
        obtain ⟨k,hk,e⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨k,(store_call_support final hw q hq k).mp hk,e⟩
      · intro hm
        obtain ⟨k,hk,e⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨k,(store_call_support final hw q hq k).mpr hk,e⟩)
    (fun _ ih i => by
      simp only [Term.boundSupport,List.mem_append,exitBinder_mem]
      simpa only [List.mem_append] using ih (i+1))
    (fun Γ b h as ts ss ps ha rigid _ ih i => by
      simp only [Term.boundSupport_apps,List.mem_append]
      rw [ih,List.mem_append]
      constructor
      · rintro (hm | hm | hm)
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr (Or.inr hm)
      · rintro ((hm | hm) | (hm | hm))
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
        · exact Or.inl hm
        · exact Or.inr (Or.inr hm))
    (fun Γ i => by rfl)
    (fun _ _ ih ihs i => by
      simp only [List.flatMap_cons,List.mem_append]
      rw [ih,ihs]
      simp only [List.mem_append]
      constructor
      · rintro ((hl | hr) | (hls | hrs))
        · exact Or.inl (Or.inl hl)
        · exact Or.inr (Or.inl hr)
        · exact Or.inl (Or.inr hls)
        · exact Or.inr (Or.inr hrs)
      · rintro ((hl | hls) | (hr | hrs))
        · exact Or.inl (Or.inl hl)
        · exact Or.inr (Or.inl hls)
        · exact Or.inl (Or.inr hr)
        · exact Or.inr (Or.inr hrs))
    h

/-- A long normal term can be transported by a map that is typed on
its actual external support alone. -/
theorem LongNormal.renamePartial {Γ : Context} {t : Term} {a : Ty}
    (h : LongNormal Γ t a) :
    ∀ Δ ρ, (∀ i ∈ t.boundSupport, ∀ d, Γ[i]? = some d → Δ[ρ i]? = some d) →
      LongNormal Δ (t.renameBound ρ) a :=
  LongNormal.rec
    (motive_1 := fun Γ t a _ => ∀ Δ ρ,
      (∀ i ∈ t.boundSupport, ∀ d, Γ[i]? = some d → Δ[ρ i]? = some d) →
      LongNormal Δ (t.renameBound ρ) a)
    (motive_2 := fun Γ t a _ => ∀ Δ ρ,
      (∀ i ∈ t.boundSupport, ∀ d, Γ[i]? = some d → Δ[ρ i]? = some d) →
      Neutral Δ (t.renameBound ρ) a)
    (fun _ ih Δ ρ hm => .base (ih Δ ρ hm))
    (fun _ ih Δ ρ hm => by
      apply LongNormal.lam
      apply ih
      intro i hi d ht
      cases i with
      | zero => exact ht
      | succ i => exact hm i ((exitBinder_mem _ i).mpr hi) d ht)
    (fun he Δ ρ hm => .bound (hm _ List.mem_cons_self _ he))
    (fun _ v Δ _ _ => .free Δ v)
    (fun _ v Δ _ _ => .const Δ v)
    (fun _ _ ihf ihx Δ ρ hm => .app
      (ihf Δ ρ (fun i hi => hm i (List.mem_append_left _ hi)))
      (ihx Δ ρ (fun i hi => hm i (List.mem_append_right _ hi))))
    h

/-- Inverting a typed injective embedding on a term whose support lies
within its image gives a normal body in the smaller context. -/
theorem LongNormal.inverseEmbedding {Γ Δ : Context} {p : Term} {a : Ty}
    (hp : LongNormal Γ p a) (η : BinderMap)
    (ht : η.typed Δ Γ)
    (cover : ∀ i ∈ p.boundSupport, ∃ j, j < Δ.length ∧ η j = i) :
    LongNormal Δ (p.renameBound (η.inverseOn Δ.length)) a ∧
      (p.renameBound (η.inverseOn Δ.length)).renameBound η = p := by
  refine ⟨?_,?_⟩
  · apply hp.renamePartial
    intro i hm d hlook
    obtain ⟨e,lt⟩ := η.inverseOn_image Δ.length i (cover i hm)
    have h := ht _ Δ[η.inverseOn Δ.length i] (List.getElem?_eq_getElem lt)
    rw [e,hlook] at h
    rw [List.getElem?_eq_getElem lt,Option.some.inj h.symm]
  · rw [Term.renameBound_comp]
    calc
      _ = p.renameBound id := p.renameBound_agree_support _ _ (fun i hm =>
        (η.inverseOn_image Δ.length i (cover i hm)).1)
      _ = p := Term.renameBound_id p

end Papers.higher_order_pattern_anti_unification
