module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3
and Lemma 4. Relate opened-name substitutions to binder coordinates.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.BoundSupport

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Abstraction of the full named vector underneath k existing binders. -/
@[expose] def abstractAllAt : List Symbol → Nat → Term → Term
  | [], _, t => t
  | v :: vs, k, t => abstractFree v (k+vs.length) (abstractAllAt vs k t)

theorem abstractAllAt_zero (vs : List Symbol) (t : Term) :
    abstractAllAt vs 0 t = abstractAll vs t := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [abstractAllAt,abstractAll,ih]

theorem abstractAllAt_bound (vs : List Symbol) (k i : Nat) (hi : i < k) :
    abstractAllAt vs k (.bound i) = .bound i := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [abstractAllAt,ih,abstractFree]
    rw [ite_eq_left (show i < k+vs.length by omega)]

theorem abstractAllAt_free (vs : List Symbol) (k : Nat) (w : Symbol) :
    abstractAllAt vs k (.free w) =
      match binderSlot vs w with
      | none => .free w
      | some i => .bound (k+i) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [abstractAllAt,binderSlot,ih]
    cases e : binderSlot vs w with
    | none => by_cases eq : v = w <;> simp [abstractFree,eq]
    | some i =>
      have lt := (List.getElem?_eq_some_iff.mp (binderSlot_lookup vs w i e)).1
      have lt' : i < vs.length := by simpa using lt
      simp only [abstractFree]
      rw [ite_eq_left (show k+i < k+vs.length by omega)]

theorem abstractAllAt_const (vs : List Symbol) (k : Nat) (v : Symbol) :
    abstractAllAt vs k (.const v) = .const v := by
  induction vs with
  | nil => rfl
  | cons w ws ih => simp [abstractAllAt,ih,abstractFree]

theorem abstractAllAt_lam (vs : List Symbol) (k : Nat) (a : Ty) (t : Term) :
    abstractAllAt vs k (.lam a t) = .lam a (abstractAllAt vs (k+1) t) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [abstractAllAt,ih,abstractFree]
    congr 2
    omega

theorem abstractAllAt_app (vs : List Symbol) (k : Nat) (f x : Term) :
    abstractAllAt vs k (.app f x) = .app (abstractAllAt vs k f) (abstractAllAt vs k x) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [abstractAllAt,ih,abstractFree]

/-- The capture-safe free-name substitution into the binder indices,
under k pre-existing binders. -/
@[expose] def nameSubst (vs : List Symbol) (k : Nat) : Substitution :=
  fun w => match binderSlot vs w with
    | none => .free w
    | some i => .bound (k+i)

theorem nameSubst_lift (vs : List Symbol) (k : Nat) :
    (nameSubst vs k).lift = nameSubst vs (k+1) := by
  funext w
  unfold Substitution.lift nameSubst
  cases e : binderSlot vs w with
  | none => rfl
  | some i => simp [Term.shift]; omega

/-- For syntax well-scoped in the existing binder context, full named
abstraction is exactly simultaneous substitution of names by indices. -/
theorem Typed.abstractAllAt_substFree {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (vs : List Symbol) :
    abstractAllAt vs Γ.length t = t.substFree (nameSubst vs Γ.length) := by
  induction d with
  | bound h => exact abstractAllAt_bound vs _ _ (List.getElem?_eq_some_iff.mp h).1
  | free Γ v => exact abstractAllAt_free vs _ _
  | const Γ v => exact abstractAllAt_const vs _ _
  | lam body ih =>
    simp only [abstractAllAt_lam,Term.substFree,nameSubst_lift]
    exact congrArg (Term.lam _) ih
  | app f x ihf ihx => simp [abstractAllAt_app,Term.substFree,ihf,ihx]

theorem abstractAll_substFree (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) :
    abstractAll vs t = t.substFree (nameSubst vs 0) := by
  rw [← abstractAllAt_zero]
  exact (Typed.ofType [] t a ht).abstractAllAt_substFree vs

theorem nameSubst_selected (vs : List Symbol) (v : Symbol) (h : v ∈ vs) :
    nameSubst vs 0 v = .bound (binderIndex vs v) := by
  simp [nameSubst,binderIndex_slot vs v h]

theorem nameSubst_rigid (vs : List Symbol) (v : Symbol) (h : v ∉ vs) :
    nameSubst vs 0 v = .free v := by
  unfold nameSubst
  cases e : binderSlot vs v with
  | none => rfl
  | some i => exact False.elim (h ((binderSlot_mem vs v).mp (by simp [e])))

theorem Term.substFree_renameBound (t : Term) (σ : Substitution) (ρ : BinderMap) :
    (t.substFree σ).renameBound ρ =
      (t.renameBound ρ).substFree (fun v => (σ v).renameBound ρ) := by
  induction t generalizing σ ρ with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    simp only [Term.substFree,Term.renameBound,ih]
    congr 2
    funext v
    exact (σ v).renameBound_shift ρ
  | app f x ihf ihx => simp [Term.substFree,Term.renameBound,ihf,ihx]

theorem Term.closed_renameBound (t : Term) (a : Ty) (ht : t.typeOf [] = some a)
    (ρ : BinderMap) : t.renameBound ρ = t := by
  calc
    _ = t.renameBound id := by
      apply Term.renameBound_agree_support
      intro i hi
      rw [Term.closed_support t a ht] at hi
      contradiction
    _ = _ := Term.renameBound_id t

/-- Change between arbitrary named binder vectors and a free-name
correspondence by checking only actual free occurrences. This is the
bridge from named simultaneous merge matchers to bound-coordinate trees. -/
theorem abstractAll_change (vs ws : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) (f : Symbol → Symbol)
    (hf : ∀ w, (f w).ty = w.ty) (ρ : BinderMap)
    (agree : ∀ v ∈ t.freeOccurrences,
      nameSubst ws 0 (f v) = (nameSubst vs 0 v).renameBound ρ) :
    abstractAll ws (t.renameFree f) = (abstractAll vs t).renameBound ρ := by
  rw [abstractAll_substFree vs t a ht,
    abstractAll_substFree ws _ a ((Term.renameFree_typeOf [] f t hf).trans ht),
    Term.substFree_renameBound,Term.closed_renameBound t a ht,Term.renameFree_subst,
    ← Term.substFree_comp]
  exact Term.substFree_agrees t _ _ agree

/-- Reinterpret a named term in a smaller binder vector if every removed
binder was absent from the term's free occurrences. -/
theorem abstractAll_subvector (vs ws : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) (sub : ∀ v ∈ ws, v ∈ vs)
    (present : ∀ v ∈ t.freeOccurrences, v ∈ vs → v ∈ ws) :
    (abstractAll ws t).renameBound (BinderMap.bindArgs id (ws.map (binderIndex vs))) =
      abstractAll vs t := by
  have he := abstractAll_change ws vs t a ht id (fun _ => rfl)
    (BinderMap.bindArgs id (ws.map (binderIndex vs))) (by
      intro v hv
      change nameSubst vs 0 v = _
      by_cases hm : v ∈ ws
      · rw [nameSubst_selected vs v (sub v hm),nameSubst_selected ws v hm,Term.renameBound,
          binderSubvector_index vs ws v hm]
      · have hn : v ∉ vs := fun ev => hm (present v hv ev)
        rw [nameSubst_rigid vs v hn,nameSubst_rigid ws v hm]
        rfl)
  rw [renameFree_id] at he
  exact he.symm


/-- Read a source binder's symbol, apply its name permutation, and locate
the resulting symbol in the target binder vector. -/
@[expose] def BinderMap.ofNameMap (D R : List Symbol) (f : Symbol → Symbol) : BinderMap :=
  fun i => match D.reverse[i]? with
    | none => 0
    | some v => binderIndex R (f v)

theorem BinderMap.ofNameMap_index (D R : List Symbol) (f : Symbol → Symbol)
    (v : Symbol) (hv : v ∈ D) :
    (BinderMap.ofNameMap D R f) (binderIndex D v) = binderIndex R (f v) := by
  simp [BinderMap.ofNameMap,binderIndex_lookup D v hv]

theorem BinderMap.ofNameMap_typed (D R : List Symbol) (f : Symbol → Symbol)
    (maps : ∀ v ∈ D, f v ∈ R) (ty : ∀ v, (f v).ty = v.ty) :
    (BinderMap.ofNameMap D R f).typed (binderTypes D) (binderTypes R) := by
  intro i a ht
  rw [binderTypes,← List.map_reverse,List.getElem?_map] at ht
  cases e : D.reverse[i]? with
  | none => simp [e] at ht
  | some v =>
    have hv : v ∈ D := List.mem_reverse.mp (List.mem_of_getElem? e)
    have eq : v.ty = a := Option.some.inj (by simpa [e] using ht)
    simp only [BinderMap.ofNameMap,e]
    rw [binderIndex_typed R (f v) (maps v hv),ty,eq]

theorem BinderMap.ofNameMap_injective (D R : List Symbol) (f : Symbol → Symbol)
    (nd : D.Nodup) (maps : ∀ v ∈ D, f v ∈ R)
    (inj : ∀ u ∈ D, ∀ v ∈ D, f u = f v → u = v) :
    (BinderMap.ofNameMap D R f).injOn (binderTypes D) := by
  intro i hi j hj e
  have hi' : i < D.reverse.length := by simpa [binderTypes] using hi
  have hj' : j < D.reverse.length := by simpa [binderTypes] using hj
  let u := D.reverse[i]
  let v := D.reverse[j]
  have eu : D.reverse[i]? = some u := List.getElem?_eq_getElem hi'
  have ev : D.reverse[j]? = some v := List.getElem?_eq_getElem hj'
  have hu : u ∈ D := List.mem_reverse.mp (List.mem_of_getElem? eu)
  have hv : v ∈ D := List.mem_reverse.mp (List.mem_of_getElem? ev)
  simp only [BinderMap.ofNameMap,eu,ev] at e
  have hu' := binderIndex_lookup R (f u) (maps u hu)
  have hv' := binderIndex_lookup R (f v) (maps v hv)
  rw [e,hv'] at hu'
  have eq := inj u hu v hv (Option.some.inj hu'.symm)
  exact (List.Nodup.getElem?_inj hi' ((List.reverse_perm D).nodup_iff.mpr nd)).mp
    (eu.trans ((congrArg some eq).trans ev.symm))

/-- A simultaneous name matcher acts by the corresponding typed binder
map in the bound-coordinate representation. -/
theorem abstractAll_ofNameMap (D R : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) (f : Symbol → Symbol)
    (maps : ∀ v ∈ D, f v ∈ R) (ty : ∀ v, (f v).ty = v.ty)
    (fixed : ∀ v, v ∉ D → f v = v)
    (fresh : ∀ v ∈ t.freeOccurrences, v ∉ D → v ∉ R) :
    abstractAll R (t.renameFree f) =
      (abstractAll D t).renameBound (BinderMap.ofNameMap D R f) := by
  apply abstractAll_change D R t a ht f ty
  intro v hv
  by_cases hm : v ∈ D
  · rw [nameSubst_selected R (f v) (maps v hm),nameSubst_selected D v hm,
      Term.renameBound,BinderMap.ofNameMap_index D R f v hm]
  · rw [fixed v hm,nameSubst_rigid R v (fresh v hv hm),nameSubst_rigid D v hm]
    rfl


theorem abstractAll_injective (vs : List Symbol) (t u : Term)
    (he : abstractAll vs t = abstractAll vs u) : t = u := by
  apply close_injective vs
  rw [close_bindLams,close_bindLams,he]

theorem binderIndex_of_lookup (vs : List Symbol) (nd : vs.Nodup) (i : Nat) (v : Symbol)
    (h : vs.reverse[i]? = some v) : binderIndex vs v = i := by
  have hv : v ∈ vs := List.mem_reverse.mp (List.mem_of_getElem? h)
  have h' := binderIndex_lookup vs v hv
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h').1
    ((List.reverse_perm vs).nodup_iff.mpr nd)).mp (h'.trans h.symm)

/-- Convert a bound-coordinate map into a named map, fixing all names
outside the selected domain. -/
@[expose] def nameMapOfBinder (D R : List Symbol) (ρ : BinderMap) : Symbol → Symbol :=
  fun v => if v ∈ D then (R.reverse[ρ (binderIndex D v)]?).getD v else v

theorem nameMapOfBinder_lookup (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R)) (v : Symbol) (hv : v ∈ D) :
    R.reverse[ρ (binderIndex D v)]? = some (nameMapOfBinder D R ρ v) ∧
      (nameMapOfBinder D R ρ v).ty = v.ty := by
  have h := typed _ _ (binderIndex_typed D v hv)
  rw [binderTypes,← List.map_reverse,List.getElem?_map] at h
  cases e : R.reverse[ρ (binderIndex D v)]? with
  | none => simp [e] at h
  | some w =>
    have ew : w.ty = v.ty := Option.some.inj (by simpa [e] using h)
    simp [nameMapOfBinder,hv,e,ew]

theorem nameMapOfBinder_maps (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R)) (v : Symbol) (hv : v ∈ D) :
    nameMapOfBinder D R ρ v ∈ R :=
  List.mem_reverse.mp (List.mem_of_getElem? (nameMapOfBinder_lookup D R ρ typed v hv).1)

theorem nameMapOfBinder_types (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R)) (v : Symbol) :
    (nameMapOfBinder D R ρ v).ty = v.ty := by
  by_cases hm : v ∈ D
  · exact (nameMapOfBinder_lookup D R ρ typed v hm).2
  · simp [nameMapOfBinder,hm]

theorem nameMapOfBinder_fixed (D R : List Symbol) (ρ : BinderMap) (v : Symbol)
    (h : v ∉ D) : nameMapOfBinder D R ρ v = v := by simp [nameMapOfBinder,h]

theorem nameMapOfBinder_inj (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R))
    (inj : ρ.injOn (binderTypes D)) (nd : R.Nodup) :
    ∀ u ∈ D, ∀ v ∈ D, nameMapOfBinder D R ρ u = nameMapOfBinder D R ρ v → u = v := by
  intro u hu v hv he
  have eu := (nameMapOfBinder_lookup D R ρ typed u hu).1
  have ev := (nameMapOfBinder_lookup D R ρ typed v hv).1
  have eq : ρ (binderIndex D u) = ρ (binderIndex D v) :=
    (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp eu).1
      ((List.reverse_perm R).nodup_iff.mpr nd)).mp (eu.trans ((congrArg some he).trans ev.symm))
  have eq' := inj _ (List.getElem?_eq_some_iff.mp (binderIndex_typed D u hu)).1
    _ (List.getElem?_eq_some_iff.mp (binderIndex_typed D v hv)).1 eq
  have e := binderIndex_lookup D u hu
  rw [eq',binderIndex_lookup D v hv] at e
  exact Option.some.inj e.symm

theorem nameMapOfBinder_onto (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R)) (nd : D.Nodup)
    (onto : ∀ j, j < (binderTypes R).length → ∃ i, i < (binderTypes D).length ∧ ρ i = j) :
    ∀ v ∈ R, ∃ w ∈ D, nameMapOfBinder D R ρ w = v := by
  intro v hv
  have lt := (List.getElem?_eq_some_iff.mp (binderIndex_typed R v hv)).1
  obtain ⟨i,hi,e⟩ := onto _ lt
  have hi' : i < D.reverse.length := by simpa [binderTypes] using hi
  let w := D.reverse[i]
  have ew : D.reverse[i]? = some w := List.getElem?_eq_getElem hi'
  have hw : w ∈ D := List.mem_reverse.mp (List.mem_of_getElem? ew)
  have eq := binderIndex_of_lookup D nd i w ew
  have hm := (nameMapOfBinder_lookup D R ρ typed w hw).1
  rw [eq,e,binderIndex_lookup R v hv] at hm
  exact ⟨w,hw,Option.some.inj hm.symm⟩

theorem abstractAll_fromBinder (D R : List Symbol) (ρ : BinderMap)
    (typed : ρ.typed (binderTypes D) (binderTypes R)) (nd : R.Nodup)
    (t : Term) (a : Ty) (ht : t.typeOf [] = some a)
    (fresh : ∀ v ∈ t.freeOccurrences, v ∉ D → v ∉ R) :
    abstractAll R (t.renameFree (nameMapOfBinder D R ρ)) =
      (abstractAll D t).renameBound ρ := by
  apply abstractAll_change D R t a ht _ (nameMapOfBinder_types D R ρ typed)
  intro v hv
  by_cases hm : v ∈ D
  · have r := nameMapOfBinder_maps D R ρ typed v hm
    have hlookup := (nameMapOfBinder_lookup D R ρ typed v hm).1
    rw [nameSubst_selected R _ r,nameSubst_selected D v hm,Term.renameBound,
      binderIndex_of_lookup R nd _ _ hlookup]
  · rw [nameMapOfBinder_fixed D R ρ v hm,nameSubst_rigid R v (fresh v hv hm),
      nameSubst_rigid D v hm]
    rfl

/-- A typed bijection of the actual external binder coordinates relating
both input terms induces one simultaneous permuting matcher on the
opened name vectors. -/
theorem bound_pair_matcher (q r : AUP) (qw : q.wellFormed) (rw : r.wellFormed)
    (ρ : BinderMap) (typed : ρ.typed (binderTypes q.args) (binderTypes r.args))
    (inj : ρ.injOn (binderTypes q.args))
    (onto : ∀ j, j < (binderTypes r.args).length →
      ∃ i, i < (binderTypes q.args).length ∧ ρ i = j)
    (fresh : ∀ v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences, v ∉ q.args → v ∉ r.args)
    (left : (abstractAll q.args q.left).renameBound ρ = abstractAll r.args r.left)
    (right : (abstractAll q.args q.right).renameBound ρ = abstractAll r.args r.right) :
    PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)]
      (nameMapOfBinder q.args r.args ρ) := by
  refine ⟨nameMapOfBinder_maps _ _ _ typed,nameMapOfBinder_onto _ _ _ typed qw.2.1 onto,
    nameMapOfBinder_inj _ _ _ typed inj rw.2.1,nameMapOfBinder_types _ _ _ typed,
    nameMapOfBinder_fixed _ _ _,?_⟩
  have hl := abstractAll_fromBinder q.args r.args ρ typed rw.2.1 q.left q.result
    qw.2.2.1.hasType (fun v hv => fresh v (List.mem_append_left _ hv))
  have hr := abstractAll_fromBinder q.args r.args ρ typed rw.2.1 q.right q.result
    qw.2.2.2.hasType (fun v hv => fresh v (List.mem_append_right _ hv))
  rw [left] at hl
  rw [right] at hr
  simp [Problem.left,Problem.right,abstractAll_injective r.args _ _ hl,
    abstractAll_injective r.args _ _ hr]


/-- Free abstraction preserves the long-normal and neutral grammars:
an occurrence of the selected free symbol becomes a typed bound index. -/
theorem LongNormal.abstract {Γ : Context} {t : Term} {a : Ty} (h : LongNormal Γ t a) :
    ∀ (pre post : Context) (v : Symbol), Γ = pre ++ post →
      LongNormal (pre ++ v.ty :: post) (abstractFree v pre.length t) a :=
  LongNormal.rec
    (motive_1 := fun Γ t a _ => ∀ (pre post : Context) (v : Symbol), Γ = pre ++ post →
      LongNormal (pre ++ v.ty :: post) (abstractFree v pre.length t) a)
    (motive_2 := fun Γ t a _ => ∀ (pre post : Context) (v : Symbol), Γ = pre ++ post →
      Neutral (pre ++ v.ty :: post) (abstractFree v pre.length t) a)
    (fun _ ih pre post v e => .base (ih pre post v e))
    (fun _ ih pre post v e => .lam (ih (_ :: pre) post v (congrArg (List.cons _) e)))
    (fun {Γ} {i} {a} ht pre post v e => by
      have h : (abstractFree v pre.length (.bound i)).typeOf (pre ++ v.ty :: post) = some a :=
        (abstract_typeOf v pre post (.bound i)).trans (e ▸ ht)
      simp only [abstractFree] at h ⊢
      exact .bound h)
    (fun Γ w pre post v e => by
      by_cases he : v = w
      · subst w
        simp only [abstractFree,ite_true]
        exact .bound (by rw [List.getElem?_append_right (by omega)]; simp)
      · simpa [abstractFree,he] using (Neutral.free (pre ++ v.ty :: post) w))
    (fun Γ w pre post v e => .const _ _)
    (fun _ _ ihf ihx pre post v e => .app (ihf pre post v e) (ihx pre post v e))
    h

theorem LongNormal.abstractAll {t : Term} {a : Ty} (h : LongNormal [] t a)
    (vs : List Symbol) : LongNormal (binderTypes vs) (abstractAll vs t) a := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    rw [binderTypes_cons]
    unfold Papers.higher_order_pattern_anti_unification.abstractAll
    have ha := ih.abstract (binderTypes vs) [] v (by simp)
    simpa only [List.append_nil,List.length_map,List.length_reverse,binderTypes] using ha

theorem abstractFree_head (v : Symbol) (k : Nat) (t : Term) :
    (abstractFree v k t).head = abstractFree v k t.head := by
  induction t with
  | bound i | const i | lam _ _ => rfl
  | free w => by_cases e : v = w <;> simp [abstractFree,e,Term.head]
  | app f x ihf ihx => exact ihf

theorem Term.abstractAll_head (vs : List Symbol) (t : Term) :
    (abstractAll vs t).head = abstractAll vs t.head := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [abstractAll,abstractFree_head,ih]

/-- Clash in bound coordinates: distinct heads, or a shared free head.
The latter is not rigid because it is not a selected bound variable. -/
@[expose] def boundClash (t u : Term) : Prop :=
  t.head ≠ u.head ∨ ∃ v, t.head = .free v ∧ u.head = .free v

theorem abstracted_clash (q : AUP) (h : clash q) :
    boundClash (abstractAll q.args q.left) (abstractAll q.args q.right) := by
  rw [boundClash,Term.abstractAll_head,Term.abstractAll_head]
  rcases h with h | ⟨v,hl,hr,hv⟩
  · exact Or.inl (fun eq => h (abstractAll_injective q.args _ _ eq))
  · exact Or.inr ⟨v,by rw [hl,abstractAll_free_rigid q.args v hv],
      by rw [hr,abstractAll_free_rigid q.args v hv]⟩

theorem solChild_clash (q : AUP) (Y : Symbol) (h : clash q) : clash (solChild q Y) := by
  rcases h with h | ⟨v,l,r,hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,l,r,fun he => hm (List.mem_filter.mp he).1⟩

/-- Every store element created by Sol is a base-type clash; Mer only
deletes store entries. -/
@[expose] def State.storeClashes (st : State) : Prop :=
  ∀ q ∈ st.store, clash q

theorem Step.preservesStoreClashes {st st' : State} (h : Step st st') (hc : st.storeClashes) :
    st'.storeClashes := by
  intro p hp
  cases h with
  | dec => exact hc p hp
  | abs => exact hc p hp
  | sol q rest Y b wf perm ty cl fr yt =>
    rcases List.mem_cons.mp hp with e | hp
    · subst p
      exact solChild_clash q Y cl
    · exact hc p hp
  | mer q r rest f wf perm mat =>
    rcases List.mem_cons.mp hp with e | hp
    · subst p
      exact hc q (perm.mem_iff.mpr List.mem_cons_self)
    · exact hc p (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))

theorem Steps.preservesStoreClashes {st final : State} {n : Nat}
    (h : Steps st n final) (hc : st.storeClashes) : final.storeClashes := by
  induction h with
  | refl => exact hc
  | cons h _ ih => exact ih (h.preservesStoreClashes hc)

end Papers.higher_order_pattern_anti_unification
