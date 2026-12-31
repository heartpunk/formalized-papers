module

/- Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 2, §6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Common instantiation for the compact linked calls. -/
public import Papers.higher_order_pattern_anti_unification.Linked

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Select the input recovered by the chosen substitution. -/
@[expose] def choose (d : Side) (t s : Term) : Term :=
  match d with
  | .left => t
  | .right => s

/-- Reference live positions. -/
@[expose] def Hole.live (q : Hole) := restrictTo q.ctx.length q.support

theorem live_mem (q : Hole) (h : q.scoped) (i : Nat) : i ∈ q.live ↔ i ∈ q.support := by
  rw [Hole.live, restrictTo_mem]
  exact ⟨And.right,fun m => ⟨h i m,m⟩⟩

/-- Abstract the chosen side directly from the representative. The
default is unreachable for actual slots by templates_spec. -/
@[expose] def image (batch : Batch) (d : Side) (id : Nat) : Term :=
  match batch.holes[id]? with
  | some q => specializeImage q.ctx q.live (choose d q.left q.right)
  | none => .bound 0

theorem inverse_pair {Γ Δ : Context} (is : List Nat) (ρ : BinderMap)
    (nd : is.Nodup) (nd' : (is.map ρ).Nodup)
    (same : selectedBinders Γ is = selectedBinders Δ (is.map ρ))
    (t : Term) (cov : ∀ i ∈ t.boundSupport, i ∈ is) :
    specializeImage Γ is t = specializeImage Δ (is.map ρ) (t.renameBound ρ) := by
  have eq := selectedEmbedding_inverse_vector Γ is nd
  have eq' := selectedEmbedding_inverse_vector Δ _ nd'
  rw [List.length_map] at eq'
  have e := eq.trans eq'.symm
  rw [List.map_map] at e
  unfold specializeImage
  rw [same,Term.renameBound_comp,List.length_map]
  apply congrArg
  exact Term.renameBound_agree_support _ _ _ (fun i hi =>
    List.map_inj_left.mp e i (cov i hi))

theorem instantiate (q r : Hole) (h : q.signature = r.signature)
    (scope : q.scoped) (id limit : Nat) (b : String) (t u : Term)
    (hn : LongNormal r.ctx u (.base b)) (e : t.renameBound (q.align r) = u)
    (cover : ∀ i ∈ t.boundSupport, i ∈ q.support) :
    let c : Template := ⟨id,b,specs q q.live⟩
    let img := specializeImage q.ctx q.live t
    img.typeOf [] = some (c.symbol limit).ty ∧
      ∀ σ : Substitution, σ (c.symbol limit) = img →
        Conv r.ctx (.base b) ((c.call limit r).substFree σ) u := by
  have live := fun i => (live_mem q scope i).mp
  have nd : q.live.Nodup := live_nodup q
  have nd' := align_nodup q r _ h nd live
  have ha := actuals_shape q q _ rfl scope live
  have v : q.live.map (q.align q) = q.live := by
    calc
      _ = q.live.map (fun i => i) := List.map_congr_left
        (fun i hi => original_first q.support i (live i hi))
      _ = _ := List.map_id _
  rw [v] at ha
  have ha' := actuals_shape q r _ h scope live
  have ht := (call_pattern q q id limit b _ rfl scope nd live).1.hasType
  have ht' := (call_pattern q r id limit b _ h scope nd live).1.hasType
  let c : Template := ⟨id,b,specs q q.live⟩
  have same := selectedBinders_same ha ha' (c.symbol limit) b ht ht'
  have incl (i : Nat) (hi : i ∈ t.boundSupport) := (live_mem q scope i).mpr (cover i hi)
  have agree := inverse_pair _ _ nd nd' same t incl
  rw [e] at agree
  have cov : ∀ i ∈ u.boundSupport, i ∈ q.live.map (q.align r) := by
    rw [← e,Term.boundSupport_rename]
    exact fun i hi => List.mem_map.mpr (by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact ⟨j,incl j hj,rfl⟩)
  obtain ⟨typed,cv⟩ := specializeImage_correct ha' (c.symbol limit) _ _ hn ht' cov
  rw [← agree] at typed cv
  refine ⟨typed.hasType,?_⟩
  intro σ im
  change σ (c.symbol limit) = _ at im
  change Conv _ _ ((c.call limit r).substFree σ) _
  rw [Template.call,Term.substFree_apps,Term.substFree,im]
  exact (by
    change Conv _ _ ((_ : Term).apps ((actuals _ (specs q q.live)).map (Term.substFree σ))) _
    rw [ha'.substFree_fixed σ]
    exact cv)

theorem Link.instance {batch : Batch} {j : Nat} {c : Template}
    (h : Link batch j c) (sc : ∀ q ∈ batch.holes, q.scoped) (d : Side) (limit : Nat) :
    (image batch d c.id).typeOf [] = some (c.symbol limit).ty ∧
    ∀ r, batch.holes[j]? = some r →
      ∀ σ : Substitution, σ (c.symbol limit) = image batch d c.id →
        Conv r.ctx (.base c.result) ((c.call limit r).substFree σ) (choose d r.left r.right) := by
  obtain ⟨q,r,hq,hr,same,ps,l,k,_⟩ := h
  have scope := sc q (List.mem_of_getElem? hq)
  have corr := (align_correct q r same).2
  have p := instantiate q r same scope c.id limit c.result (choose d q.left q.right)
    (choose d r.left r.right) (by cases d; exact l; exact k)
    (by cases d; exact corr.1; exact corr.2)
    (by cases d; exact fun i hi => List.mem_append_left _ hi;
        exact fun i hi => List.mem_append_right _ hi)
  have eq : (⟨c.id,c.result,specs q q.live⟩ : Template) = c := by
    rw [Hole.live,← ps]
  dsimp only at p
  rw [eq] at p
  rw [image,hq]
  refine ⟨p.1,?_⟩
  intro u hu
  have e := Option.some.inj (hu.symm.trans hr)
  subst u
  exact p.2

/-- Finite substitution by representative row. Duplicate entries at
repeated occurrences are proved to have the same image. -/
@[expose] def instances (b : Batch) (v : Slots) (d : Side) (limit : Nat) :
    FiniteSubstitution :=
  (v.toList.filterMap id).map (fun c => (c.symbol limit, image b d c.id))

theorem instances_apply (b : Batch) (v : Slots) (d : Side) (limit : Nat) (c : Template)
    (h : some c ∈ v.toList) :
    (instances b v d limit).apply (c.symbol limit) = image b d c.id := by
  have real : RealizesImages (instances b v d limit).apply (instances b v d limit) := by
    apply FiniteSubstitution.apply_of_coherent
    intro x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact congrArg (image b d) (Template.id_eq u w limit e)
  exact real (c.symbol limit,image b d c.id)
    (List.mem_map.mpr ⟨c,List.mem_filterMap.mpr ⟨_,h,rfl⟩,rfl⟩)

theorem instances_typed (b : Batch) (v : Slots) (d : Side) (limit : Nat)
    (sc : ∀ q ∈ b.holes, q.scoped)
    (len : v.size = b.holes.length)
    (valid : ∀ j, j < b.holes.length → ∃ c, v[j]? = some (some c) ∧ Link b j c) :
    ∀ x, ((instances b v d limit).apply x).typeOf [] = some x.ty := by
  apply FiniteSubstitution.apply_typed_of_entries
  intro x hx
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp h
  change u = some c at e
  subst u
  obtain ⟨j,he⟩ := List.mem_iff_getElem?.mp hu
  have hj := (List.getElem?_eq_some_iff.mp he).1
  rw [Array.length_toList,len] at hj
  obtain ⟨w,hw,link⟩ := valid j hj
  have h' : v[j]? = some (some c) := by simpa using he
  have eq := Option.some.inj (Option.some.inj (hw.symm.trans h'))
  subst w
  exact (link.instance sc d limit).1

end Papers.higher_order_pattern_anti_unification.Compact
