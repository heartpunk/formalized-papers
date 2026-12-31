module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3.
Canonical specialization of arbitrary competing free-head patterns.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.TreeCovariance

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Anonymous typed binders selected by the occurrence's argument
indices. The fallback cannot occur for a well-typed BoundArguments. -/
@[expose] def selectedBinders (Γ : Context) (is : List Nat) : List Symbol :=
  is.map (fun i => ⟨"",Γ[i]?.getD (.base "")⟩)

theorem BoundArguments.selected_types {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) :
    args.map (Term.typeOf Γ) = (selectedBinders Γ is).map (fun v => some v.ty) := by
  induction h with
  | nil => rfl
  | cons ht he h ih =>
    simp only [selectedBinders,List.map_cons] at ih ⊢
    rw [← ih,ht]
    exact congrArg (fun s => s :: _) (he.conv ht).typed.1

theorem selectedBinders_length (Γ : Context) (is : List Nat) :
    (selectedBinders Γ is).length = is.length := List.length_map _

theorem selectedBinders_type {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) (v : Symbol) (b : Ty)
    (ht : ((Term.free v).apps args).typeOf Γ = some b) :
    v.ty = arrowVector (selectedBinders Γ is) b := by
  have e := apps_head_type Γ (.free v) args ((selectedBinders Γ is).map Symbol.ty) b
    (by simpa [List.map_map,Function.comp_def] using h.selected_types) ht
  simpa [Term.typeOf,arrowVector,List.foldr_map] using Option.some.inj e


theorem BoundArguments.valid {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) : ∀ i ∈ is, i < Γ.length := by
  induction h with
  | nil => intro i hm; cases hm
  | cons ht he h ih =>
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (List.getElem?_eq_some_iff.mp ht).1
    · exact ih i hm

theorem selectedEmbedding_typed {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) :
    (BinderMap.bindArgs id is).typed (binderTypes (selectedBinders Γ is)) Γ := by
  intro i a ht
  have lt : i < is.length := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    simpa [binderTypes,selectedBinders] using this
  rw [BinderMap.bindArgs_lookup id is i lt]
  have valid : i < is.reverse.length := by simpa using lt
  have v := h.valid is.reverse[i] (List.mem_reverse.mp (List.getElem_mem valid))
  simp only [binderTypes,selectedBinders,List.map_map,← List.map_reverse] at ht
  rw [List.getElem?_eq_getElem (by simpa using valid),List.getElem_map] at ht
  change some (Γ[is.reverse[i]]?.getD (.base "")) = some a at ht
  rw [
    List.getElem?_eq_getElem v] at ht
  rw [List.getElem?_eq_getElem v]
  exact ht

theorem selectedEmbedding_inj (Γ : Context) (is : List Nat) (nd : is.Nodup) :
    (BinderMap.bindArgs id is).injOn (binderTypes (selectedBinders Γ is)) := by
  intro i hi j hj e
  have hi' : i < is.length := by simpa [binderTypes,selectedBinders] using hi
  have hj' : j < is.length := by simpa [binderTypes,selectedBinders] using hj
  rw [BinderMap.bindArgs_lookup id is i hi',BinderMap.bindArgs_lookup id is j hj'] at e
  have nd' := (List.reverse_perm is).nodup_iff.mpr nd
  apply (List.Nodup.getElem?_inj (by simpa using hi') nd').mp
  rw [List.getElem?_eq_getElem (by simpa using hi'),List.getElem?_eq_getElem (by simpa using hj'),e]

theorem selectedEmbedding_cover (Γ : Context) (is : List Nat) (i : Nat) (hm : i ∈ is) :
    ∃ j, j < (binderTypes (selectedBinders Γ is)).length ∧ BinderMap.bindArgs id is j = i := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
  have lt : j < is.length := by simpa using hj
  refine ⟨j,by simpa [binderTypes,selectedBinders] using lt,?_⟩
  rw [BinderMap.bindArgs_lookup id is j lt,e]

/-- The closed specialization image at one free-head occurrence.
It abstracts the entire computed subtree, including a rigid Dec
subtree when the competing pattern uses a free head there. -/
@[expose] def specializeImage (Γ : Context) (is : List Nat) (p : Term) : Term :=
  bindLams (selectedBinders Γ is)
    (p.renameBound ((BinderMap.bindArgs id is).inverseOn is.length))

theorem specializeImage_correct {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (v : Symbol) (b : Ty) (p : Term)
    (hp : LongNormal Γ p b) (ht : ((Term.free v).apps args).typeOf Γ = some b)
    (cover : ∀ i ∈ p.boundSupport, i ∈ is) :
    LongNormal [] (specializeImage Γ is p) v.ty ∧
      Conv Γ b ((specializeImage Γ is p).apps args) p := by
  let vs := selectedBinders Γ is
  let η := BinderMap.bindArgs id is
  have len : (binderTypes vs).length = is.length := by simp [vs,binderTypes,selectedBinders]
  have ⟨hn,e⟩ := hp.inverseEmbedding η (selectedEmbedding_typed ha)
    (fun i hm => selectedEmbedding_cover Γ is i (cover i hm))
  rw [len] at hn e
  -- Reinsert the canonical argument binders in application order.
  have norm : LongNormal [] (specializeImage Γ is p) v.ty := by
    rw [selectedBinders_type ha v b ht]
    apply LongNormal.bindLams
    simpa [specializeImage,vs,η] using hn
  have appType : ((specializeImage Γ is p).apps args).typeOf Γ = some b := by
    rw [← ht]
    apply Term.typeOf_apps_congr
    · exact ((Conv.refl norm.hasType).weakenClosed Γ).typed.1
    · rfl
  have hc := long_apply_renamed ha [] id _ _ b norm (by intro i a hh; cases hh)
    (by simpa [Term.renameBound_id] using appType)
  rw [Term.renameBound_id] at hc
  have peel : (specializeImage Γ is p).peelLams is.length =
      p.renameBound (η.inverseOn is.length) := by
    unfold specializeImage
    simpa only [selectedBinders_length] using Term.peel_bindLams
      (selectedBinders Γ is) (p.renameBound (η.inverseOn is.length))
  rw [peel,e] at hc
  exact ⟨norm,hc.2⟩

theorem selectedBinders_same {Γ Δ : Context} {is js : List Nat} {args args' : List Term}
    (ha : BoundArguments Γ is args) (ha' : BoundArguments Δ js args')
    (v : Symbol) (b : String)
    (ht : ((Term.free v).apps args).typeOf Γ = some (.base b))
    (ht' : ((Term.free v).apps args').typeOf Δ = some (.base b)) :
    selectedBinders Γ is = selectedBinders Δ js := by
  have e := (selectedBinders_type ha v (.base b) ht).symm.trans
    (selectedBinders_type ha' v (.base b) ht')
  have hty := foldr_arr_base_inj ((selectedBinders Γ is).map Symbol.ty)
    ((selectedBinders Δ js).map Symbol.ty) b (by simpa [arrowVector,List.foldr_map] using e)
  have aux (Γ : Context) (is : List Nat) :
      ((selectedBinders Γ is).map Symbol.ty).map (fun a => Symbol.mk "" a) =
        selectedBinders Γ is := by simp [selectedBinders,List.map_map,Function.comp_def]
  rw [← aux Γ is,← aux Δ js,hty]

/-- The canonical-coordinate pullback preserves all selected arguments
in their application order. -/
theorem selectedEmbedding_inverse_vector (Γ : Context) (is : List Nat) (nd : is.Nodup) :
    is.map ((BinderMap.bindArgs id is).inverseOn is.length) = (List.range is.length).reverse := by
  apply List.reverse_inj.mp
  rw [← List.map_reverse,List.reverse_reverse]
  apply List.ext_get
  · simp
  · intro i hi hj
    have lt : i < is.length := by simpa using hi
    change (is.reverse.map ((BinderMap.bindArgs id is).inverseOn is.length))[i] =
      (List.range is.length)[i]
    rw [List.getElem_map,List.getElem_range]
    rw [← BinderMap.bindArgs_lookup id is i lt]
    have ee := (BinderMap.bindArgs id is).inverseOn_left _
      (selectedEmbedding_inj Γ is nd) i (by simpa [binderTypes,selectedBinders] using lt)
    simpa [binderTypes,selectedBinders] using ee

theorem inverseEmbedding_partial {Γ Δ : Context} (η : BinderMap) (ht : η.typed Δ Γ)
    (supp : List Nat) (cover : ∀ i ∈ supp, ∃ j, j < Δ.length ∧ η j = i) :
    PartialBinderMap Γ Δ supp (η.inverseOn Δ.length) := by
  refine ⟨?_,?_⟩
  · intro i hm d hlook
    obtain ⟨e,lt⟩ := η.inverseOn_image Δ.length i (cover i hm)
    have h := ht _ Δ[η.inverseOn Δ.length i] (List.getElem?_eq_getElem lt)
    rw [e,hlook] at h
    rw [List.getElem?_eq_getElem lt,Option.some.inj h.symm]
  · intro i hi j hj e
    rw [← (η.inverseOn_image Δ.length i (cover i hi)).1,
      ← (η.inverseOn_image Δ.length j (cover j hj)).1,e]

/-- The chosen specialization images at repeated free-head occurrences
are literally identical, including when such occurrences encompass a
whole rigid subtree of the computed least generalizer. -/
theorem specializeImage_coherent {final : State} {Γ Δ : Context}
    {is js : List Nat} {args args' : List Term} {l r p l' r' p' : Term}
    (hw : final.wellFormed) (hs : final.scoped) (cl : final.storeClashes)
    (sat : final.mergeSaturated)
    (ha : BoundArguments Γ is args) (ha' : BoundArguments Δ js args')
    (nd : is.Nodup) (nd' : js.Nodup) (v : Symbol) (b : String)
    (σ τ : Substitution) (hσ : (σ v).typeOf [] = some v.ty)
    (hτ : (τ v).typeOf [] = some v.ty)
    (h : BoundTree final Γ (.base b) l r p)
    (h' : BoundTree final Δ (.base b) l' r' p')
    (cv : Conv Γ (.base b) (((Term.free v).apps args).substFree σ) l)
    (cw : Conv Γ (.base b) (((Term.free v).apps args).substFree τ) r)
    (cv' : Conv Δ (.base b) (((Term.free v).apps args').substFree σ) l')
    (cw' : Conv Δ (.base b) (((Term.free v).apps args').substFree τ) r')
    (ht : ((Term.free v).apps args).typeOf Γ = some (.base b))
    (ht' : ((Term.free v).apps args').typeOf Δ = some (.base b)) :
    specializeImage Γ is p = specializeImage Δ js p' := by
  let C := binderTypes (selectedBinders Γ is)
  let D := binderTypes (selectedBinders Δ js)
  let η := BinderMap.bindArgs id is
  let θ := BinderMap.bindArgs id js
  let ρ := η.inverseOn is.length
  let ρ' := θ.inverseOn js.length
  have syms := selectedBinders_same ha ha' v b ht ht'
  have types : C = D := congrArg binderTypes syms
  have len : C.length = is.length := by simp [C,binderTypes,selectedBinders]
  have len' : D.length = js.length := by simp [D,binderTypes,selectedBinders]
  have lengths : is.length = js.length := len.symm.trans (types ▸ len')
  obtain ⟨hl,hr,hp⟩ := h.normal hw
  obtain ⟨hl',hr',hp'⟩ := h'.normal hw
  have support : ∀ i ∈ l.boundSupport ++ r.boundSupport, i ∈ is := by
    intro i hm
    rcases List.mem_append.mp hm with hm | hm
    · exact free_head_support_subset ha v σ hσ l _ hl cv i hm
    · exact free_head_support_subset ha v τ hτ r _ hr cw i hm
  have support' : ∀ i ∈ l'.boundSupport ++ r'.boundSupport, i ∈ js := by
    intro i hm
    rcases List.mem_append.mp hm with hm | hm
    · exact free_head_support_subset ha' v σ hσ l' _ hl' cv' i hm
    · exact free_head_support_subset ha' v τ hτ r' _ hr' cw' i hm
  have pm := inverseEmbedding_partial η (selectedEmbedding_typed ha) _
    (fun i hm => selectedEmbedding_cover Γ is i (support i hm))
  have pm' := inverseEmbedding_partial θ (selectedEmbedding_typed ha') _
    (fun i hm => selectedEmbedding_cover Δ js i (support' i hm))
  rw [len] at pm
  rw [len'] at pm'
  have tree := h.renamePartial hw C ρ pm
  have tree' := h'.renamePartial hw D ρ' pm'
  rw [← types] at tree'
  -- Compare through a map from the first occurrence to the second.
  let κ : BinderMap := θ ∘ ρ
  have corr : is.map κ = js := by
    change is.map (θ ∘ ρ) = js
    rw [← List.map_map,selectedEmbedding_inverse_vector Γ is nd,lengths]
    apply List.reverse_inj.mp
    rw [← List.map_reverse,List.reverse_reverse]
    apply List.ext_get
    · simp
    · intro i hi hj
      have lt : i < js.length := by simpa using hj
      change ((List.range js.length).map θ)[i] = js.reverse[i]
      rw [List.getElem_map,List.getElem_range]
      exact BinderMap.bindArgs_lookup id js i lt
  obtain ⟨e,e'⟩ := repeated_free_head_pair_match ha ha' v σ τ hσ hτ l r l' r' _
    hl hr hl' hr' cv cw cv' cw' κ corr
  have leftEq : l.renameBound ρ = l'.renameBound ρ' := by
    rw [← e,Term.renameBound_comp]
    apply Term.renameBound_agree_support
    intro i hm
    have ⟨j,hj,he⟩ := selectedEmbedding_cover Γ is i (support i (List.mem_append_left _ hm))
    have hlt : ρ i < js.length := by
      rw [← lengths]
      exact (η.inverseOn_image is.length i ⟨j,by simpa [C,
        binderTypes,selectedBinders] using hj,he⟩).2
    change ρ i = ρ' (θ (ρ i))
    symm
    simpa [ρ',binderTypes,selectedBinders] using θ.inverseOn_left _ (selectedEmbedding_inj
      Δ js nd') _ (by simpa [binderTypes,selectedBinders] using hlt)
  have rightEq : r.renameBound ρ = r'.renameBound ρ' := by
    rw [← e',Term.renameBound_comp]
    apply Term.renameBound_agree_support
    intro i hm
    have ⟨j,hj,he⟩ := selectedEmbedding_cover Γ is i (support i (List.mem_append_right _ hm))
    have hlt : ρ i < js.length := by
      rw [← lengths]
      exact (η.inverseOn_image is.length i ⟨j,by simpa [C,
        binderTypes,selectedBinders] using hj,he⟩).2
    change ρ i = ρ' (θ (ρ i))
    symm
    simpa [ρ',binderTypes,selectedBinders] using θ.inverseOn_left _ (selectedEmbedding_inj
      Δ js nd') _ (by simpa [binderTypes,selectedBinders] using hlt)
  have body := tree.unique hw hs cl sat _ _ _ tree' leftEq rightEq
  unfold specializeImage
  rw [syms]
  exact congrArg (bindLams (selectedBinders Δ js)) body

end Papers.higher_order_pattern_anti_unification
