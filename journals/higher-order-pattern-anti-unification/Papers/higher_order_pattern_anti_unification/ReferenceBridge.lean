module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §6, Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Changing representative orientation between the two executors. -/
public import Papers.higher_order_pattern_anti_unification.Images

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- The local coordinates of a reference store equation. -/
@[expose] def stored (q : AUP) : Hole :=
  ⟨binderTypes q.args, abstractAll q.args q.left, abstractAll q.args q.right⟩

/-- View a disagreement in the context of a particular occurrence. -/
@[expose] def Hole.embed (q : Hole) (Γ : Context) (ρ : BinderMap) : Hole :=
  ⟨Γ, q.left.renameBound ρ, q.right.renameBound ρ⟩

theorem embed_signature (q : Hole) (Γ : Context) (ρ : BinderMap) (scope : q.scoped)
    (ht : ρ.typed q.ctx Γ) (hi : ρ.injOn q.ctx) :
    q.signature = (q.embed Γ ρ).signature :=
  Corresponds.signature ⟨PartialBinderMap.ofFull ht hi scope,rfl,rfl⟩ scope

theorem embed_call (c : Template) (limit : Nat) (q : Hole) (Γ : Context) (ρ : BinderMap)
    (r : Hole) (h : r.signature = q.signature) (ps : c.params = specs r r.live) :
    (c.call limit q).renameBound ρ = c.call limit (q.embed Γ ρ) := by
  have refs := (align_correct r q h)
  have via : Corresponds r q (r.align q) := refs
  have e : (q.embed Γ ρ).support = q.support.map ρ := by
    simp [Hole.support, Hole.embed, Term.boundSupport_rename]
  rw [Template.call,Template.call,Term.renameBound_apps,Term.renameBound,ps,
    actuals_spec,actuals_spec,List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro i hi
  have m := ((restrictTo_mem _ _ _).mp hi).2
  have eq : ρ (r.align q i) = r.align (q.embed Γ ρ) i := by
    have lt : first r.support i < r.support.length :=
      List.findIdx_lt_length_of_exists (p := fun j => decide (j = i)) ⟨i,m,decide_eq_true rfl⟩
    have lt' : first r.support i < q.support.length := by
      rw [via.support, List.length_map]
      exact lt
    simp only [Hole.align, Function.comp_apply, original,e,List.getElem?_map,
      List.getElem?_eq_getElem lt', Option.map_some, Option.getD_some]
  simp only [Function.comp_apply]
  rw [((etaExpand_correct _ _).renameBound ρ).functional, Term.renameBound,eq]

/-- Select the same template for each occurrence of a stored pair.
Used to construct a finite specialization witness from the store. -/
@[expose] def selected (b : Batch) (k : Signature) (base : String) : Option Template := do
  let i ← b.leader k
  let q ← b.holes[i]?
  return ⟨i,base,specs q q.live⟩

/-- An oriented call at an actual hole of the compact frame. -/
@[expose] def Oriented (b : Batch) (limit : Nat) (r : Hole) (p : Term) :=
  ∃ (c : Template) (q : Hole), b.leader r.signature = some c.id ∧
    b.holes[c.id]? = some q ∧ q.signature = r.signature ∧ q.scoped ∧
    c.params = specs q q.live ∧ p = c.call limit r ∧
    LongNormal r.ctx r.left (.base c.result)

theorem Link.oriented {b : Batch} {j : Nat} {c : Template} (link : Link b j c)
    (sc : ∀ q ∈ b.holes, q.scoped) (limit : Nat) (r : Hole) (h : b.holes[j]? = some r) :
    Oriented b limit r (c.call limit r) := by
  obtain ⟨q,u,hq,hu,same,ps,l,_,leader,_⟩ := link
  have e := Option.some.inj (hu.symm.trans h)
  subst u
  exact ⟨c,q,leader,hq,same,sc q (List.mem_of_getElem? hq),ps,rfl,l⟩

/-- Reference variable image for specialization to the compact output. -/
@[expose] def backImage (b : Batch) (limit : Nat) (q : AUP) : Term :=
  match selected b (stored q).signature (lastBase q.result) with
  | none => .free q.generalizer
  | some c =>
    let t := bindLams q.args (c.call limit (stored q))
    if t.typeOf [] = some q.generalizer.ty then t else .free q.generalizer

theorem backImage_typed (b : Batch) (limit : Nat) (q : AUP) :
    (backImage b limit q).typeOf [] = some q.generalizer.ty := by
  unfold backImage
  split
  · rfl
  · dsimp only
    split
    · assumption
    · rfl

/-- A finite substitution with one image per actual store entry. -/
@[expose] def back (b : Batch) (limit : Nat) (st : State) : FiniteSubstitution :=
  st.store.map fun q => (q.generalizer,backImage b limit q)

theorem back_typed (b : Batch) (limit : Nat) (st : State) :
    ∀ v, ((back b limit st).apply v).typeOf [] = some v.ty := by
  apply FiniteSubstitution.apply_typed_of_entries
  intro r hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  exact backImage_typed _ _ _

theorem back_apply (b : Batch) (limit : Nat) (st : State) (hw : st.wellFormed)
    (q : AUP) (hq : q ∈ st.store) :
    (back b limit st).apply q.generalizer = backImage b limit q := by
  have real : RealizesImages (back b limit st).apply (back b limit st) := by
    apply FiniteSubstitution.apply_of_coherent
    intro x hx y hy e
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have eq := AUP.unique_generalizer _ hw.2.1 u v (List.mem_append_right _ hu)
      (List.mem_append_right _ hv) e
    exact congrArg (backImage b limit) eq
  exact real _ (List.mem_map.mpr ⟨_,hq,rfl⟩)

/-- Applying a reabstracted body to a reference call in any admitted
embedding recovers that body's translation into the occurrence context. -/
theorem embedded_apply (q : AUP) (qw : q.wellFormed) (b : String) (ty : q.result = .base b)
    (fr : q.generalizer ∉ q.args) (Γ : Context) (ρ : BinderMap)
    (ht : ρ.typed (binderTypes q.args) Γ) (u : Term)
    (hu : LongNormal (binderTypes q.args) u q.result) (σ : Substitution)
    (e : σ q.generalizer = bindLams q.args u) :
    Conv Γ (.base b) (((abstractAll q.args q.call).renameBound ρ).substFree σ)
      (u.renameBound ρ) := by
  let ts := q.args.map fun w => etaExpand w.ty (.bound (binderIndex q.args w))
  let is := q.args.map (binderIndex q.args)
  have ha := (binderArguments q.args q.args (fun _ m => m)).renameBound Γ ρ ht
  have closed : LongNormal [] (bindLams q.args u) q.generalizer.ty := by
    rw [show q.generalizer.ty = arrowVector q.args q.result from qw.1]
    exact LongNormal.bindLams _ (by simpa)
  have fixed : (bindLams q.args u).renameBound ρ = bindLams q.args u := by
    rw [closed.renameBound_agree ρ id (by simp),Term.renameBound_id]
  have applied : Term.typeOf Γ
      (((bindLams q.args u).renameBound ρ).apps (ts.map (Term.renameBound ρ)))
      = some q.result := by
    have h := neutralBinderApps q.args q.args (.free q.generalizer) q.result
      (by rw [← show q.generalizer.ty = arrowVector q.args q.result from qw.1]; exact .free _ _)
      (fun _ m => m)
    have t := (h.renameBound Γ ρ ht).hasType
    rw [Term.renameBound_apps,Term.renameBound] at t
    rw [fixed]
    exact (Term.typeOf_apps_congr Γ _ (.free q.generalizer) _ _
      ((Conv.refl closed.hasType).weakenClosed Γ).typed.1 rfl).trans t
  obtain ⟨_,cv⟩ := long_apply_renamed ha [] ρ (bindLams q.args u) _ _ closed
    (by intro i a h; cases h) applied
  rw [fixed,List.length_map,List.length_map,Term.peel_bindLams] at cv
  have idvec := BinderMap.bindArgs_full_identity q.args qw.2.1
  have eq : u.renameBound (ρ.bindArgs (is.map ρ)) = u.renameBound ρ := by
    have h : ρ.bindArgs (is.map ρ) = ρ ∘ BinderMap.bindArgs id is :=
      (BinderMap.bindArgs_comp id ρ is).symm
    rw [h]
    exact hu.renameBound_agree _ _ (fun i hi => congrArg ρ (idvec _ hi))
  rw [eq,ty] at cv
  rw [abstractedCall_eq q.args q fr (fun _ m => m),ty,etaExpand,Term.renameBound_apps,
    Term.renameBound,Term.substFree_apps,Term.substFree,e,ha.substFree_fixed]
  exact cv

/-- Change the representative orientation at a concrete leaf. The partial
map on the reference pair is derived from its actual store embedding. -/
theorem back_leaf (b : Batch) (limit : Nat) (st : State) (hw : st.wellFormed)
    (q : AUP) (hq : q ∈ st.store) (base : String) (ty : q.result = .base base)
    (Γ : Context) (ρ : BinderMap) (ht : ρ.typed (binderTypes q.args) Γ)
    (hi : ρ.injOn (binderTypes q.args)) (p : Term)
    (orient : Oriented b limit ((stored q).embed Γ ρ) p) :
    Conv Γ (.base base)
      (((abstractAll q.args q.call).renameBound ρ).substFree (back b limit st).apply) p := by
  have mem : q ∈ st.problems := List.mem_append_right _ hq
  have qw := hw.1 q mem
  have fr : q.generalizer ∉ q.args :=
    fun m => hw.2.2.1 q mem q mem (List.mem_append_left _ (List.mem_append_left _ m))
  have scope : (stored q).scoped := store_support_valid _ hw _ hq
  have sig := embed_signature (stored q) Γ ρ scope ht hi
  obtain ⟨c,r,leader,head,same,sc,ps,rfl,normal⟩ := orient
  have ln := (qw.2.2.1.abstractAll q.args).renameBound Γ ρ ht
  have hty : q.result = .base c.result := Option.some.inj (ln.hasType.symm.trans normal.hasType)
  rw [←sig] at leader same
  have pick : selected b (stored q).signature (lastBase q.result) = some c := by
    rw [selected,leader,hty,lastBase]
    change (do
      let v ← b.holes[c.id]?
      pure (⟨c.id,c.result,specs v v.live⟩ : Template)) = some c
    rw [head]
    simp [← ps]
  have hn : LongNormal (binderTypes q.args) (c.call limit (stored q)) q.result := by
    have m : ∀ i ∈ r.live, i ∈ r.support := fun i => (live_mem r sc i).mp
    have p := call_pattern r (stored q) c.id limit c.result r.live same sc (live_nodup _) m
    rw [← ps] at p
    rw [hty]
    exact p.1
  have typed : (bindLams q.args (c.call limit (stored q))).typeOf [] = some q.generalizer.ty := by
    rw [show q.generalizer.ty = arrowVector q.args q.result from qw.1]
    exact (LongNormal.bindLams _ (by simpa using hn)).hasType
  have img : (back b limit st).apply q.generalizer = bindLams q.args (c.call limit (stored q)) := by
    rw [back_apply _ _ _ hw _ hq, backImage,pick]
    simp only [typed, ↓reduceIte]
  rw [←embed_call c limit _ _ _ r same ps]
  exact embedded_apply q qw base ty fr Γ ρ ht _ hn _ img

end Papers.higher_order_pattern_anti_unification.Compact
