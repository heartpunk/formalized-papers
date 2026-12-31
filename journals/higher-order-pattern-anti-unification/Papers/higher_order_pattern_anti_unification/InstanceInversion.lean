module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3,
normal instance inversion at free pattern heads.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.NormalizationSound

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Peel a specified number of leading abstractions. In the application
lemma below well-typedness guarantees that these abstractions exist. -/
@[expose] def Term.peelLams : Nat → Term → Term
  | 0, t => t
  | n+1, .lam _ t => t.peelLams n
  | _+1, t => t

/-- Extend a binder map by the arguments in application order. The last
argument therefore occupies index zero in the peeled body. -/
@[expose] def BinderMap.bindArgs (ρ : BinderMap) (is : List Nat) : BinderMap :=
  is.foldl BinderMap.extend ρ

/-- Applying an arbitrary η-long term to η-expanded bound arguments does
not require a general normalization search. Its normal result is exactly
its peeled body with the argument indices substituted by a binder map.

Unlike the pattern-preservation theorem, the head image may be any
η-long term, and injectivity is not needed for this normality statement. -/
theorem long_apply_renamed {Δ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Δ is args) (Γ : Context) (ρ : BinderMap) (p : Term) (a b : Ty)
    (hp : LongNormal Γ p a) (hρ : ρ.typed Γ Δ)
    (ht : ((p.renameBound ρ).apps args).typeOf Δ = some b) :
    LongNormal Δ ((p.peelLams is.length).renameBound (ρ.bindArgs is)) b ∧
      Conv Δ b ((p.renameBound ρ).apps args)
        ((p.peelLams is.length).renameBound (ρ.bindArgs is)) := by
  induction ha generalizing Γ ρ p a with
  | nil =>
    have hn := hp.renameBound Δ ρ hρ
    have e : a = b := Option.some.inj (hn.hasType.symm.trans ht)
    subst a
    exact ⟨hn,.refl hn.hasType⟩
  | @cons i d arg is args hlookup heta hargs ih =>
    obtain ⟨c,hc⟩ := Term.apps_head_exists Δ (.app (p.renameBound ρ) arg) args b ht
    obtain ⟨e,hf,harg⟩ := (Term.typeOf_app_iff Δ (p.renameBound ρ) arg c).mp hc
    have hArgConv := heta.conv (show (Term.bound i).typeOf Δ = some d from hlookup)
    have ed : e = d := Option.some.inj (harg.symm.trans hArgConv.typed.1)
    subst e
    have et : a = .arr d c := Option.some.inj ((hp.renameBound Δ ρ hρ).hasType.symm.trans hf)
    subst a
    obtain ⟨body,rfl,hbody⟩ := hp.arr_inv
    have ht1 : Conv Δ c (.app ((Term.lam d body).renameBound ρ) arg)
      (.app ((Term.lam d body).renameBound ρ) (.bound i)) := Conv.appRight hf hArgConv
    have hβ : BetaEtaStep (.app ((Term.lam d body).renameBound ρ) (.bound i))
        (body.renameBound (ρ.extend i)) := by
      rw [← beta_rename_index body ρ i]
      exact .beta d (body.renameBound ρ.lift) (.bound i)
    have cv := (ht1.trans (.ofStep hβ ht1.typed.2)).apps_fixed args b ht
    have hρ' := ρ.extend_typed Γ Δ d i hρ hlookup
    obtain ⟨hn,hconv⟩ := ih (d :: Γ) (ρ.extend i) body c hbody hρ' cv.typed.2
    exact ⟨hn,cv.trans hconv⟩

/-- For a closed normalized substitution image, an instance at a bound
argument vector is completely determined by that same peeled body and the
argument vector. Typed βη equality of an observed normal result then
identifies it literally with the renamed body. -/
theorem long_apply_closed_inversion {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (p u : Term) (a b : Ty)
    (hp : LongNormal [] p a) (hu : LongNormal Γ u b)
    (hc : Conv Γ b (p.apps args) u) :
    u = (p.peelLams is.length).renameBound (BinderMap.bindArgs id is) := by
  have h := long_apply_renamed ha [] id p a b hp
    (by intro i a ht; simp at ht) (by simpa [Term.renameBound_id] using hc.typed.1)
  obtain ⟨hn,cv⟩ := h
  rw [Term.renameBound_id] at cv
  exact hu.unique_of_conv hn (hc.symm.trans cv)


/-- A normalized image for a free head completely determines its normal
instance at any η-expanded bound argument vector.  The input substitution
itself need not already be normalized. -/
theorem normal_free_head_inversion {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (v : Symbol) (σ : Substitution) (p u : Term) (b : Ty)
    (hp : LongNormal [] p v.ty) (hc : Conv [] v.ty (σ v) p)
    (hu : LongNormal Γ u b)
    (h : Conv Γ b (((Term.free v).apps args).substFree σ) u) :
    u = (p.peelLams is.length).renameBound (BinderMap.bindArgs id is) := by
  rw [Term.substFree_apps,Term.substFree,ha.substFree_fixed σ] at h
  have cp := (hc.weakenClosed Γ).apps_fixed args b h.typed.1
  exact long_apply_closed_inversion ha p u _ b hp hu (cp.symm.trans h)

/-- Inverting a normal instance of a source abstraction preserves that
abstraction and gives a converted instance of its body, with no choice of
a fresh binder name necessary in the de Bruijn representation. -/
theorem normal_lam_instance {Γ : Context} {a b : Ty} {body u : Term}
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (hb : LongNormal (a :: Γ) body b) (hu : LongNormal Γ u (.arr a b))
    (cv : Conv Γ (.arr a b) ((Term.lam a body).substFree σ) u) :
    ∃ p, u = .lam a p ∧ LongNormal (a :: Γ) p b ∧
      Conv (a :: Γ) b (body.substFree σ) p := by
  have typed : ∀ v, (σ v).typeOf (a :: Γ) = some v.ty :=
    fun v => ((Conv.refl (hσ v)).weakenClosed (a :: Γ)).typed.1
  have ht := (body.typeOf_substFree (a :: Γ) σ typed).trans hb.hasType
  obtain ⟨p,hn,hc,_⟩ := longNormal_exists_unique (a :: Γ) (body.substFree σ) b ht
  have he : Conv Γ (.arr a b) ((Term.lam a body).substFree σ) (.lam a p) := by
    rw [Term.substFree,Substitution.lift_closed σ hσ]
    exact hc.lam
  exact ⟨p,hu.unique_of_conv (.lam hn) (cv.symm.trans he),hn,hc⟩


/-- A vector of typed normal argument instances under one common free
substitution, retaining the correspondence with source argument types. -/
inductive NormalInstances (Γ : Context) (σ : Substitution) :
    List (Term × Ty) → List Term → Prop where
  | nil : NormalInstances Γ σ [] []
  | cons {p u : Term} {a : Ty} {ps : List (Term × Ty)} {us : List Term} :
      LongNormal Γ u a → Conv Γ a (p.substFree σ) u →
      NormalInstances Γ σ ps us → NormalInstances Γ σ ((p,a) :: ps) (u :: us)

theorem normalInstances_exists (Γ : Context) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (ps : List (Term × Ty))
    (hp : ∀ p ∈ ps, LongNormal Γ p.1 p.2) :
    ∃ us, NormalInstances Γ σ ps us := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    have ht := ((p.1.typeOf_substFree Γ σ (fun v =>
      ((Conv.refl (hσ v)).weakenClosed Γ).typed.1)).trans (hp p (by simp)).hasType)
    obtain ⟨u,hn,hc,_⟩ := longNormal_exists_unique Γ (p.1.substFree σ) p.2 ht
    obtain ⟨us,hus⟩ := ih (fun p hm => hp p (by simp [hm]))
    exact ⟨u :: us,.cons hn hc hus⟩

/-- A rigid application spine of normal instances preserves its head and
the individual argument correspondence. -/
theorem NormalInstances.applySpine {Γ : Context} {σ : Substitution}
    {ps : List (Term × Ty)} {us : List Term} (h : NormalInstances Γ σ ps us)
    (f g : Term) (b : Ty)
    (hn : Neutral Γ g ((ps.map Prod.snd).foldr Ty.arr b))
    (hc : Conv Γ ((ps.map Prod.snd).foldr Ty.arr b) f g) :
    Neutral Γ (g.apps us) b ∧
      Conv Γ b (f.apps (ps.map fun p => p.1.substFree σ)) (g.apps us) := by
  induction h generalizing f g with
  | nil => exact ⟨hn,hc⟩
  | cons hu hcu hs ih =>
    exact ih _ _ (.app hn hu)
      ((hc.appLeft hcu.typed.1).trans (hcu.appRight hc.typed.2))

theorem Rigid.subst_atom {Γ : Context} {t : Term} {a : Ty}
    (h : HeadAtom Γ t a) (hr : Rigid t) (σ : Substitution) :
    t.substFree σ = t := by
  cases h with
  | const v => rfl
  | bound i a e => rfl
  | free v => cases hr

theorem HeadAtom.neutral {Γ : Context} {t : Term} {a : Ty} (h : HeadAtom Γ t a) :
    Neutral Γ t a := by
  cases h with
  | bound i ty he => exact .bound he
  | const v => exact .const _ _
  | free v => exact .free _ _

/-- Inverting a normal instance of a base-type neutral with rigid atom
recovers the same atom and one normal instance per source argument. The
instance cannot acquire a different head by βη conversion. -/
theorem normal_rigid_spine_instance {Γ : Context} {h : Term} {ps : List (Term × Ty)}
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (b : String) (ha : HeadAtom Γ h ((ps.map Prod.snd).foldr Ty.arr (.base b)))
    (hr : Rigid h) (hp : ∀ p ∈ ps, LongNormal Γ p.1 p.2)
    (u : Term) (hu : LongNormal Γ u (.base b))
    (hc : Conv Γ (.base b) ((h.apps (ps.map Prod.fst)).substFree σ) u) :
    ∃ us, u = h.apps us ∧ NormalInstances Γ σ ps us := by
  obtain ⟨us,hargs⟩ := normalInstances_exists Γ σ hσ ps hp
  have hn := ha.neutral
  obtain ⟨hspine,cv⟩ := hargs.applySpine h h (.base b) hn (.refl ha.typeOf)
  rw [Term.substFree_apps,Rigid.subst_atom ha hr σ,List.map_map] at hc
  exact ⟨us,hu.unique_of_conv (.base hspine) (hc.symm.trans cv),hargs⟩

end Papers.higher_order_pattern_anti_unification
