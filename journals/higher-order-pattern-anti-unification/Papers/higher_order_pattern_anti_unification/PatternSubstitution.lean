module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 2(a),
closure of higher-order patterns under substitution and normalization.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.PatternApplication

public section

namespace Papers.higher_order_pattern_anti_unification

theorem BoundArguments.noFree {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) : ∀ t ∈ args, t.freeOccurrences = [] := by
  induction h with
  | nil => simp
  | cons ht heta ha ih =>
    intro t ht
    rcases List.mem_cons.mp ht with e | e
    · subst t
      rw [heta.functional,etaExpand_freeOccurrences]
      rfl
    · exact ih t e

theorem Term.substFree_noFree (t : Term) (σ : Substitution) (h : t.freeOccurrences = []) :
    t.substFree σ = t := by
  calc
    _ = t.substFree Term.free := by
      apply Term.substFree_agrees
      simp [h]
    _ = _ := t.substFree_id

theorem BoundArguments.substFree_fixed {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) (σ : Substitution) :
    args.map (Term.substFree σ) = args := by
  calc
    _ = args.map id := by
      apply List.map_congr_left
      intro t ht
      exact t.substFree_noFree σ (h.noFree t ht)
    _ = _ := List.map_id _

theorem Rigid.no_free_head {t : Term} (h : Rigid t) (v : Symbol) :
    t.head ≠ .free v := by
  induction h with
  | const c => simp [Term.head]
  | bound i => simp [Term.head]
  | app _ ih => exact ih

private theorem free_apps_not_rigid (v : Symbol) (args : List Term) :
    ¬ Rigid ((Term.free v).apps args) := by
  intro h
  exact h.no_free_head v (by rw [Term.head_apps]; rfl)

/-- The restricted normalization witnesses for both the normal-form
judgment and a rigid neutral spine. The latter is needed because an
intermediate function of arrow type inside a rigid application is not
itself an η-long term. -/
private def Normalizes (Γ : Context) (t : Term) (a : Ty) : Prop :=
  ∃ p, Pattern Γ p a ∧ Conv Γ a t p

private def NormalizesRigid (Γ : Context) (t : Term) (a : Ty) : Prop :=
  ∃ p, Neutral Γ p a ∧ PatternShape Γ p ∧ Rigid p ∧ Conv Γ a t p

/-- Applying a simultaneous substitution whose closed images are Miller
patterns to a Miller pattern has a βη-convertible long-normal pattern
representative. The proof of the free-head case uses the restricted
constructive binder-renaming normalization, not a general normalization
assumption. -/
private theorem pattern_substitution_aux (σ : Substitution)
    (hσ : ∀ v, Pattern [] (σ v) v.ty) {Γ : Context} {t : Term}
    (h : PatternShape Γ t) :
    (∀ a, LongNormal Γ t a → Normalizes Γ (t.substFree σ) a) ∧
    (∀ a, Neutral Γ t a → Rigid t → NormalizesRigid Γ (t.substFree σ) a) := by
  have typed : ∀ v, (σ v).typeOf [] = some v.ty := fun v => (hσ v).1.hasType
  induction h with
  | lam ha ih =>
    constructor
    · intro a hn
      cases hn with
      | base hn => cases hn
      | lam hn =>
        obtain ⟨p,hp,cv⟩ := ih.1 _ hn
        refine ⟨.lam _ p, ⟨.lam hp.1,.lam hp.2⟩,?_⟩
        rw [Term.substFree,Substitution.lift_closed σ typed]
        exact cv.lam
    · intro a hn
      cases hn
  | bound Γ i =>
    constructor
    · intro a hn
      exact ⟨_,⟨hn,.bound Γ i⟩,.refl hn.hasType⟩
    · intro a hn hr
      cases hn with
      | bound ht => exact ⟨_,.bound ht,.bound Γ i,hr,.refl ht⟩
  | const Γ v =>
    constructor
    · intro a hn
      exact ⟨_,⟨hn,.const Γ v⟩,.refl hn.hasType⟩
    · intro a hn hr
      cases hn; exact ⟨_,.const Γ v,.const Γ v,hr,.refl rfl⟩
  | @app Γ f x rigid hf hx ihf ihx =>
    have aux : ∀ a, Neutral Γ (Term.app f x) a →
        NormalizesRigid Γ ((Term.app f x).substFree σ) a := by
      intro a hn
      cases hn with
      | app nf nx =>
        obtain ⟨f',nf',pf',rf',cf⟩ := ihf.2 _ nf rigid
        obtain ⟨x',px',cx⟩ := ihx.1 _ nx
        exact ⟨.app f' x',.app nf' px'.1,.app rf' pf' px'.2,.app rf',
          (cf.appLeft cx.typed.1).trans (Conv.appRight cf.typed.2 cx)⟩
    constructor
    · intro a hn
      cases hn with
      | base nf =>
        obtain ⟨p,np,hp,_,cv⟩ := aux _ nf
        exact ⟨p,⟨.base np,hp⟩,cv⟩
    · intro a hn _
      exact aux a hn
  | @free Γ v is args nd hargs =>
    constructor
    · intro a hn
      have hty := hn.hasType
      have typedΓ : ∀ w, (σ w).typeOf Γ = some w.ty := by
        intro w
        have hren : BinderMap.typed id [] Γ := by intro i a h; simp at h
        have h' := (σ w).renameBound_typeOf [] Γ id hren w.ty (hσ w).1.hasType
        simpa [Term.renameBound_id] using h'
      have hs : (((Term.free v).apps args).substFree σ).typeOf Γ = some a :=
        (((Term.free v).apps args).typeOf_substFree Γ σ typedΓ).trans hty
      rw [Term.substFree_apps, hargs.substFree_fixed σ] at hs ⊢
      exact pattern_apply_closed hargs nd (σ v) v.ty a (hσ v) hs
    · intro a hn hr
      exact False.elim (free_apps_not_rigid v args hr)

theorem pattern_substitution (σ : Substitution)
    (hσ : ∀ v, Pattern [] (σ v) v.ty) {Γ : Context} {t : Term} {a : Ty}
    (h : Pattern Γ t a) :
    ∃ u, Pattern Γ u a ∧ Conv Γ a (t.substFree σ) u :=
  (pattern_substitution_aux σ hσ h.2).1 a h.1


theorem Neutral.renameBound {Γ : Context} {t : Term} {a : Ty} (h : Neutral Γ t a) :
    ∀ (Δ : Context) (ρ : BinderMap), ρ.typed Γ Δ → Neutral Δ (t.renameBound ρ) a :=
  Neutral.rec
    (motive_1 := fun Γ t a _ => ∀ (Δ : Context) (ρ : BinderMap),
      ρ.typed Γ Δ → LongNormal Δ (t.renameBound ρ) a)
    (motive_2 := fun Γ t a _ => ∀ (Δ : Context) (ρ : BinderMap),
      ρ.typed Γ Δ → Neutral Δ (t.renameBound ρ) a)
    (fun _ ih Δ ρ h => .base (ih Δ ρ h))
    (fun _ ih Δ ρ h => .lam (ih (_ :: Δ) ρ.lift (ρ.lift_typed _ Δ _ h)))
    (fun he _Δ _ρ h => .bound (h _ _ he))
    (fun _ v Δ _ _ => .free Δ v)
    (fun _ v Δ _ _ => .const Δ v)
    (fun _ _ ihf ihx Δ ρ h => .app (ihf Δ ρ h) (ihx Δ ρ h))
    h

theorem shiftMap_zero_typed (Γ : Context) (a : Ty) :
    (shiftMap 0).typed Γ (a :: Γ) := by
  intro i b h
  simpa [shiftMap] using h

theorem shiftMap_zero_injOn (Γ : Context) : (shiftMap 0).injOn Γ := by
  intro i hi j hj e
  simpa [shiftMap] using e

theorem BoundArguments.append {Γ : Context} {is js : List Nat} {xs ys : List Term}
    (h : BoundArguments Γ is xs) (g : BoundArguments Γ js ys) :
    BoundArguments Γ (is ++ js) (xs ++ ys) := by
  induction h with
  | nil => exact g
  | cons ht he h ih => exact .cons ht he ih

theorem Term.apps_append (t : Term) (xs ys : List Term) :
    t.apps (xs ++ ys) = (t.apps xs).apps ys := by simp [Term.apps,List.foldl_append]

private theorem nodup_shift_zero (is : List Nat) (nd : is.Nodup) :
    (is.map (shiftMap 0)).Nodup := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hnd,hnd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hnd'⟩
    intro hm
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
    exact hnd ((by simpa [shiftMap] using e : j = i) ▸ hj)

/-- Extend a shifted neutral pattern by the newly bound argument. Its
new index zero is distinct from all shifted pre-existing arguments. -/
theorem PatternShape.add_fresh_argument {Γ : Context} {t : Term} {a b : Ty}
    (h : PatternShape Γ t) (hn : Neutral Γ t (.arr a b))
    (harg : PatternShape (a :: Γ) (etaExpand a (.bound 0))) :
    PatternShape (a :: Γ) (.app (t.shift 0) (etaExpand a (.bound 0))) := by
  have shifted : PatternShape (a :: Γ) (t.shift 0) := by
    rw [Term.shift_as_rename]
    exact h.renameBound _ _ (shiftMap_zero_typed Γ a) (shiftMap_zero_injOn Γ)
  cases h with
  | lam h => cases hn
  | bound Γ i => exact .app (.bound _) shifted harg
  | const Γ c => exact .app (.const c) shifted harg
  | app r _ _ =>
    apply PatternShape.app _ shifted harg
    rw [Term.shift_as_rename]
    exact (Rigid.app r).renameBound _
  | @free Γ v is args nd ha =>
    have hshift := ha.renameBound (a :: Γ) (shiftMap 0) (shiftMap_zero_typed Γ a)
    have hz : BoundArguments (a :: Γ) [0] [etaExpand a (.bound 0)] :=
      .cons rfl (etaExpand_correct a _) .nil
    have hab := hshift.append hz
    have hn' : (is.map (shiftMap 0) ++ [0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_,by simp,?_⟩
      · exact nodup_shift_zero is nd
      · intro i hi j hj e
        have hj' := List.mem_singleton.mp hj
        obtain ⟨k,hk,he⟩ := List.mem_map.mp hi
        have eq : shiftMap 0 k = 0 := he.trans (e.trans hj')
        simp [shiftMap] at eq
    rw [Term.shift_as_rename,Term.renameBound_apps]
    change PatternShape (a :: Γ)
      (((Term.free v).apps (args.map (Term.renameBound
        (shiftMap 0)))).apps [etaExpand a (.bound 0)])
    rw [← Term.apps_append]
    exact .free hn' hab

/-- η expansion of a neutral pattern (including an η-expanded variable)
is still an η-long Miller pattern. -/
theorem etaExpand_neutral_pattern (Γ : Context) (a : Ty) (t : Term)
    (hn : Neutral Γ t a) (hp : PatternShape Γ t) : Pattern Γ (etaExpand a t) a := by
  induction a generalizing Γ t with
  | base b => exact ⟨.base hn,hp⟩
  | arr a b iha ihb =>
    have harg := iha (a :: Γ) (.bound 0) (.bound rfl) (.bound _ _)
    have hs : Neutral (a :: Γ) (t.shift 0) (.arr a b) := by
      rw [Term.shift_as_rename]
      exact hn.renameBound _ _ (shiftMap_zero_typed Γ a)
    have hbody := ihb (a :: Γ) (.app (t.shift 0) (etaExpand a (.bound 0)))
      (.app hs harg.1) (hp.add_fresh_argument hn harg.2)
    exact ⟨.lam hbody.1,.lam hbody.2⟩

theorem etaExpand_free_pattern (v : Symbol) :
    Pattern [] (etaExpand v.ty (.free v)) v.ty :=
  etaExpand_neutral_pattern [] v.ty (.free v) (.free [] v)
    (.free (is := []) (args := []) (by simp) .nil)

end Papers.higher_order_pattern_anti_unification
