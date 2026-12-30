module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3,
consistent repeated free-head instances under argument correspondence.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.InstanceInversion

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Renaming a typed term depends only on the valid indices of its
enclosing context; unused natural-number indices are irrelevant. -/
theorem Typed.renameBound_agree {Γ : Context} {t : Term} {a : Ty} (d : Typed Γ t a)
    (ρ τ : BinderMap) (h : ∀ i, i < Γ.length → ρ i = τ i) :
    t.renameBound ρ = t.renameBound τ := by
  induction d generalizing ρ τ with
  | bound ht =>
    exact congrArg Term.bound (h _ (List.getElem?_eq_some_iff.mp ht).1)
  | free _ _ | const _ _ => rfl
  | lam body ih =>
    simp only [Term.renameBound]
    congr 1
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      change ρ i + 1 = τ i + 1
      exact congrArg (·+1) (h i (Nat.lt_of_succ_lt_succ hi))
  | app f x ihf ihx =>
    simp only [Term.renameBound,ihf ρ τ h,ihx ρ τ h]

theorem LongNormal.renameBound_agree {Γ : Context} {t : Term} {a : Ty}
    (h : LongNormal Γ t a) (ρ τ : BinderMap)
    (he : ∀ i, i < Γ.length → ρ i = τ i) :
    t.renameBound ρ = t.renameBound τ :=
  (Typed.ofType Γ t a h.hasType).renameBound_agree ρ τ he

theorem BinderMap.extend_comp (ρ τ : BinderMap) (i : Nat) :
    τ ∘ ρ.extend i = BinderMap.extend (τ ∘ ρ) (τ i) := by
  funext k
  cases k <;> rfl

/-- Postcomposing a binder renaming with an argument embedding is the
same as postcomposing its original map and every selected argument. -/
theorem BinderMap.bindArgs_comp (ρ τ : BinderMap) (is : List Nat) :
    τ ∘ ρ.bindArgs is = BinderMap.bindArgs (τ ∘ ρ) (is.map τ) := by
  induction is generalizing ρ with
  | nil => rfl
  | cons i is ih =>
    change τ ∘ (ρ.extend i).bindArgs is =
      BinderMap.bindArgs (BinderMap.extend (τ ∘ ρ) (τ i)) (is.map τ)
    rw [ih,BinderMap.extend_comp]

theorem BinderMap.bindArgs_agree (ρ τ : BinderMap) (is : List Nat) (n : Nat)
    (h : ∀ i, i < n → ρ i = τ i) :
    ∀ i, i < is.length+n → ρ.bindArgs is i = τ.bindArgs is i := by
  induction is generalizing ρ τ n with
  | nil => simpa [BinderMap.bindArgs] using h
  | cons i is ih =>
    intro k hk
    have hk' : k < is.length+(n+1) := by simp at hk; omega
    apply ih (ρ.extend i) (τ.extend i) (n+1) ?_ k hk'
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)

/-- The typed context of the peeled body contains precisely the original
context plus one new binder per application argument. -/
theorem long_apply_peeled_context {Δ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Δ is args) (Γ : Context) (ρ : BinderMap) (p : Term) (a b : Ty)
    (hp : LongNormal Γ p a) (hρ : ρ.typed Γ Δ)
    (ht : ((p.renameBound ρ).apps args).typeOf Δ = some b) :
    ∃ Γ', Γ'.length = Γ.length + is.length ∧ LongNormal Γ' (p.peelLams is.length) b := by
  induction ha generalizing Γ ρ p a with
  | nil =>
    have hn := hp.renameBound Δ ρ hρ
    have e : a = b := Option.some.inj (hn.hasType.symm.trans ht)
    subst a
    exact ⟨Γ,by simp,hp⟩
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
    obtain ⟨Γ',len,hn⟩ := ih (d :: Γ) (ρ.extend i) body c hbody
      (ρ.extend_typed Γ Δ d i hρ hlookup) cv.typed.2
    refine ⟨Γ',?_,hn⟩
    simp at len ⊢
    omega

/-- Repeated occurrences of one free pattern head, instantiated by the
same closed substitution image, have identical normal instances up to
any binder correspondence that carries one argument vector to the other.

No claim is made about matching unrelated free-variable heads. -/
theorem repeated_free_head_instance {Γ Δ : Context}
    {is js : List Nat} {args args' : List Term}
    (ha : BoundArguments Γ is args) (ha' : BoundArguments Δ js args')
    (v : Symbol) (σ : Substitution) (p u w : Term) (b : Ty)
    (hp : LongNormal [] p v.ty) (cv : Conv [] v.ty (σ v) p)
    (hu : LongNormal Γ u b) (hw : LongNormal Δ w b)
    (h : Conv Γ b (((Term.free v).apps args).substFree σ) u)
    (h' : Conv Δ b (((Term.free v).apps args').substFree σ) w)
    (ρ : BinderMap) (corr : is.map ρ = js) :
    u.renameBound ρ = w := by
  have eu := normal_free_head_inversion ha v σ p u b hp cv hu h
  have ew := normal_free_head_inversion ha' v σ p w b hp cv hw h'
  have ht : (p.apps args).typeOf Γ = some b := by
    have harg := h
    rw [Term.substFree_apps,Term.substFree,ha.substFree_fixed σ] at harg
    exact ((cv.weakenClosed Γ).apps_fixed args b harg.typed.1).typed.2
  obtain ⟨Ξ,len,hn⟩ := long_apply_peeled_context ha [] id p v.ty b hp
    (by intro i b ht; simp at ht) (by simpa [Term.renameBound_id] using ht)
  have hlen := congrArg List.length corr
  simp only [List.length_map] at hlen
  rw [eu,ew,Term.renameBound_comp,← corr,BinderMap.bindArgs_comp]
  simp only [List.length_map]
  apply hn.renameBound_agree
  intro i hi
  exact BinderMap.bindArgs_agree _ _ _ 0 (by simp) i (by simpa [len] using hi)


/-- The repeated-occurrence theorem requires only a well-typed
substitution image; existence of its normal form is derived. -/
theorem repeated_free_head_match {Γ Δ : Context}
    {is js : List Nat} {args args' : List Term}
    (ha : BoundArguments Γ is args) (ha' : BoundArguments Δ js args')
    (v : Symbol) (σ : Substitution) (hσ : (σ v).typeOf [] = some v.ty)
    (u w : Term) (b : Ty) (hu : LongNormal Γ u b) (hw : LongNormal Δ w b)
    (h : Conv Γ b (((Term.free v).apps args).substFree σ) u)
    (h' : Conv Δ b (((Term.free v).apps args').substFree σ) w)
    (ρ : BinderMap) (corr : is.map ρ = js) :
    u.renameBound ρ = w := by
  obtain ⟨p,hp,cv,_⟩ := longNormal_exists_unique [] (σ v) v.ty hσ
  exact repeated_free_head_instance ha ha' v σ p u w b hp cv hu hw h h' ρ corr

/-- A free pattern head cannot introduce dependence on any binder outside
its argument vector: changing binder indices while fixing that vector does
not change the normal instance. -/
theorem free_head_depends_only_on_args {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (v : Symbol) (σ : Substitution)
    (hσ : (σ v).typeOf [] = some v.ty) (u : Term) (b : Ty)
    (hu : LongNormal Γ u b) (h : Conv Γ b (((Term.free v).apps args).substFree σ) u)
    (ρ : BinderMap) (corr : is.map ρ = is) : u.renameBound ρ = u :=
  repeated_free_head_match ha ha v σ hσ u u b hu hu h h ρ corr

/-- Repeated free-head occurrences agree under the SAME argument
correspondence on both instance sides, even though the two substitutions
are arbitrary and unrelated. This is the simultaneous-pair property
required for the paper's Mer argument. -/
theorem repeated_free_head_pair_match {Γ Δ : Context}
    {is js : List Nat} {args args' : List Term}
    (ha : BoundArguments Γ is args) (ha' : BoundArguments Δ js args')
    (v : Symbol) (σ τ : Substitution) (hσ : (σ v).typeOf [] = some v.ty)
    (hτ : (τ v).typeOf [] = some v.ty) (l r l' r' : Term) (b : Ty)
    (hl : LongNormal Γ l b) (hr : LongNormal Γ r b)
    (hl' : LongNormal Δ l' b) (hr' : LongNormal Δ r' b)
    (cl : Conv Γ b (((Term.free v).apps args).substFree σ) l)
    (cr : Conv Γ b (((Term.free v).apps args).substFree τ) r)
    (cl' : Conv Δ b (((Term.free v).apps args').substFree σ) l')
    (cr' : Conv Δ b (((Term.free v).apps args').substFree τ) r')
    (ρ : BinderMap) (corr : is.map ρ = js) :
    l.renameBound ρ = l' ∧ r.renameBound ρ = r' :=
  ⟨repeated_free_head_match ha ha' v σ hσ l l' b hl hl' cl cl' ρ corr,
   repeated_free_head_match ha ha' v τ hτ r r' b hr hr' cr cr' ρ corr⟩

end Papers.higher_order_pattern_anti_unification
