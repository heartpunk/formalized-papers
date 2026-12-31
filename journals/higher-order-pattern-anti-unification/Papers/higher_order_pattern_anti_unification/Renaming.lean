module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 2(a),
stability of Miller patterns under substitution. Foundational binder
renaming lemmas for a constructive restricted normalization.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.Transport

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Map from an original de Bruijn index to a target de Bruijn index. -/
abbrev BinderMap := Nat → Nat

/-- Extend a binder renaming beneath a common fresh binder, fixing index zero. -/
@[expose] def BinderMap.lift (ρ : BinderMap) : BinderMap
  | 0 => 0
  | k+1 => ρ k + 1

/-- Extend a binder map after removing a leading abstraction and supplying its argument index. -/
@[expose] def BinderMap.extend (ρ : BinderMap) (i : Nat) : BinderMap
  | 0 => i
  | k+1 => ρ k

/-- Rename external bound indices, lifting the map through nested abstractions. -/
@[expose] def Term.renameBound (ρ : BinderMap) : Term → Term
  | .bound i => .bound (ρ i)
  | .free v => .free v
  | .const c => .const c
  | .lam a t => .lam a (t.renameBound ρ.lift)
  | .app f x => .app (f.renameBound ρ) (x.renameBound ρ)

theorem BinderMap.lift_comp (ρ τ : BinderMap) :
    BinderMap.lift (τ ∘ ρ) = τ.lift ∘ ρ.lift := by
  funext i
  cases i <;> rfl

theorem Term.renameBound_comp (t : Term) (ρ τ : BinderMap) :
    (t.renameBound ρ).renameBound τ = t.renameBound (τ ∘ ρ) := by
  induction t generalizing ρ τ with
  | bound i | free i | const i => rfl
  | lam a t ih => simp [Term.renameBound,ih,BinderMap.lift_comp]
  | app f x ihf ihx => simp [Term.renameBound,ihf,ihx]

theorem Term.renameBound_id (t : Term) : t.renameBound id = t := by
  induction t with
  | bound i | free i | const i => rfl
  | app f x ihf ihx => simp [Term.renameBound,ihf,ihx]
  | lam a b ih =>
    have e : BinderMap.lift id = id := by
      funext i; cases i <;> rfl
    simp [Term.renameBound,e,ih]

/-- Index map for insertion of a new binder at the specified cutoff. -/
@[expose] def shiftMap (k : Nat) : BinderMap := fun i => if i < k then i else i+1

theorem shiftMap_lift (k : Nat) : (shiftMap k).lift = shiftMap (k+1) := by
  funext i
  cases i with
  | zero => simp [BinderMap.lift,shiftMap]
  | succ i =>
    simp only [BinderMap.lift,shiftMap]
    by_cases h : i < k
    · have e : i+1 < k+1 := by omega
      simp [h,e]
    · have e : ¬ i+1 < k+1 := by omega
      simp [h,e]

theorem Term.shift_as_rename (t : Term) (k : Nat) :
    t.shift k = t.renameBound (shiftMap k) := by
  induction t generalizing k with
  | bound i | free i | const i => rfl
  | lam a b ih => simp [Term.shift,Term.renameBound,shiftMap_lift,ih]
  | app f x ihf ihx => simp [Term.shift,Term.renameBound,ihf,ihx]

theorem Term.renameBound_shift (t : Term) (ρ : BinderMap) :
    (t.shift 0).renameBound ρ.lift = (t.renameBound ρ).shift 0 := by
  rw [Term.shift_as_rename, Term.shift_as_rename, Term.renameBound_comp, Term.renameBound_comp]
  congr 1

/-- A bound-variable renaming respects the types of the bound variables in
the source context. Injectivity is needed only on the valid source indices,
rather than on unused natural numbers. -/
@[expose] def BinderMap.typed (ρ : BinderMap) (Γ Δ : Context) : Prop :=
  ∀ i a, Γ[i]? = some a → Δ[ρ i]? = some a

/-- Injectivity restricted to indices valid in the source context. -/
@[expose] def BinderMap.injOn (ρ : BinderMap) (Γ : Context) : Prop :=
  ∀ i, i < Γ.length → ∀ j, j < Γ.length → ρ i = ρ j → i = j

theorem BinderMap.lift_typed (ρ : BinderMap) (Γ Δ : Context) (a : Ty)
    (h : ρ.typed Γ Δ) : ρ.lift.typed (a :: Γ) (a :: Δ) := by
  intro i b he
  cases i with
  | zero => exact he
  | succ i => exact h i b he

theorem BinderMap.lift_injOn (ρ : BinderMap) (Γ : Context) (a : Ty)
    (h : ρ.injOn Γ) : ρ.lift.injOn (a :: Γ) := by
  intro i hi j hj e
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (Nat.noConfusion e)
  | succ i =>
    cases j with
    | zero => exact False.elim (Nat.noConfusion e)
    | succ j =>
      exact congrArg Nat.succ (h i (Nat.lt_of_succ_lt_succ hi) j
        (Nat.lt_of_succ_lt_succ hj) (Nat.succ.inj e))

theorem Term.renameBound_typeOf (t : Term) (Γ Δ : Context) (ρ : BinderMap)
    (h : ρ.typed Γ Δ) (a : Ty) (ht : t.typeOf Γ = some a) :
    (t.renameBound ρ).typeOf Δ = some a := by
  induction t generalizing Γ Δ ρ a with
  | bound i => exact h i a ht
  | free v | const v => exact ht
  | lam b t ih =>
    obtain ⟨c,hc,rfl⟩ := (Term.typeOf_lam_iff Γ b a t).mp ht
    exact (Term.typeOf_lam_iff Δ b _ _).mpr
      ⟨c,ih (b :: Γ) (b :: Δ) ρ.lift (ρ.lift_typed Γ Δ b h) c hc,rfl⟩
  | app f x ihf ihx =>
    obtain ⟨b,hf,hx⟩ := (Term.typeOf_app_iff Γ f x a).mp ht
    exact (Term.typeOf_app_iff Δ _ _ a).mpr
      ⟨b,ihf Γ Δ ρ h (.arr b a) hf,ihx Γ Δ ρ h b hx⟩

theorem LongNormal.renameBound {Γ : Context} {t : Term} {a : Ty} (h : LongNormal Γ t a) :
    ∀ (Δ : Context) (ρ : BinderMap), ρ.typed Γ Δ → LongNormal Δ (t.renameBound ρ) a :=
  LongNormal.rec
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

theorem EtaExpand.renameBound {a : Ty} {t u : Term} (h : EtaExpand a t u) :
    ∀ ρ : BinderMap, EtaExpand a (t.renameBound ρ) (u.renameBound ρ) := by
  induction h with
  | base b t => intro ρ; exact .base b (t.renameBound ρ)
  | arr ha hb iha ihb =>
    intro ρ
    have h₁ := iha ρ.lift
    have h₂ := ihb ρ.lift
    simp only [Term.renameBound, BinderMap.lift, Term.renameBound_shift] at h₁ h₂
    exact .arr h₁ h₂

theorem BoundArguments.renameBound {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) (Δ : Context) (ρ : BinderMap) (hr : ρ.typed Γ Δ) :
    BoundArguments Δ (is.map ρ) (args.map (Term.renameBound ρ)) := by
  induction h with
  | nil => exact .nil
  | cons hty heta _ ih =>
    exact .cons (hr _ _ hty) (heta.renameBound ρ) ih

theorem BoundArguments.scoped {Γ : Context} {is : List Nat} {args : List Term}
    (h : BoundArguments Γ is args) : ∀ i ∈ is, i < Γ.length := by
  induction h with
  | nil => simp
  | cons ht he h ih =>
    intro i' hi
    rcases List.mem_cons.mp hi with e | e
    · subst i'
      exact ((List.getElem?_eq_some_iff.mp ht).1)
    · exact ih i' e

private theorem nodup_map_on {xs : List Nat} (ρ : BinderMap) (h : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, ρ x = ρ y → x = y) :
    (xs.map ρ).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn' (fun a ha b hb e => inj a (List.mem_cons_of_mem _ ha)
      b (List.mem_cons_of_mem _ hb) e)⟩
    intro hm
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
    exact hn ((inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e) ▸ hy)

theorem Rigid.renameBound {t : Term} (h : Rigid t) (ρ : BinderMap) :
    Rigid (t.renameBound ρ) := by
  induction h with
  | const v => exact .const v
  | bound i => exact .bound (ρ i)
  | app _ ih => exact .app ih

theorem Term.renameBound_apps (t : Term) (xs : List Term) (ρ : BinderMap) :
    (t.apps xs).renameBound ρ = (t.renameBound ρ).apps (xs.map (Term.renameBound ρ)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change ((Term.app t x).apps xs).renameBound ρ =
      (Term.app (t.renameBound ρ) (x.renameBound ρ)).apps (xs.map (Term.renameBound ρ))
    exact ih _

theorem PatternShape.renameBound {Γ : Context} {t : Term} (h : PatternShape Γ t) :
    ∀ (Δ : Context) (ρ : BinderMap), ρ.typed Γ Δ → ρ.injOn Γ →
      PatternShape Δ (t.renameBound ρ) := by
  induction h with
  | lam h ih =>
    intro Δ ρ ht hi
    exact .lam (ih (_ :: Δ) ρ.lift (ρ.lift_typed _ Δ _ ht) (ρ.lift_injOn _ _ hi))
  | bound Γ i => intro Δ ρ _ _; exact .bound Δ (ρ i)
  | const Γ v => intro Δ ρ _ _; exact .const Δ v
  | app r h₁ h₂ ih₁ ih₂ =>
    intro Δ ρ ht hi
    exact .app (r.renameBound ρ) (ih₁ Δ ρ ht hi) (ih₂ Δ ρ ht hi)
  | free nd h =>
    intro Δ ρ ht hi
    rw [Term.renameBound_apps]
    exact .free (nodup_map_on ρ nd (fun x hx y hy e => hi x (h.scoped x hx) y (h.scoped y hy) e))
      (h.renameBound Δ ρ ht)

theorem Pattern.renameBound {Γ : Context} {t : Term} {a : Ty} (h : Pattern Γ t a)
    (Δ : Context) (ρ : BinderMap) (ht : ρ.typed Γ Δ) (hi : ρ.injOn Γ) :
    Pattern Δ (t.renameBound ρ) a :=
  ⟨h.1.renameBound Δ ρ ht,h.2.renameBound Δ ρ ht hi⟩

end Papers.higher_order_pattern_anti_unification
