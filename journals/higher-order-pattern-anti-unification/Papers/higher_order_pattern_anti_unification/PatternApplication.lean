module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 2(a).
Constructive normalization of a pattern applied to distinct bound variables.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.Renaming

public section

namespace Papers.higher_order_pattern_anti_unification

theorem BinderMap.extend_typed (ρ : BinderMap) (Γ Δ : Context) (a : Ty) (i : Nat)
    (h : ρ.typed Γ Δ) (hi : Δ[i]? = some a) :
    (ρ.extend i).typed (a :: Γ) Δ := by
  intro k b e
  cases k with
  | zero =>
    have he : a = b := Option.some.inj e
    exact he ▸ hi
  | succ k => exact h k b e

theorem BinderMap.extend_injOn (ρ : BinderMap) (Γ : Context) (a : Ty) (i : Nat)
    (h : ρ.injOn Γ) (fresh : ∀ k, k < Γ.length → ρ k ≠ i) :
    (ρ.extend i).injOn (a :: Γ) := by
  intro k hk l hl e
  cases k with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      have e' : i = ρ l := e
      exact False.elim (fresh l (by simp at hl; omega) e'.symm)
  | succ k =>
    cases l with
    | zero => exact False.elim (fresh k (by simp at hk; omega) e)
    | succ l =>
      congr 1
      exact h k (by simp at hk; omega) l (by simp at hl; omega) e

/-- Binder map for replacing the index at a cutoff with a selected
index and lowering subsequent indices. -/
@[expose] def substituteIndex (k i : Nat) : BinderMap :=
  fun j => if j < k then j else if j = k then i else j - 1

theorem substituteIndex_lift (k i : Nat) :
    (substituteIndex k i).lift = substituteIndex (k+1) (i+1) := by
  funext j
  cases j with
  | zero => simp [substituteIndex,BinderMap.lift]
  | succ j =>
    simp only [substituteIndex,BinderMap.lift]
    by_cases h : j < k
    · have e : j+1 < k+1 := by omega
      simp [h,e]
    · have e : ¬j+1 < k+1 := by omega
      by_cases he : j = k
      · simp [he]
      · simp [h,e,he]
        omega

theorem Term.substBound_index (t : Term) (k i : Nat) :
    t.substBound k (.bound i) = t.renameBound (substituteIndex k i) := by
  induction t generalizing k i with
  | bound j =>
    by_cases h : j < k
    · simp [Term.substBound,Term.renameBound,substituteIndex,h]
    · by_cases e : j = k <;> simp [Term.substBound,Term.renameBound,substituteIndex,h,e]
  | free w | const w => rfl
  | lam a t ih => simp [Term.substBound,Term.shift,Term.renameBound,substituteIndex_lift,ih]
  | app f x ihf ihx => simp [Term.substBound,Term.renameBound,ihf,ihx]

/-- Beta application to a bound index after lifting a renaming just extends
that renaming with the selected index. No arbitrary term normalization
is required. -/
theorem beta_rename_index (t : Term) (ρ : BinderMap) (i : Nat) :
    (t.renameBound ρ.lift).substBound 0 (.bound i) = t.renameBound (ρ.extend i) := by
  rw [Term.substBound_index,Term.renameBound_comp]
  congr 1
  funext j
  cases j <;> simp [substituteIndex,BinderMap.lift,BinderMap.extend]

theorem Term.head_apps (t : Term) (xs : List Term) : (t.apps xs).head = t.head := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

theorem PatternShape.lam_inv {Γ : Context} {t : Term} (h : PatternShape Γ t)
    (a : Ty) (body : Term) (e : t = .lam a body) :
    PatternShape (a :: Γ) body := by
  cases h with
  | lam h => cases e; exact h
  | bound _ _ | const _ _ | app _ _ _ => cases e
  | free nd ha =>
    have hh := congrArg Term.head e
    rw [Term.head_apps] at hh
    contradiction

theorem Pattern.arrow_inv {Γ : Context} {t : Term} {a b : Ty}
    (h : Pattern Γ t (.arr a b)) :
    ∃ body, t = .lam a body ∧ Pattern (a :: Γ) body b := by
  have h₁ := h.1
  cases h₁ with
  | lam hbody => exact ⟨_,rfl,hbody,h.2.lam_inv a _ rfl⟩

theorem EtaExpand.functional {a : Ty} {t u : Term} (h : EtaExpand a t u) :
    u = etaExpand a t := by
  induction h with
  | base b t => rfl
  | arr ha hb iha ihb => simp [etaExpand,iha,ihb]

theorem EtaExpand.conv {Γ : Context} {a : Ty} {t u : Term}
    (h : EtaExpand a t u) (ht : t.typeOf Γ = some a) : Conv Γ a u t := by
  rw [h.functional]
  exact etaExpand_conv Γ a t ht

theorem Term.apps_head_exists (Γ : Context) (t : Term) (xs : List Term) (b : Ty)
    (ht : (t.apps xs).typeOf Γ = some b) :
    ∃ a, t.typeOf Γ = some a := by
  induction xs generalizing t with
  | nil => exact ⟨b,ht⟩
  | cons x xs ih =>
    obtain ⟨c,hc⟩ := ih (.app t x) ht
    obtain ⟨d,hd,_⟩ := (Term.typeOf_app_iff Γ t x c).mp hc
    exact ⟨.arr d c,hd⟩

theorem Conv.apps_fixed {Γ : Context} {a : Ty} {f g : Term}
    (h : Conv Γ a f g) (xs : List Term) (b : Ty)
    (ht : (f.apps xs).typeOf Γ = some b) :
    Conv Γ b (f.apps xs) (g.apps xs) := by
  induction xs generalizing a f g with
  | nil =>
    have e : a = b := Option.some.inj (h.typed.1.symm.trans ht)
    exact e ▸ h
  | cons x xs ih =>
    obtain ⟨c,hc⟩ := Term.apps_head_exists Γ (.app f x) xs b ht
    obtain ⟨d,hd,hx⟩ := (Term.typeOf_app_iff Γ f x c).mp hc
    have e : a = .arr d c := Option.some.inj (h.typed.1.symm.trans hd)
    subst a
    exact ih (h.appLeft hx) ht

/-- A long-normal pattern can be applied to an injective vector of
η-expanded bound variables fresh for the old binder images. The witness
is itself a long-normal pattern: at a β step the operation is only an
extension of the binder map, never a general higher-order substitution. -/
theorem pattern_apply_renamed {Δ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Δ is args) (nd : is.Nodup)
    (Γ : Context) (ρ : BinderMap) (p : Term) (a b : Ty)
    (hp : Pattern Γ p a) (hρ : ρ.typed Γ Δ) (hi : ρ.injOn Γ)
    (fresh : ∀ i ∈ is, ∀ k, k < Γ.length → ρ k ≠ i)
    (ht : ((p.renameBound ρ).apps args).typeOf Δ = some b) :
    ∃ u, Pattern Δ u b ∧ Conv Δ b ((p.renameBound ρ).apps args) u := by
  induction ha generalizing Γ ρ p a with
  | nil =>
    have hn := hp.renameBound Δ ρ hρ hi
    have e : a = b := Option.some.inj (hn.1.hasType.symm.trans ht)
    subst a
    exact ⟨_,hn,.refl hn.1.hasType⟩
  | @cons i d arg is args hlookup heta hargs ih =>
    obtain ⟨hn,ndtail⟩ := List.nodup_cons.mp nd
    obtain ⟨c,hc⟩ := Term.apps_head_exists Δ (.app (p.renameBound ρ) arg) args b ht
    obtain ⟨e,hf,harg⟩ := (Term.typeOf_app_iff Δ (p.renameBound ρ) arg c).mp hc
    have hArgConv := heta.conv (show (Term.bound i).typeOf Δ = some d from hlookup)
    have ed : e = d := Option.some.inj (harg.symm.trans hArgConv.typed.1)
    subst e
    have et : a = .arr d c := Option.some.inj ((hp.1.renameBound Δ ρ hρ).hasType.symm.trans hf)
    subst a
    obtain ⟨body,rfl,hbody⟩ := hp.arrow_inv
    have ht1 : Conv Δ c (.app ((Term.lam d body).renameBound ρ) arg)
      (.app ((Term.lam d body).renameBound ρ) (.bound i)) := Conv.appRight hf hArgConv
    have hβ : BetaEtaStep (.app ((Term.lam d body).renameBound ρ) (.bound i))
        (body.renameBound (ρ.extend i)) := by
      rw [← beta_rename_index body ρ i]
      exact .beta d (body.renameBound ρ.lift) (.bound i)
    have cv := (ht1.trans (.ofStep hβ ht1.typed.2)).apps_fixed args b ht
    have hρ' := ρ.extend_typed Γ Δ d i hρ hlookup
    have hi' := ρ.extend_injOn Γ d i hi (fresh i List.mem_cons_self)
    have fresh' : ∀ j ∈ is, ∀ k, k < (d :: Γ).length → (ρ.extend i) k ≠ j := by
      intro j hj k hk
      cases k with
      | zero => exact fun e => hn ((show i = j from e) ▸ hj)
      | succ k => exact fresh j (List.mem_cons_of_mem _ hj) k (by simp at hk; omega)
    obtain ⟨u,hu,hconv⟩ := ih ndtail (d :: Γ) (ρ.extend i) body c hbody hρ' hi' fresh' cv.typed.2
    exact ⟨u,hu,cv.trans hconv⟩

theorem pattern_apply_closed {Γ : Context} {is : List Nat} {args : List Term}
    (ha : BoundArguments Γ is args) (nd : is.Nodup)
    (p : Term) (a b : Ty) (h : Pattern [] p a) (ht : (p.apps args).typeOf Γ = some b) :
    ∃ u, Pattern Γ u b ∧ Conv Γ b (p.apps args) u := by
  have he := pattern_apply_renamed ha nd [] id p a b h
    (by intro i a hi; simp at hi) (by simp [BinderMap.injOn])
    (by simp) (by simpa [Term.renameBound_id] using ht)
  simpa [Term.renameBound_id] using he

end Papers.higher_order_pattern_anti_unification
