module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1
and Theorem 2(a), rule images are higher-order patterns.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.PatternSubstitution

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Wrap an already abstracted body with the specified ordered lambdas. -/
@[expose] def bindLams (vs : List Symbol) (t : Term) : Term :=
  vs.foldr (fun v b => .lam v.ty b) t

/-- The opened argument types in de Bruijn context order, nearest binder first. -/
@[expose] def binderTypes (vs : List Symbol) : Context := (vs.map Symbol.ty).reverse

/-- Abstract every named binder into the corresponding de Bruijn slot without adding the outer lambdas. -/
@[expose] def abstractAll : List Symbol → Term → Term
  | [], t => t
  | v :: vs, t => abstractFree v vs.length (abstractAll vs t)

theorem abstractFree_bindLams (v : Symbol) (k : Nat) (vs : List Symbol) (t : Term) :
    abstractFree v k (bindLams vs t) = bindLams vs (abstractFree v (k+vs.length) t) := by
  induction vs generalizing k with
  | nil => rfl
  | cons w vs ih =>
    change Term.lam w.ty (abstractFree v (k+1) (bindLams vs t)) =
      Term.lam w.ty (bindLams vs (abstractFree v (k+(vs.length+1)) t))
    rw [ih]
    congr 3
    omega

theorem close_bindLams (vs : List Symbol) (t : Term) :
    close vs t = bindLams vs (abstractAll vs t) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change Term.lam v.ty (abstractFree v 0 (close vs t)) =
      Term.lam v.ty (bindLams vs (abstractFree v vs.length (abstractAll vs t)))
    rw [ih,abstractFree_bindLams]
    simp

theorem binderTypes_cons (v : Symbol) (vs : List Symbol) :
    binderTypes (v :: vs) = binderTypes vs ++ [v.ty] := by simp [binderTypes]

theorem Pattern.bindLams {Γ : Context} {t : Term} {a : Ty} (vs : List Symbol)
    (h : Pattern (binderTypes vs ++ Γ) t a) :
    Pattern Γ (bindLams vs t) (arrowVector vs a) := by
  induction vs generalizing Γ with
  | nil => exact h
  | cons v vs ih =>
    have h' : Pattern (binderTypes vs ++ v.ty :: Γ) t a := by
      simpa [binderTypes_cons,List.append_assoc] using h
    have hp := ih h'
    exact ⟨.lam hp.1,.lam hp.2⟩

theorem abstractFree_apps (v : Symbol) (k : Nat) (t : Term) (xs : List Term) :
    abstractFree v k (t.apps xs) =
      (abstractFree v k t).apps (xs.map (abstractFree v k)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change abstractFree v k ((Term.app t x).apps xs) =
      (Term.app (abstractFree v k t) (abstractFree v k x)).apps (xs.map (abstractFree v k))
    exact ih _

theorem abstractAll_apps (vs : List Symbol) (t : Term) (xs : List Term) :
    abstractAll vs (t.apps xs) = (abstractAll vs t).apps (xs.map (abstractAll vs)) := by
  induction vs with
  | nil => simp [abstractAll]
  | cons v vs ih =>
    simp only [abstractAll,ih,abstractFree_apps,List.map_map]
    rfl

theorem abstractFree_shift_comm (v : Symbol) (t : Term) (i k : Nat) (h : i ≤ k) :
    abstractFree v (k+1) (t.shift i) = (abstractFree v k t).shift i := by
  induction t generalizing i k with
  | bound j => exact (Term.bound j).shift_comm i k h
  | free w =>
    by_cases he : v = w
    · simp [Term.shift,abstractFree,he,show ¬k < i by omega]
    · simp [Term.shift,abstractFree,he]
  | const c => rfl
  | lam a t ih =>
    simp only [abstractFree,Term.shift]
    rw [ih (i+1) (k+1) (by omega)]
  | app f x ihf ihx => simp [abstractFree,Term.shift,ihf i k h,ihx i k h]

theorem abstractFree_etaExpand (v : Symbol) (k : Nat) (a : Ty) (t : Term) :
    abstractFree v k (etaExpand a t) = etaExpand a (abstractFree v k t) := by
  induction a generalizing k t with
  | base b => rfl
  | arr a b iha ihb =>
    simp only [etaExpand,abstractFree,ihb,iha,abstractFree_shift_comm v t 0 k (Nat.zero_le k)]
    have e : 0 < k+1 := by omega
    rw [ite_eq_left e]

theorem abstractAll_etaExpand (vs : List Symbol) (a : Ty) (t : Term) :
    abstractAll vs (etaExpand a t) = etaExpand a (abstractAll vs t) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [abstractAll,ih,abstractFree_etaExpand]

theorem abstractAll_const (vs : List Symbol) (c : Symbol) :
    abstractAll vs (.const c) = .const c := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [abstractAll,ih,abstractFree]

/-- The position of a selected symbol in the reversed binder vector. -/
@[expose] def binderSlot : List Symbol → Symbol → Option Nat
  | [], _ => none
  | v :: vs, w =>
    match binderSlot vs w with
    | some i => some i
    | none => if v = w then some vs.length else none

theorem binderSlot_mem (vs : List Symbol) (w : Symbol) :
    (binderSlot vs w).isSome = true ↔ w ∈ vs := by
  induction vs with
  | nil => simp [binderSlot]
  | cons v vs ih =>
    cases e : binderSlot vs w with
    | some i =>
      have h := ih.mp (by simp [e])
      simp [binderSlot,e,h]
    | none =>
      have h : w ∉ vs := fun he => by simpa [e] using ih.mpr he
      by_cases eq : v = w
      · simp [binderSlot,e,eq]
      · simp [binderSlot,e,eq,Ne.symm eq,h]

theorem binderSlot_lookup (vs : List Symbol) (w : Symbol) (i : Nat)
    (h : binderSlot vs w = some i) : vs.reverse[i]? = some w := by
  induction vs generalizing i with
  | nil => simp [binderSlot] at h
  | cons v vs ih =>
    cases e : binderSlot vs w with
    | some j =>
      have hj := ih j e
      have hi : j = i := Option.some.inj (by simpa [binderSlot,e] using h)
      subst i
      have lt := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.reverse_cons,List.getElem?_append_left lt]
      exact hj
    | none =>
      by_cases he : v = w
      · subst v
        have hi : vs.length = i := Option.some.inj (by simpa [binderSlot,e] using h)
        subst i
        rw [List.reverse_cons,List.getElem?_append_right]
        · simp
        · simp
      · simp [binderSlot,e,he] at h

/-- Index of a named binder in the opened argument vector, counted from its end. -/
@[expose] def binderIndex (vs : List Symbol) (v : Symbol) : Nat :=
  (binderSlot vs v).getD 0

theorem binderIndex_slot (vs : List Symbol) (v : Symbol) (hv : v ∈ vs) :
    binderSlot vs v = some (binderIndex vs v) := by
  have h := (binderSlot_mem vs v).mpr hv
  cases e : binderSlot vs v with
  | none => simp [e] at h
  | some i => simp [binderIndex,e]

theorem binderIndex_lookup (vs : List Symbol) (v : Symbol) (hv : v ∈ vs) :
    vs.reverse[binderIndex vs v]? = some v :=
  binderSlot_lookup vs v _ (binderIndex_slot vs v hv)

theorem binderIndex_typed (vs : List Symbol) (v : Symbol) (hv : v ∈ vs) :
    (binderTypes vs)[binderIndex vs v]? = some v.ty := by
  rw [binderTypes,← List.map_reverse,List.getElem?_map,binderIndex_lookup vs v hv]
  rfl

theorem abstractAll_free (vs : List Symbol) (w : Symbol) :
    abstractAll vs (.free w) =
      match binderSlot vs w with
      | some i => .bound i
      | none => .free w := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [abstractAll,binderSlot]
    rw [ih]
    cases e : binderSlot vs w with
    | some i =>
      have lt := (List.getElem?_eq_some_iff.mp (binderSlot_lookup vs w i e)).1
      have lt' : i < vs.length := by simpa using lt
      simp [abstractFree,lt']
    | none =>
      by_cases eq : v = w <;> simp [abstractFree,eq]

theorem abstractAll_free_bound (vs : List Symbol) (w : Symbol) (h : w ∈ vs) :
    abstractAll vs (.free w) = .bound (binderIndex vs w) := by
  rw [abstractAll_free,binderIndex_slot vs w h]

theorem abstractAll_free_rigid (vs : List Symbol) (w : Symbol) (h : w ∉ vs) :
    abstractAll vs (.free w) = .free w := by
  rw [abstractAll_free]
  cases e : binderSlot vs w with
  | some i => exact False.elim (h ((binderSlot_mem vs w).mp (by simp [e])))
  | none => rfl


theorem binderIndex_nodup (vs ws : List Symbol) (h : ws.Nodup)
    (sub : ∀ w ∈ ws, w ∈ vs) : (ws.map (binderIndex vs)).Nodup := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hn := List.nodup_cons.mp h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2 (fun x hx => sub x (by simp [hx]))⟩
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have hw := binderIndex_lookup vs w (sub w (by simp))
    have hx' := binderIndex_lookup vs x (sub x (by simp [hx]))
    rw [he,hw] at hx'
    exact hn.1 (Option.some.inj hx' ▸ hx)

theorem binderArguments (vs ws : List Symbol) (sub : ∀ w ∈ ws, w ∈ vs) :
    BoundArguments (binderTypes vs) (ws.map (binderIndex vs))
      (ws.map fun w => etaExpand w.ty (.bound (binderIndex vs w))) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    exact .cons (binderIndex_typed vs w (sub w (by simp)))
      (etaExpand_correct _ _) (ih (fun x hx => sub x (by simp [hx])))

theorem neutralBinderApps (vs ws : List Symbol) (h : Term) (a : Ty)
    (hn : Neutral (binderTypes vs) h (arrowVector ws a))
    (sub : ∀ w ∈ ws, w ∈ vs) :
    Neutral (binderTypes vs)
      (h.apps (ws.map fun w => etaExpand w.ty (.bound (binderIndex vs w)))) a := by
  induction ws generalizing h with
  | nil => exact hn
  | cons w ws ih =>
    have hw := etaExpand_neutral_pattern (binderTypes vs) w.ty (.bound (binderIndex vs w))
      (.bound (binderIndex_typed vs w (sub w (by simp)))) (.bound _ _)
    exact ih _ (.app hn hw.1) (fun x hx => sub x (by simp [hx]))

theorem abstractedCall_pattern (vs : List Symbol) (q : AUP)
    (fresh : q.generalizer ∉ vs) (nd : q.args.Nodup)
    (sub : ∀ w ∈ q.args, w ∈ vs)
    (ty : q.generalizer.ty = arrowVector q.args q.result) :
    Pattern (binderTypes vs) (abstractAll vs q.call) q.result := by
  unfold AUP.call
  rw [abstractAll_etaExpand,abstractAll_apps,abstractAll_free_rigid vs _ fresh,List.map_map]
  have he : q.args.map (abstractAll vs ∘ fun w => etaExpand w.ty (.free w)) =
      q.args.map (fun w => etaExpand w.ty (.bound (binderIndex vs w))) := by
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply,abstractAll_etaExpand,abstractAll_free_bound vs w (sub w hw)]
  rw [he]
  apply etaExpand_neutral_pattern
  · apply neutralBinderApps
    · rw [← ty]
      exact .free _ _
    · exact sub
  · exact .free (binderIndex_nodup vs q.args nd sub) (binderArguments vs q.args sub)

theorem closedCall_pattern (vs : List Symbol) (q : AUP)
    (fresh : q.generalizer ∉ vs) (nd : q.args.Nodup)
    (sub : ∀ w ∈ q.args, w ∈ vs)
    (ty : q.generalizer.ty = arrowVector q.args q.result) :
    Pattern [] (close vs q.call) (arrowVector vs q.result) := by
  rw [close_bindLams]
  apply Pattern.bindLams
  simpa using abstractedCall_pattern vs q fresh nd sub ty

end Papers.higher_order_pattern_anti_unification
