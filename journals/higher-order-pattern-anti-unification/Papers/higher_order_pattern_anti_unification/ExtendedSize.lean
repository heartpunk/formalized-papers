module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 2.
Extended size and amortization charges for actual Dec/Abs rules.
No claim about concrete data-structure operation costs.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.ThreePhases

public section
namespace Papers.higher_order_pattern_anti_unification

/-- Number of occurrences of a selected external binder, adjusted
under nested lambdas. -/
@[expose] def Term.boundCountAt (k : Nat) : Term → Nat
  | .bound i => if i = k then 1 else 0
  | .free _ | .const _ => 0
  | .lam _ t => t.boundCountAt (k+1)
  | .app f x => f.boundCountAt k + x.boundCountAt k

/-- Count references within the specified enclosing context, including
those bound by abstractions inside the term. -/
@[expose] def Term.boundBelow (k : Nat) : Term → Nat
  | .bound i => if i < k then 1 else 0
  | .free _ | .const _ => 0
  | .lam _ t => t.boundBelow (k+1)
  | .app f x => f.boundBelow k + x.boundBelow k

/-- Number of binary application constructors; a curried spine of
arity m contains m application constructors. -/
@[expose] def Term.appCount : Term → Nat
  | .bound _ | .free _ | .const _ => 0
  | .lam _ t => t.appCount
  | .app f x => 1 + f.appCount + x.appCount

/-- The extended size in Lemma 2: charge every argument link,
head, abstraction, and occurrence of its bound variable. -/
@[expose] def Term.extendedSize : Term → Nat
  | .bound _ | .free _ | .const _ => 1
  | .lam _ t => 1 + t.boundCountAt 0 + t.extendedSize
  | .app f x => 1 + f.extendedSize + x.extendedSize

theorem Term.boundBelow_succ (t : Term) (k : Nat) :
    t.boundBelow (k+1) = t.boundBelow k + t.boundCountAt k := by
  induction t generalizing k with
  | bound i =>
    by_cases h : i < k
    · have ne : i ≠ k := by omega
      have lt : i < k+1 := by omega
      simp [Term.boundBelow,Term.boundCountAt,h,ne,lt]
    · by_cases e : i = k
      · subst i; simp [Term.boundBelow,Term.boundCountAt]
      · have nlt : ¬ i < k+1 := by omega
        simp [Term.boundBelow,Term.boundCountAt,h,e,nlt]
  | free _ | const _ => rfl
  | lam _ t ih => exact ih (k+1)
  | app f x ihf ihx => simp only [Term.boundBelow,Term.boundCountAt,ihf,ihx]; omega

theorem Term.boundBelow_le_size (t : Term) (k : Nat) : t.boundBelow k ≤ t.nodeSize := by
  induction t generalizing k with
  | bound i => simp only [Term.boundBelow,Term.nodeSize]; split <;> omega
  | free _ | const _ => exact Nat.zero_le _
  | lam _ t ih => simp only [Term.boundBelow,Term.nodeSize]; have := ih (k+1); omega
  | app f x ihf ihx =>
      simp only [Term.boundBelow,Term.nodeSize]; have := ihf k; have := ihx k; omega

theorem Term.appCount_lt_size (t : Term) : t.appCount < t.nodeSize := by
  induction t with
  | bound _ | free _ | const _ => exact Nat.zero_lt_succ _
  | lam _ t ih => simp only [Term.appCount,Term.nodeSize]; omega
  | app f x ihf ihx => simp only [Term.appCount,Term.nodeSize]; omega

theorem Term.extendedSize_eq (t : Term) :
    t.extendedSize = t.nodeSize + t.appCount + t.boundBelow 0 := by
  induction t with
  | bound i => simp [Term.extendedSize,Term.nodeSize,Term.appCount,Term.boundBelow]
  | free _ | const _ => rfl
  | lam _ t ih =>
    simp only [Term.extendedSize,Term.nodeSize,Term.appCount,Term.boundBelow]
    rw [t.boundBelow_succ 0,ih]
    omega
  | app f x ihf ihx =>
      simp only [Term.extendedSize,Term.nodeSize,Term.appCount,Term.boundBelow,ihf,ihx]; omega

/-- The paper's extended-size bound, including terms with nested
abstractions and arbitrary external indices. -/
theorem Term.extendedSize_le_three (t : Term) : t.extendedSize ≤ 3 * t.nodeSize := by
  rw [t.extendedSize_eq]
  have := t.appCount_lt_size
  have := t.boundBelow_le_size 0
  omega

theorem boundCountAt_open_below (v : Symbol) (t : Term) (j k : Nat) (lt : j < k) :
    (openAt v k t).boundCountAt j = t.boundCountAt j := by
  induction t generalizing k j with
  | bound i =>
    simp only [openAt]
    split
    · rfl
    · split
      · subst i
        have ne : k ≠ j := by omega
        simp [Term.boundCountAt,ne]
      · have hni : i ≠ j := by omega
        have hnj : i-1 ≠ j := by omega
        simp [Term.boundCountAt,hni,hnj]
  | free _ | const _ => rfl
  | lam _ t ih => exact ih (j+1) (k+1) (Nat.succ_lt_succ lt)
  | app f x ihf ihx => simp only [openAt,Term.boundCountAt,ihf j k lt,ihx j k lt]

/-- Opening an external binder does not change internal abstraction
occurrence charges or the number of application links. -/
theorem extendedSize_open (v : Symbol) (t : Term) (k : Nat) :
    (openAt v k t).extendedSize = t.extendedSize := by
  induction t generalizing k with
  | bound i =>
    simp only [openAt]
    split <;> first | rfl | split <;> rfl
  | free _ | const _ => rfl
  | lam _ t ih =>
    simp only [openAt,Term.extendedSize]
    rw [boundCountAt_open_below v t 0 (k+1) (Nat.zero_lt_succ k),ih]
  | app f x ihf ihx => simp only [openAt,Term.extendedSize,ihf,ihx]

theorem Term.extendedSize_apps (h : Term) (xs : List Term) :
    (h.apps xs).extendedSize = h.extendedSize + xs.length + (xs.map Term.extendedSize).sum := by
  induction xs generalizing h with
  | nil => simp [Term.apps]
  | cons x xs ih =>
    change ((Term.app h x).apps xs).extendedSize = _
    rw [ih]
    simp only [Term.extendedSize,List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Extended input weight excludes the AUP's argument-vector representation
and accumulated substitution, as in the paper's potential function. -/
@[expose] def AUP.extWeight (q : AUP) : Nat := q.left.extendedSize + q.right.extendedSize

/-- Sum of extended input weights over a finite collection. -/
@[expose] def extWeight (qs : List AUP) : Nat := (qs.map AUP.extWeight).sum

theorem extWeight_cons (q : AUP) (qs : List AUP) :
    extWeight (q :: qs) = q.extWeight + extWeight qs := rfl

theorem extWeight_append (qs rs : List AUP) :
    extWeight (qs ++ rs) = extWeight qs + extWeight rs := by
  simp [extWeight,List.map_append,List.sum_append]

theorem extWeight_perm {qs rs : List AUP} (h : qs.Perm rs) : extWeight qs = extWeight rs := by
  induction h with
  | nil => rfl
  | cons q h ih => simp only [extWeight_cons,ih]
  | swap q r qs => simp only [extWeight_cons]; omega
  | trans h k ih ihk => exact ih.trans ihk

theorem extWeight_columns (cs : List AUP) :
    extWeight cs = ((cs.map AUP.left).map Term.extendedSize).sum +
      ((cs.map AUP.right).map Term.extendedSize).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [extWeight_cons,AUP.extWeight,List.map_cons,List.sum_cons,ih]
    omega

theorem extWeight_le_three (qs : List AUP) : extWeight qs ≤ 3 * weight qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [extWeight_cons,weight_cons,AUP.extWeight,AUP.weight]
    have := q.left.extendedSize_le_three
    have := q.right.extendedSize_le_three
    omega

/-- A Dec removes a head and all its argument links on each side. Its
exact paired extended-size decrease is twice one plus the arity. -/
theorem dec_extended_charge (q : AUP) (cs : List AUP) (h : Term) (ts ss : List Term)
    (rigid : RigidHead q.args h) (l : q.left = h.apps ts) (r : q.right = h.apps ss)
    (child : DecChildren q ts ss cs) :
    q.extWeight = extWeight cs + 2 * (cs.length+1) := by
  rw [extWeight_columns,child.lefts,child.rights,AUP.extWeight,l,r,
    Term.extendedSize_apps,Term.extendedSize_apps]
  have len := congrArg List.length child.lefts
  have len' := congrArg List.length child.rights
  simp only [List.length_map] at len len'
  have size : h.extendedSize = 1 := by
    cases h with
    | const _ | free _ => rfl
    | bound _ | lam _ _ | app _ _ => cases rigid
  rw [size]
  omega

/-- An Abs removes one abstraction on each side and charges precisely
the number of occurrences of those opened binders. -/
theorem abs_extended_charge (q : AUP) (a b : Ty) (v X : Symbol) (t s : Term)
    (l : q.left = .lam a t) (r : q.right = .lam a s) :
    q.extWeight = (absChild q v X b t s).extWeight + (2+t.boundCountAt 0+s.boundCountAt 0) := by
  simp only [AUP.extWeight,absChild,l,r,Term.extendedSize,extendedSize_open]
  omega

/-- Charge trace for Dec/Abs: each actual selected rule contributes
its exact structural potential decrease. No assumptions about runtime
of a representation are embedded in this relation. -/
inductive FirstPhaseCharge : State → State → Nat → Prop where
  | dec (st : State) (q : AUP) (rest cs : List AUP) (head : Term) (ts ss : List Term)
      (b : String) (wf : st.wellFormed) (perm : st.pending.Perm (q :: rest))
      (ty : q.result = .base b) (rigid : RigidHead q.args head)
      (l : q.left = head.apps ts) (r : q.right = head.apps ss)
      (child : DecChildren q ts ss cs) (fr : st.fresh (cs.map AUP.generalizer)) :
      FirstPhaseCharge st
        ⟨cs ++ rest,st.store,st.subst.comp [(q.generalizer,
          close q.args (head.apps (cs.map AUP.call))) ]⟩
        (2*(cs.length+1))
  | abs (st : State) (q : AUP) (rest : List AUP) (a b : Ty) (t s : Term)
      (v X : Symbol) (wf : st.wellFormed) (perm : st.pending.Perm (q :: rest))
      (ty : q.result = .arr a b) (l : q.left = .lam a t) (r : q.right = .lam a s)
      (vty : v.ty = a) (fr : st.fresh [v,X]) (Xty : X.ty = (absChild q v X b t s).metaType) :
      FirstPhaseCharge st
        ⟨absChild q v X b t s :: rest,st.store,
          st.subst.comp [(q.generalizer,close (q.args ++ [v]) (absChild q v X b t s).call)]⟩
        (2+t.boundCountAt 0+s.boundCountAt 0)

theorem FirstPhaseCharge.potential {s t : State} {c : Nat} (h : FirstPhaseCharge s t c) :
    extWeight s.pending = extWeight t.pending + c := by
  cases h with
  | dec q rest cs head ts ss b wf perm ty rigid l r child fr =>
    have e := extWeight_perm perm
    rw [extWeight_cons,dec_extended_charge q cs head ts ss rigid l r child] at e
    change _ = extWeight (cs ++ rest) + _
    rw [extWeight_append]
    omega
  | abs q rest a b t s v X wf perm ty l r vty fr Xty =>
    have e := extWeight_perm perm
    rw [extWeight_cons,abs_extended_charge q a b v X t s l r] at e
    change _ = extWeight (absChild q v X b t s :: rest) + _
    rw [extWeight_cons]
    omega

theorem Step.firstPhase_charge {s t : State} (h : Step s t) (p : decAbsPhase s t) :
    ∃ c, FirstPhaseCharge s t c := by
  cases h with
  | dec => exact ⟨_,.dec _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  | abs => exact ⟨_,.abs _ _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›⟩
  | sol q rest Y b wf perm ty cl fr yty =>
    have e := congrArg List.length p.2
    simp only [List.length_cons] at e
    exact False.elim (Nat.ne_of_gt (Nat.lt_succ_self _) e)
  | mer => exact False.elim (Nat.lt_irrefl _ p.1)

/-- Accumulate the structural charges of an actual first-phase
derivation, one exact charge per rule. -/
inductive FirstPhaseCharges : State → State → Nat → Nat → Prop where
  | refl (s : State) : FirstPhaseCharges s s 0 0
  | cons {s t u : State} {n c d : Nat} :
      FirstPhaseCharge s t c → FirstPhaseCharges t u n d →
      FirstPhaseCharges s u (n+1) (c+d)

theorem StepsWith.firstPhaseCharges {s t : State} {n : Nat}
    (h : StepsWith decAbsPhase s n t) : ∃ c, FirstPhaseCharges s t n c := by
  induction h with
  | refl s => exact ⟨0,.refl s⟩
  | cons h p tail ih =>
    obtain ⟨c,hs⟩ := h.firstPhase_charge p
    obtain ⟨d,ht⟩ := ih
    exact ⟨c+d,.cons hs ht⟩

theorem FirstPhaseCharges.potential {s t : State} {n c : Nat}
    (h : FirstPhaseCharges s t n c) :
    extWeight s.pending = extWeight t.pending + c := by
  induction h with
  | refl => simp
  | cons h tail ih => rw [h.potential,ih]; omega

/-- Amortized linear bound on the specified structural operation
charges. This is a representation-independent potential identity,
not a proof that actual pointer and substitution-index operations
have the assumed constant costs. -/
theorem phase_one_structural_charge_bound {s t : State} {n : Nat}
    (h : StepsWith decAbsPhase s n t) :
    ∃ c, FirstPhaseCharges s t n c ∧ c ≤ 3 * weight s.pending := by
  obtain ⟨c,hc⟩ := h.firstPhaseCharges
  have e := hc.potential
  have b := extWeight_le_three s.pending
  exact ⟨c,hc,by omega⟩

end Papers.higher_order_pattern_anti_unification
