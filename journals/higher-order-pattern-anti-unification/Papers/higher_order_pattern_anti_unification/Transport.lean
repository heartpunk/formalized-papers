module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 2,
the role of freshness and the common witness substitutions.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.Scope

public section

namespace Papers.higher_order_pattern_anti_unification

/-- A shift above all available binders has no effect on a well-typed
term. In particular, a well-typed closed substitution image is unaffected
by shifting it under new binders. -/
theorem Term.shift_of_typed (t : Term) (Γ : Context) (a : Ty) (k : Nat)
    (ht : t.typeOf Γ = some a) (hk : Γ.length ≤ k) : t.shift k = t := by
  induction t generalizing Γ a k with
  | bound i =>
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp ht
    have e : i < k := by omega
    simp [Term.shift,e]
  | free v | const v => rfl
  | lam b t ih =>
    obtain ⟨c,hc,_⟩ := (Term.typeOf_lam_iff Γ b a t).mp ht
    simp only [Term.shift]
    rw [ih (b :: Γ) c (k+1) hc (by simp; omega)]
  | app f x ihf ihx =>
    obtain ⟨b,hf,hx⟩ := (Term.typeOf_app_iff Γ f x a).mp ht
    simp only [Term.shift]
    rw [ihf Γ (.arr b a) k hf hk, ihx Γ b k hx hk]

theorem Substitution.lift_closed (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) : σ.lift = σ :=
  funext (fun v => (σ v).shift_of_typed [] v.ty 0 (hσ v) (Nat.zero_le _))

theorem abstract_eq_shift (v : Symbol) (k : Nat) (t : Term)
    (h : v ∉ t.freeOccurrences) : abstractFree v k t = t.shift k := by
  induction t generalizing k with
  | bound i | const i => rfl
  | free w =>
    have he : v ≠ w := fun e => h (by simp [Term.freeOccurrences,e])
    simp [abstractFree,Term.shift,he]
  | lam a b ih =>
    simp only [abstractFree,Term.shift]
    rw [ih (k+1) h]
  | app f x ihf ihx =>
    simp only [abstractFree,Term.shift]
    rw [ihf k (fun he => h (List.mem_append_left _ he)),
        ihx k (fun he => h (List.mem_append_right _ he))]

/-- A closed simultaneous substitution commutes with abstraction if it
fixes the abstracted variable and none of its other used images contains
that variable free. These are derived below for the paper's witnesses. -/
theorem abstract_subst_closed (σ : Substitution) (v : Symbol) (k : Nat) (t : Term)
    (typed : ∀ w, (σ w).typeOf [] = some w.ty)
    (fixed : σ v = .free v)
    (fresh : ∀ w ∈ t.freeOccurrences, w ≠ v → v ∉ (σ w).freeOccurrences) :
    abstractFree v k (t.substFree σ) = (abstractFree v k t).substFree σ := by
  induction t generalizing k with
  | bound i => simp [Term.substFree,abstractFree]
  | const c => rfl
  | free w =>
    by_cases h : v = w
    · subst w
      simp [Term.substFree,abstractFree,fixed]
    · simp only [Term.substFree,abstractFree,ite_eq_right h]
      rw [abstract_eq_shift v k (σ w) (fresh w (by simp [Term.freeOccurrences]) (Ne.symm h))]
      exact (σ w).shift_of_typed [] w.ty k (typed w) (Nat.zero_le k)
  | lam a b ih =>
    simp only [Term.substFree,abstractFree,Substitution.lift_closed σ typed]
    rw [ih (k+1) fresh]
  | app f x ihf ihx =>
    simp only [Term.substFree,abstractFree]
    rw [ihf k (fun w hw => fresh w (List.mem_append_left _ hw)),
        ihx k (fun w hw => fresh w (List.mem_append_right _ hw))]

theorem close_subst_closed (σ : Substitution) (vs : List Symbol) (t : Term)
    (typed : ∀ w, (σ w).typeOf [] = some w.ty)
    (fixed : ∀ v ∈ vs, σ v = .free v)
    (fresh : ∀ v ∈ vs, ∀ w ∈ t.freeOccurrences, w ≠ v → v ∉ (σ w).freeOccurrences) :
    close vs (t.substFree σ) = (close vs t).substFree σ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change Term.lam v.ty (abstractFree v 0 (close vs (t.substFree σ))) =
      (Term.lam v.ty (abstractFree v 0 (close vs t))).substFree σ
    rw [ih (fun u hu => fixed u (List.mem_cons_of_mem _ hu))
      (fun u hu => fresh u (List.mem_cons_of_mem _ hu))]
    rw [abstract_subst_closed σ v 0 (close vs t) typed (fixed v List.mem_cons_self)
      (fun w hw => fresh v List.mem_cons_self w
        (freeOccurrences_close_subset vs t w hw))]
    simp [Term.substFree, Substitution.lift_closed σ typed]

/-- A witness maps every non-generalizer to itself and every generalizer to
the closure of its input. The closure cannot contain a tracked opened
binder free when scope coverage holds. -/
theorem State.witness_avoids (st : State) (side : Side) (wf : st.wellFormed)
    (vs : List Symbol) (sc : st.scopedAt vs) (v : Symbol) (hv : v ∈ vs)
    (w : Symbol) (hne : w ≠ v) : v ∉ ((st.witness side).apply w).freeOccurrences := by
  by_cases h : ∃ q ∈ st.problems, q.generalizer = w
  · obtain ⟨q,hq,e⟩ := h
    subst w
    rw [st.witness_image side wf q hq,freeOccurrences_close_iff]
    intro h
    apply h.2
    apply sc q hq v hv
    cases side with
    | left => exact List.mem_append_left _ (List.mem_append_right _ h.1)
    | right => exact List.mem_append_right _ h.1
  · have hf := st.witness_fixes side w (fun q hq e => h ⟨q,hq,e⟩)
    rw [hf]
    simp [Term.freeOccurrences,Ne.symm hne]

theorem State.witness_fixes_opened (st : State) (side : Side) (wf : st.wellFormed)
    (v : Symbol) (hv : v ∈ st.opened) : (st.witness side).apply v = .free v := by
  obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp hv
  apply st.witness_fixes
  intro r hr he
  exact wf.2.2.1 r hr q hq (he ▸ List.mem_append_left _ (List.mem_append_left _ ha))

theorem Step.sourceWellFormed {st st' : State} (h : Step st st') : st.wellFormed := by
  cases h with
  | dec q rest cs head ts ss b wf => exact wf
  | abs q rest a b t s v X wf => exact wf
  | sol q rest Y b wf => exact wf
  | mer q r rest f wf => exact wf

/-- Existing non-generalizer symbols cannot become newly allocated
generalizers. The statement refers to actual old-state symbols and each
actual rule's freshness premises. -/
theorem Step.preservesRigid {st st' : State} (h : Step st st') (v : Symbol)
    (hv : v ∈ st.symbols) (rigid : ∀ q ∈ st.problems, q.generalizer ≠ v) :
    ∀ q ∈ st'.problems, q.generalizer ≠ v := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rh l r child fr =>
    intro u hu
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_append.mp he with hc | hc
      · exact fun eq => fr.2 u.generalizer (List.mem_map.mpr ⟨u,hc,rfl⟩) (eq ▸ hv)
      · exact rigid u (List.mem_append_left _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hc)))
    · exact rigid u (List.mem_append_right _ he)
  | abs q rest a b t s w X wf hp ty l r vty fr xty =>
    intro u hu
    rcases List.mem_append.mp hu with he | he
    · rcases List.mem_cons.mp he with e | e
      · subst u
        exact fun eq => fr.2 X (by simp) (show X ∈ st.symbols from (show X = v from eq) ▸ hv)
      · exact rigid u (List.mem_append_left _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ e)))
    · exact rigid u (List.mem_append_right _ he)
  | sol q rest Y b wf hp ty clash fr yty =>
    intro u hu
    rcases List.mem_append.mp hu with he | he
    · exact rigid u (List.mem_append_left _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ he)))
    · rcases List.mem_cons.mp he with e | e
      · subst u
        exact fun eq => fr.2 Y (by simp) (show Y ∈ st.symbols from (show Y = v from eq) ▸ hv)
      · exact rigid u (List.mem_append_right _ e)
  | mer q r rest f wf hp mat =>
    intro u hu
    rcases List.mem_append.mp hu with he | he
    · exact rigid u (List.mem_append_left _ he)
    · apply rigid u (List.mem_append_right _ (hp.mem_iff.mpr _))
      rcases List.mem_cons.mp he with e | e
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

theorem Step.witness_fixes_oldOpened {st st' : State} (h : Step st st')
    (side : Side) (v : Symbol) (hv : v ∈ st.opened) :
    (st'.witness side).apply v = .free v := by
  obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp hv
  apply st'.witness_fixes
  apply h.preservesRigid v
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ ha))⟩
  · intro r hr he
    exact h.sourceWellFormed.2.2.1 r hr q hq
      (he ▸ List.mem_append_left _ (List.mem_append_left _ ha))


/-- Shifting across an inserted binder to the right of the substituted
binder commutes with capture-safe bound substitution. -/
theorem Term.shift_substBound_after (t u : Term) (k j : Nat) (h : k ≤ j) :
    (t.substBound k u).shift j =
      (t.shift (j+1)).substBound k (u.shift j) := by
  induction t generalizing u k j with
  | bound i =>
    by_cases hi : i < k
    · have hj : i < j := by omega
      have hj' : i < j+1 := by omega
      simp [Term.substBound,Term.shift,hi,hj,hj']
    · by_cases he : i = k
      · subst i
        have hj : k < j+1 := by omega
        simp [Term.substBound,Term.shift,hj]
      · have hk : k < i := by omega
        by_cases hj : i < j+1
        · have h' : i-1 < j := by omega
          simp [Term.substBound,Term.shift,hi,he,hj,h']
        · have h' : ¬i-1 < j := by omega
          have h'' : ¬i+1 < k := by omega
          have hne : i+1 ≠ k := by omega
          simp [Term.substBound,Term.shift,hi,he,hj,h',h'',hne]
          omega
  | free v | const v => rfl
  | lam a b ih =>
    simp only [Term.substBound,Term.shift]
    rw [ih (u.shift 0) (k+1) (j+1) (by omega), Term.shift_comm u 0 j (Nat.zero_le j)]
  | app f x ihf ihx => simp [Term.substBound,Term.shift,ihf u k j h,ihx u k j h]

theorem BetaEtaStep.shift {t u : Term} (h : BetaEtaStep t u) :
    ∀ j, BetaEtaStep (t.shift j) (u.shift j) := by
  induction h with
  | beta a b u =>
    intro j
    simp only [Term.shift]
    rw [Term.shift_substBound_after b u 0 j (Nat.zero_le j)]
    exact .beta a (b.shift (j+1)) (u.shift j)
  | eta a f =>
    intro j
    simp only [Term.shift, Term.shift_comm f 0 j (Nat.zero_le j)]
    have h : 0 < j+1 := by omega
    rw [ite_eq_left h]
    exact .eta a (f.shift j)
  | lam h ih => intro j; exact .lam (ih (j+1))
  | left h ih => intro j; exact .left (ih j)
  | right h ih => intro j; exact .right (ih j)

theorem Conv.shift {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u)
    (pre post : Context) (b : Ty) (e : Γ = pre ++ post) :
    Conv (pre ++ b :: post) a (t.shift pre.length) (u.shift pre.length) := by
  induction h with
  | step ht _ hs =>
    exact .ofStep (hs.shift pre.length)
      ((Term.typeOf_shift _ pre post b).trans (e ▸ ht))
  | refl ht => exact .refl ((Term.typeOf_shift _ pre post b).trans (e ▸ ht))
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Map the selected free symbol to one bound index while preserving all other free symbols. -/
@[expose] def bindMap (v : Symbol) (k : Nat) : Substitution :=
  fun w => if v = w then .bound k else .free w

theorem bindMap_lift (v : Symbol) (k : Nat) :
    (bindMap v k).lift = bindMap v (k+1) := by
  funext w
  by_cases e : v = w <;> simp [bindMap,Substitution.lift,Term.shift,e]

theorem abstractFree_as_subst (v : Symbol) (k : Nat) (t : Term) :
    abstractFree v k t = (t.shift k).substFree (bindMap v k) := by
  induction t generalizing k with
  | bound i => simp [abstractFree,Term.shift,Term.substFree]
  | free w => rfl
  | const c => rfl
  | lam a b ih => simp [abstractFree,Term.shift,Term.substFree,bindMap_lift,ih]
  | app f x ihf ihx => simp [abstractFree,Term.shift,Term.substFree,ihf,ihx]

theorem bindMap_typed (v : Symbol) (pre post : Context) :
    ∀ w, (bindMap v pre.length w).typeOf (pre ++ v.ty :: post) = some w.ty := by
  intro w
  by_cases e : v = w
  · subst w
    simp [bindMap,Term.typeOf]
  · simp [bindMap,Term.typeOf,e]

/-- Abstraction transports conversion because it is the composition of a
typed binder insertion and a well-typed free substitution. -/
theorem Conv.abstract {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u)
    (v : Symbol) (pre post : Context) (e : Γ = pre ++ post) :
    Conv (pre ++ v.ty :: post) a (abstractFree v pre.length t) (abstractFree v pre.length u) := by
  rw [abstractFree_as_subst,abstractFree_as_subst]
  exact (h.shift pre post v.ty e).substFree _ (bindMap_typed v pre post)

theorem Conv.close {a : Ty} {t u : Term} (h : Conv [] a t u) (vs : List Symbol) :
    Conv [] (arrowVector vs a) (close vs t) (close vs u) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact (ih.abstract v [] [] rfl).lam


theorem Step.witness_close {st st' : State} (h : Step st st')
    (sc : st.scoped) (side : Side) (vs : List Symbol) (t : Term)
    (track : ∀ v ∈ vs, v ∈ st.opened ∨ v ∈ st'.opened) :
    (close vs t).substFree (st'.witness side).apply =
      close vs (t.substFree (st'.witness side).apply) := by
  have wf := h.preservesWellFormed
  exact (close_subst_closed _ vs t (st'.witness_typed side wf)
    (fun v hv => (track v hv).elim (h.witness_fixes_oldOpened side v)
      (st'.witness_fixes_opened side wf v))
    (fun v hv w _ hne => (track v hv).elim
      (fun he => st'.witness_avoids side wf st.opened (h.preservesScopedAt st.opened sc) v he w hne)
      (fun he => st'.witness_avoids side wf st'.opened (h.preservesScoped sc) v he w hne))).symm

theorem close_append (xs ys : List Symbol) (t : Term) :
    close (xs ++ ys) t = close xs (close ys t) := by simp [close,List.foldr_append]

theorem abstract_open (v : Symbol) (k : Nat) (t : Term) (h : v ∉ t.freeOccurrences) :
    abstractFree v k (openAt v k t) = t := by
  induction t generalizing k with
  | bound i =>
    by_cases e : i < k
    · simp [openAt,abstractFree,e]
    · by_cases he : i = k
      · subst i
        simp [openAt,abstractFree]
      · have hi : ¬i-1 < k := by omega
        simp [openAt,abstractFree,e,he,hi]
        omega
  | free w =>
    have e : v ≠ w := fun e => h (by simp [Term.freeOccurrences,e])
    simp [openAt,abstractFree,e]
  | const c => rfl
  | lam a b ih => simp [openAt,abstractFree,ih (k+1) h]
  | app f x ihf ihx =>
    simp only [openAt,abstractFree]
    rw [ihf k (fun he => h (List.mem_append_left _ he)),
        ihx k (fun he => h (List.mem_append_right _ he))]

theorem close_one_open (v : Symbol) (t : Term) (h : v ∉ t.freeOccurrences) :
    close [v] (openAt v 0 t) = .lam v.ty t := by
  change Term.lam v.ty (abstractFree v 0 (openAt v 0 t)) = _
  rw [abstract_open v 0 t h]

/-- Any finite argument list whose application is typed determines the
function's arrow vector, provided each argument's type is specified. -/
theorem apps_head_type (Γ : Context) (h : Term) (xs : List Term) (as : List Ty) (b : Ty)
    (ha : xs.map (Term.typeOf Γ) = as.map some)
    (ht : (h.apps xs).typeOf Γ = some b) :
    h.typeOf Γ = some (as.foldr Ty.arr b) := by
  induction xs generalizing h as with
  | nil =>
    cases as with
    | nil => exact ht
    | cons a as => simp at ha
  | cons x xs ih =>
    cases as with
    | nil => simp at ha
    | cons a as =>
      obtain ⟨hx,htail⟩ := List.cons.inj ha
      have he := ih (.app h x) as htail ht
      obtain ⟨d,hf,hd⟩ := (Term.typeOf_app_iff Γ h x (as.foldr Ty.arr b)).mp he
      have ed := Option.some.inj (hx.symm.trans hd)
      rw [ed]
      exact hf

/-- Transport conversion through a left-associated application of a typed
vector of AUP terms. Each argument is related by its own actual
conversion proof and the common rigid head is related as a function. -/
theorem Conv.apps_children {Γ : Context} {b : Ty} {f g : Term}
    (qs : List AUP) (l r : AUP → Term)
    (h : Conv Γ ((qs.map AUP.result).foldr Ty.arr b) f g)
    (hc : ∀ q ∈ qs, Conv Γ q.result (l q) (r q)) :
    Conv Γ b (f.apps (qs.map l)) (g.apps (qs.map r)) := by
  induction qs generalizing f g with
  | nil => exact h
  | cons q qs ih =>
    change Conv Γ (.arr q.result ((qs.map AUP.result).foldr Ty.arr b)) f g at h
    have he := hc q List.mem_cons_self
    have h' := (h.appLeft he.typed.1).trans (Conv.appRight h.typed.2 he)
    change Conv Γ b ((Term.app f (l q)).apps (qs.map l)) ((Term.app g (r q)).apps (qs.map r))
    exact ih h' (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))

theorem Term.shift_renameFree (t : Term) (f : Symbol → Symbol) (k : Nat) :
    (t.renameFree f).shift k = (t.shift k).renameFree f := by
  induction t generalizing k <;> simp [Term.shift,Term.renameFree, *]

theorem etaExpand_renameFree (a : Ty) (t : Term) (f : Symbol → Symbol) :
    (etaExpand a t).renameFree f = etaExpand a (t.renameFree f) := by
  induction a generalizing t with
  | base b => rfl
  | arr a b iha ihb =>
    simp only [etaExpand,Term.renameFree,ihb,iha,Term.shift_renameFree]

/-- The witness closed over the first vector can be applied to a
permuted vector. The result is precisely the free-variable renaming
of the corresponding input term. -/
theorem close_apply_eta_renamed (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) (f : Symbol → Symbol)
    (hTy : ∀ w, (f w).ty = w.ty) (fixed : ∀ w, w ∉ vs → f w = w) :
    Conv [] a ((close vs t).apps (vs.map fun v => etaExpand (f v).ty (.free (f v))))
      (t.renameFree f) := by
  let σ : Substitution := fun v => .free (f v)
  have hσ : ∀ v, (σ v).typeOf [] = some v.ty := fun v => congrArg some (hTy v)
  have c := (close_apply_eta vs t a ht).substFree σ hσ
  have e : (close vs t).substFree σ = close vs t := by
    rw [← Term.renameFree_subst f]
    calc
      _ = (close vs t).renameFree id := by
        apply renameFree_agrees
        intro v hv
        exact fixed v ((freeOccurrences_close_iff vs t v).mp hv).2
      _ = _ := renameFree_id _
  have em : (vs.map fun v => etaExpand v.ty (.free v)).map (Term.substFree σ) =
      vs.map (fun v => etaExpand (f v).ty (.free (f v))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    change (etaExpand v.ty (.free v)).substFree (fun w => .free (f w)) =
      etaExpand (f v).ty (.free (f v))
    rw [← Term.renameFree_subst, etaExpand_renameFree, hTy]
    rfl
  rw [Term.substFree_apps,e,em] at c
  exact Term.renameFree_subst f t ▸ c


/-- A conversion at the removed generalizer extends pointwise to every
old-state symbol. Old unremoved AUPs use the same closed witness images;
old rigid symbols stay fixed by both the step and the new witness. -/
theorem Step.pointwise_of_selected {st st' : State} (h : Step st st') (side : Side)
    (q : AUP) (rhs : Term)
    (retain : ∀ r ∈ st.problems, r.generalizer ≠ q.generalizer → r ∈ st'.problems)
    (selected : Conv [] q.generalizer.ty
      (rhs.substFree (st'.witness side).apply) ((st.witness side).apply q.generalizer)) :
    ∀ v ∈ st.symbols, Conv [] v.ty
      ((FiniteSubstitution.apply [(q.generalizer,rhs)] v).substFree (st'.witness side).apply)
      ((st.witness side).apply v) := by
  intro v hv
  by_cases he : q.generalizer = v
  · subst v
    simpa [FiniteSubstitution.apply] using selected
  · have e : FiniteSubstitution.apply [(q.generalizer,rhs)] v = .free v := by
      simp [FiniteSubstitution.apply,he]
    rw [e]
    change Conv [] v.ty ((st'.witness side).apply v) ((st.witness side).apply v)
    by_cases ha : ∃ r ∈ st.problems, r.generalizer = v
    · obtain ⟨r,hr,e⟩ := ha
      subst v
      have hr' := retain r hr (Ne.symm he)
      rw [st'.witness_image side h.preservesWellFormed r hr',
          st.witness_image side h.sourceWellFormed r hr]
      rw [(h.sourceWellFormed.1 r hr).1]
      exact .refl (close_typeOf r.args (side.input r) r.result
        (side.input_typed r (h.sourceWellFormed.1 r hr)))
    · have no : ∀ r ∈ st.problems, r.generalizer ≠ v := fun r hr e => ha ⟨r,hr,e⟩
      rw [st.witness_fixes side v no,
          st'.witness_fixes side v (h.preservesRigid v hv no)]
      exact .refl rfl

private theorem opened_of_arg (st : State) (q : AUP) (v : Symbol)
    (hq : q ∈ st.problems) (hv : v ∈ q.args) : v ∈ st.opened :=
  List.mem_flatMap.mpr ⟨q,hq,hv⟩

private theorem pending_of_perm {st : State} {q : AUP} {rest : List AUP}
    (p : st.pending.Perm (q :: rest)) : q ∈ st.problems :=
  List.mem_append_left _ (p.mem_iff.mpr List.mem_cons_self)

private theorem store_of_perm {st : State} {q r : AUP} {rest : List AUP}
    (p : st.store.Perm (q :: r :: rest)) :
    q ∈ st.problems ∧ r ∈ st.problems :=
  ⟨List.mem_append_right _ (p.mem_iff.mpr List.mem_cons_self),
   List.mem_append_right _ (p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))⟩

private theorem rigid_head_fixed {st st' : State} (h : Step st st') (side : Side)
    (q : AUP) (hq : q ∈ st.problems) (head : Term) (rh : RigidHead q.args head) :
    head.substFree (st'.witness side).apply = head := by
  cases head with
  | const _ => rfl
  | free v => exact h.witness_fixes_oldOpened side v (opened_of_arg st q v hq rh)
  | bound _ | lam _ _ | app _ _ => exact False.elim rh

private theorem dec_input_side (side : Side) (q : AUP) (cs : List AUP)
    (head : Term) (ts ss : List Term)
    (l : q.left = head.apps ts) (r : q.right = head.apps ss)
    (child : DecChildren q ts ss cs) :
    side.input q = head.apps (cs.map side.input) := by
  cases side with
  | left => change q.left = head.apps (cs.map AUP.left); rw [child.lefts,l]
  | right => change q.right = head.apps (cs.map AUP.right); rw [child.rights,r]

/-- Dec's actual assigned function, instantiated with the successor's
shared witness, is convertible to the old closed input. -/
theorem dec_witness_selected (st : State) (q : AUP) (rest cs : List AUP)
    (head : Term) (ts ss : List Term) (b : String)
    (wf : st.wellFormed) (hp : st.pending.Perm (q :: rest))
    (ty : q.result = .base b) (rigid : RigidHead q.args head)
    (l : q.left = head.apps ts) (r : q.right = head.apps ss)
    (child : DecChildren q ts ss cs) (fr : st.fresh (cs.map AUP.generalizer))
    (sc : st.scoped) (side : Side) :
    let rhs := close q.args (head.apps (cs.map AUP.call))
    let st' : State := ⟨cs ++ rest,st.store,st.subst.comp [(q.generalizer,rhs)]⟩
    Conv [] q.generalizer.ty
      (rhs.substFree (st'.witness side).apply) ((st.witness side).apply q.generalizer) := by
  dsimp only
  let rhs := close q.args (head.apps (cs.map AUP.call))
  let st' : State := ⟨cs ++ rest,st.store,st.subst.comp [(q.generalizer,rhs)]⟩
  have step : Step st st' := .dec st q rest cs head ts ss b wf hp ty rigid l r child fr
  have hq := pending_of_perm hp
  have fw := step.preservesWellFormed
  have initialImage := st.witness_image side wf q hq
  change Conv [] q.generalizer.ty (rhs.substFree (st'.witness side).apply)
    ((st.witness side).apply q.generalizer)
  rw [initialImage, (wf.1 q hq).1]
  unfold rhs
  rw [step.witness_close sc side q.args _ (fun v hv => Or.inl (opened_of_arg st q v hq hv))]
  rw [Term.substFree_apps, List.map_map, rigid_head_fixed step side q hq head rigid]
  rw [dec_input_side side q cs head ts ss l r child]
  have hargtypes : (cs.map side.input).map (Term.typeOf []) = (cs.map AUP.result).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact side.input_typed c (child.typed c hc)
  have hinput : (head.apps (cs.map side.input)).typeOf [] = some q.result := by
    rw [← dec_input_side side q cs head ts ss l r child]
    exact side.input_typed q (wf.1 q hq)
  have hh := apps_head_type [] head _ _ q.result hargtypes hinput
  have hbody : Conv [] q.result
      (head.apps (cs.map fun c => c.call.substFree (st'.witness side).apply))
      (head.apps (cs.map side.input)) :=
    (Conv.refl hh).apps_children cs (fun c => c.call.substFree (st'.witness side).apply)
      side.input (fun c hc => st'.witness_instantiates side fw c
        (List.mem_append_left _ (List.mem_append_left _ hc)))
  exact hbody.close q.args

/-- Sol's actual assigned function, instantiated with the successor's
shared witness, is convertible to the old closed input. -/
theorem sol_witness_selected (st : State) (q : AUP) (rest : List AUP) (Y : Symbol)
    (b : String) (wf : st.wellFormed) (hp : st.pending.Perm (q :: rest))
    (ty : q.result = .base b) (cl : clash q) (fr : st.fresh [Y])
    (Yty : Y.ty = (solChild q Y).metaType) (sc : st.scoped) (side : Side) :
    let rhs := close q.args (solChild q Y).call
    let st' : State := ⟨rest,solChild q Y :: st.store,st.subst.comp [(q.generalizer,rhs)]⟩
    Conv [] q.generalizer.ty
      (rhs.substFree (st'.witness side).apply) ((st.witness side).apply q.generalizer) := by
  dsimp only
  let rhs := close q.args (solChild q Y).call
  let st' : State := ⟨rest,solChild q Y :: st.store,st.subst.comp [(q.generalizer,rhs)]⟩
  have step : Step st st' := .sol st q rest Y b wf hp ty cl fr Yty
  have hq := pending_of_perm hp
  have fw := step.preservesWellFormed
  change Conv [] q.generalizer.ty (rhs.substFree (st'.witness side).apply)
    ((st.witness side).apply q.generalizer)
  rw [st.witness_image side wf q hq,(wf.1 q hq).1]
  unfold rhs
  rw [step.witness_close sc side q.args _ (fun v hv => Or.inl (opened_of_arg st q v hq hv))]
  have hc := st'.witness_instantiates side fw (solChild q Y)
    (List.mem_append_right _ List.mem_cons_self)
  have e : side.input (solChild q Y) = side.input q := by cases side <;> rfl
  rw [e] at hc
  exact hc.close q.args


/-- Abs's assignment closes over the common fresh opened binder. The
successor witness reconstructs that body, and closing it again gives exactly
the original abstraction rather than a renamed or captured body. -/
theorem abs_witness_selected (st : State) (q : AUP) (rest : List AUP)
    (a b : Ty) (t s : Term) (v X : Symbol)
    (wf : st.wellFormed) (hp : st.pending.Perm (q :: rest))
    (ty : q.result = .arr a b) (l : q.left = .lam a t) (r : q.right = .lam a s)
    (vty : v.ty = a) (fr : st.fresh [v,X]) (Xty : X.ty = (absChild q v X b t s).metaType)
    (sc : st.scoped) (side : Side) :
    let rhs := close (q.args ++ [v]) (absChild q v X b t s).call
    let st' : State := ⟨absChild q v X b t s :: rest,st.store,st.subst.comp [(q.generalizer,rhs)]⟩
    Conv [] q.generalizer.ty
      (rhs.substFree (st'.witness side).apply) ((st.witness side).apply q.generalizer) := by
  dsimp only
  let c := absChild q v X b t s
  let rhs := close (q.args ++ [v]) c.call
  let st' : State := ⟨c :: rest,st.store,st.subst.comp [(q.generalizer,rhs)]⟩
  have step : Step st st' := .abs st q rest a b t s v X wf hp ty l r vty fr Xty
  have hq := pending_of_perm hp
  have hc : c ∈ st'.problems := List.mem_append_left _ List.mem_cons_self
  have fw := step.preservesWellFormed
  have no : v ∉ q.variables := fun hv =>
    fr.2 v (by simp) (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ hv⟩))
  have track : ∀ w ∈ q.args ++ [v], w ∈ st.opened ∨ w ∈ st'.opened := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact .inl (opened_of_arg st q w hq h)
    · have e := List.mem_singleton.mp h
      subst w
      exact .inr (opened_of_arg st' c v hc (by simp [c,absChild]))
  change Conv [] q.generalizer.ty (rhs.substFree (st'.witness side).apply)
    ((st.witness side).apply q.generalizer)
  rw [st.witness_image side wf q hq,(wf.1 q hq).1]
  unfold rhs
  rw [step.witness_close sc side _ _ track]
  have inst := (st'.witness_instantiates side fw c hc).close (q.args ++ [v])
  have closeInput : close (q.args ++ [v]) (side.input c) = close q.args (side.input q) := by
    rw [close_append]
    cases side with
    | left =>
      change close q.args (close [v] (openAt v 0 t)) = close q.args q.left
      have hf : v ∉ t.freeOccurrences := fun he => no
        (List.mem_append_left _ (List.mem_append_right _
          (show v ∈ q.left.freeOccurrences from l.symm ▸ he)))
      rw [close_one_open v t hf,vty,l]
    | right =>
      change close q.args (close [v] (openAt v 0 s)) = close q.args q.right
      have hf : v ∉ s.freeOccurrences := fun he => no
        (List.mem_append_right _ (show v ∈ q.right.freeOccurrences from r.symm ▸ he))
      rw [close_one_open v s hf,vty,r]
  rw [closeInput,arrowVector_append] at inst
  change Conv [] (arrowVector q.args (Ty.arr v.ty b)) _ _ at inst
  rw [vty,← ty] at inst
  exact inst

private theorem mer_input_side (side : Side) (q r : AUP) (f : Symbol → Symbol)
    (mat : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f) :
    (side.input q).renameFree f = side.input r := by
  have h : q.left.renameFree f = r.left ∧ q.right.renameFree f = r.right := by
    simpa [Problem.left,Problem.right] using mat.termMatches
  cases side
  · exact h.1
  · exact h.2

/-- Mer uses one selected permutation for both sides. The surviving
generalizer's shared witness applied to the permuted arguments recovers
the removed generalizer's input. -/
theorem mer_witness_selected (st : State) (q r : AUP) (rest : List AUP)
    (f : Symbol → Symbol) (wf : st.wellFormed) (hp : st.store.Perm (q :: r :: rest))
    (mat : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (sc : st.scoped) (side : Side) :
    let rhs := close r.args (etaExpand q.result ((Term.free q.generalizer).apps
      (q.args.map fun v => etaExpand (f v).ty (.free (f v)))))
    let st' : State := ⟨st.pending,q :: rest,st.subst.comp [(r.generalizer,rhs)]⟩
    Conv [] r.generalizer.ty
      (rhs.substFree (st'.witness side).apply) ((st.witness side).apply r.generalizer) := by
  dsimp only
  let raw := (Term.free q.generalizer).apps (q.args.map fun v => etaExpand (f v).ty (.free (f v)))
  let rhs := close r.args (etaExpand q.result raw)
  let st' : State := ⟨st.pending,q :: rest,st.subst.comp [(r.generalizer,rhs)]⟩
  have step : Step st st' := .mer st q r rest f wf hp mat
  obtain ⟨hq,hr⟩ := store_of_perm hp
  have hq' : q ∈ st'.problems := List.mem_append_right _ List.mem_cons_self
  have fw := step.preservesWellFormed
  let σ := (st'.witness side).apply
  have hσ := st'.witness_typed side fw
  have hf : (Term.free q.generalizer).typeOf [] = some (arrowVector (q.args.map f) q.result) := by
    rw [arrowVector_map q.args q.result f mat.preservesType]
    exact congrArg some (wf.1 q hq).1
  have hraw : raw.typeOf [] = some q.result := by
    have e := ((Conv.refl hf).applyEtaSymbols (q.args.map f)).typed.1
    rw [List.map_map] at e
    exact e
  have c := (etaExpand_conv [] q.result raw hraw).substFree σ hσ
  have he : raw.substFree σ =
      (close q.args (side.input q)).apps (q.args.map fun v => etaExpand
        (f v).ty (.free (f v))) := by
    unfold raw
    rw [Term.substFree_apps, List.map_map]
    change (σ q.generalizer).apps _ = _
    rw [show σ q.generalizer = close q.args (side.input q) from st'.witness_image side fw q hq']
    congr 1
    apply List.map_congr_left
    intro v hv
    exact etaExpand_fixed σ (f v) (step.witness_fixes_oldOpened side (f v)
      (opened_of_arg st r (f v) hr (mat.mapsInto v hv)))
  rw [he] at c
  have inst := close_apply_eta_renamed q.args (side.input q) q.result
    (side.input_typed q (wf.1 q hq)) f mat.preservesType mat.fixesOutside
  rw [mer_input_side side q r f mat] at inst
  have cc := (c.trans inst).close r.args
  change Conv [] r.generalizer.ty (rhs.substFree σ) ((st.witness side).apply r.generalizer)
  rw [st.witness_image side wf r hr,(wf.1 r hr).1]
  unfold rhs
  rw [step.witness_close sc side r.args _ (fun v hv => Or.inl (opened_of_arg st r v hr hv))]
  rw [mer_results_equal q r f (wf.1 q hq) (wf.1 r hr) mat] at cc
  rw [mer_results_equal q r f (wf.1 q hq) (wf.1 r hr) mat]
  exact cc


/-- A step's actual singleton substitution composes with the successor
witness to give pointwise conversion to the predecessor witness, on every
symbol present in the predecessor state. -/
theorem Step.deltaTransport {st st' : State} (h : Step st st') (sc : st.scoped) (side : Side) :
    ∃ θ : FiniteSubstitution, st'.subst = st.subst.comp θ ∧
      (∀ v, (θ.apply v).typeOf [] = some v.ty) ∧
      ∀ v ∈ st.symbols, Conv [] v.ty
        ((θ.apply v).substFree (st'.witness side).apply)
        ((st.witness side).apply v) := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    let rhs := close q.args (head.apps (cs.map AUP.call))
    let step : Step st ⟨cs ++ rest,st.store,st.subst.comp [(q.generalizer,rhs)]⟩ :=
      .dec st q rest cs head ts ss b wf hp ty rigid l r child fr
    refine ⟨[(q.generalizer,rhs)], rfl,
      singleton_typed _ _ (dec_image_typed q cs head ts ss
        (wf.1 q (pending_of_perm hp)) l child), ?_⟩
    apply step.pointwise_of_selected side q rhs
    · intro u hu he
      rcases List.mem_append.mp hu with hc | hc
      · have hm := hp.mem_iff.mp hc
        rcases List.mem_cons.mp hm with e | e
        · exact False.elim (he (e ▸ rfl))
        · exact List.mem_append_left _ (List.mem_append_right _ e)
      · exact List.mem_append_right _ hc
    · exact dec_witness_selected st q rest cs head ts ss b wf hp ty rigid l r child fr sc side
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    let rhs := close (q.args ++ [v]) (absChild q v X b t s).call
    let step : Step st ⟨absChild q v X b t s :: rest,st.store,
      st.subst.comp [(q.generalizer,rhs)]⟩ :=
      .abs st q rest a b t s v X wf hp ty l r vty fr xty
    refine ⟨[(q.generalizer,rhs)], rfl,
      singleton_typed _ _ (abs_image_typed q v X a b t s (wf.1 q
        (pending_of_perm hp)) ty vty xty), ?_⟩
    apply step.pointwise_of_selected side q rhs
    · intro u hu he
      rcases List.mem_append.mp hu with hc | hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with e | e
        · exact False.elim (he (e ▸ rfl))
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ e)
      · exact List.mem_append_right _ hc
    · exact abs_witness_selected st q rest a b t s v X wf hp ty l r vty fr xty sc side
  | sol q rest Y b wf hp ty clash fr yty =>
    let rhs := close q.args (solChild q Y).call
    let step : Step st ⟨rest,solChild q Y :: st.store,st.subst.comp [(q.generalizer,rhs)]⟩ :=
      .sol st q rest Y b wf hp ty clash fr yty
    refine ⟨[(q.generalizer,rhs)],rfl,
      singleton_typed _ _ (sol_image_typed q Y (wf.1 q (pending_of_perm hp)) yty), ?_⟩
    apply step.pointwise_of_selected side q rhs
    · intro u hu he
      rcases List.mem_append.mp hu with hc | hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with e | e
        · exact False.elim (he (e ▸ rfl))
        · exact List.mem_append_left _ e
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
    · exact sol_witness_selected st q rest Y b wf hp ty clash fr yty sc side
  | mer q r rest f wf hp mat =>
    let rhs := close r.args (etaExpand q.result ((Term.free q.generalizer).apps
      (q.args.map fun v => etaExpand (f v).ty (.free (f v)))))
    let step : Step st ⟨st.pending,q :: rest,st.subst.comp [(r.generalizer,rhs)]⟩ :=
      .mer st q r rest f wf hp mat
    have ⟨hq,hr⟩ := store_of_perm hp
    refine ⟨[(r.generalizer,rhs)],rfl,
      singleton_typed _ _ (mer_image_typed q r f (wf.1 q hq) (wf.1 r hr) mat), ?_⟩
    apply step.pointwise_of_selected side r rhs
    · intro u hu he
      rcases List.mem_append.mp hu with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with e | e
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl e))
        · rcases List.mem_cons.mp e with er | er
          · exact False.elim (he (er ▸ rfl))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ er)
    · exact mer_witness_selected st q r rest f wf hp mat sc side

/-- A conversion between well-typed closed terms remains valid in an
arbitrary binder context. This derives weakening from the shift proof,
rather than postulating that conversion is context-independent. -/
theorem Conv.weakenClosed {a : Ty} {t u : Term} (h : Conv [] a t u) (Γ : Context) :
    Conv Γ a t u := by
  induction Γ with
  | nil => exact h
  | cons b Γ ih =>
    have e := ih.shift [] Γ b rfl
    have et := t.shift_of_typed [] a 0 h.typed.1 (Nat.zero_le _)
    have eu := u.shift_of_typed [] a 0 h.typed.2 (Nat.zero_le _)
    change Conv (b :: Γ) a (t.shift 0) (u.shift 0) at e
    rw [et,eu] at e
    exact e

/-- Pointwise typed conversion of closed substitution images on the free
occurrences of a term suffices to transport substitution across the
entire term. -/
theorem Term.substFree_convOn (t : Term) (Γ : Context) (a : Ty)
    (ht : t.typeOf Γ = some a) (σ τ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (hτ : ∀ v, (τ v).typeOf [] = some v.ty)
    (h : ∀ v ∈ t.freeOccurrences, Conv [] v.ty (σ v) (τ v)) :
    Conv Γ a (t.substFree σ) (t.substFree τ) := by
  induction t generalizing Γ a with
  | bound i | const i => exact .refl ht
  | free v =>
    have e : v.ty = a := Option.some.inj ht
    subst a
    exact (h v (by simp [Term.freeOccurrences])).weakenClosed Γ
  | lam b t ih =>
    obtain ⟨c,hc,rfl⟩ := (Term.typeOf_lam_iff Γ b a t).mp ht
    simp only [Term.substFree,Substitution.lift_closed σ hσ,Substitution.lift_closed τ hτ]
    exact (ih (b :: Γ) c hc h).lam
  | app f x ihf ihx =>
    obtain ⟨b,hf,hx⟩ := (Term.typeOf_app_iff Γ f x a).mp ht
    have cf := ihf Γ (.arr b a) hf (fun v hv => h v (List.mem_append_left _ hv))
    have cx := ihx Γ b hx (fun v hv => h v (List.mem_append_right _ hv))
    exact (cf.appLeft cx.typed.1).trans (Conv.appRight cf.typed.2 cx)

theorem State.subst_occurrences (st : State) (v : Symbol) (hv : v ∈ st.symbols) :
    ∀ w ∈ (st.subst.apply v).freeOccurrences, w ∈ st.symbols := by
  intro w hw
  unfold FiniteSubstitution.apply at hw
  cases e : st.subst.find? (fun q => decide (q.1 = v)) with
  | none =>
    rw [e] at hw
    have e' : w = v := by simpa [Term.freeOccurrences] using hw
    exact e' ▸ hv
  | some q =>
    rw [e] at hw
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨q,List.mem_of_find?_eq_some e,List.mem_cons_of_mem _ hw⟩

/-- One-step soundness of the accumulated witness on any old symbol.
This is derived from the actual finite substitution composition and
pointwise rule conversions, not existential independent witnesses. -/
theorem Step.witnessTransport {st st' : State} (h : Step st st') (sc : st.scoped)
    (side : Side) (v : Symbol) (hv : v ∈ st.symbols) :
    Conv [] v.ty ((st'.subst.apply v).substFree (st'.witness side).apply)
      ((st.subst.apply v).substFree (st.witness side).apply) := by
  obtain ⟨θ,he,hθ,hpoint⟩ := h.deltaTransport sc side
  rw [he,FiniteSubstitution.comp_apply]
  change Conv [] v.ty (((st.subst.apply v).substFree θ.apply).substFree (st'.witness side).apply) _
  rw [← Term.substFree_comp]
  apply Term.substFree_convOn _ [] _
    (h.sourceWellFormed.2.2.2.1 v)
  · intro w
    exact ((θ.apply w).typeOf_substFree [] (st'.witness side).apply
      (st'.witness_typed side h.preservesWellFormed)).trans (hθ w)
  · exact st.witness_typed side h.sourceWellFormed
  · intro w hw
    exact hpoint w (st.subst_occurrences v hv w hw)


/-- A generalized symbol stays tracked either as a current AUP's
generalizer or as a key in the accumulated substitution. This is the
domain needed for transporting the initial generalizer all the way
through a rewrite sequence. -/
@[expose] def State.tracked (st : State) (v : Symbol) : Prop :=
  v ∈ st.subst.map Prod.fst ∨ ∃ q ∈ st.problems, q.generalizer = v

theorem State.tracked_symbol (st : State) (v : Symbol) (h : st.tracked v) :
    v ∈ st.symbols := by
  rcases h with h | ⟨q,hq,e⟩
  · obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p,hp,he ▸ List.mem_cons_self⟩
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨q,hq,e ▸ List.mem_cons_self⟩

theorem FiniteSubstitution.comp_keys (σ τ : FiniteSubstitution) :
    (σ.comp τ).map Prod.fst = σ.map Prod.fst ++ τ.map Prod.fst := by
  simp [FiniteSubstitution.comp,List.map_append,List.map_map,Function.comp_def]

private theorem old_key_retained (σ : FiniteSubstitution) (v X : Symbol) (t : Term)
    (h : v ∈ σ.map Prod.fst) :
    v ∈ (σ.comp [(X,t)]).map Prod.fst := by
  rw [FiniteSubstitution.comp_keys]
  exact List.mem_append_left _ h

private theorem new_key_retained (σ : FiniteSubstitution) (X : Symbol) (t : Term) :
    X ∈ (σ.comp [(X,t)]).map Prod.fst := by
  rw [FiniteSubstitution.comp_keys]
  exact List.mem_append_right _ List.mem_cons_self

theorem Step.preservesTracked {st st' : State} (h : Step st st') (v : Symbol)
    (hv : st.tracked v) : st'.tracked v := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    rcases hv with hv | ⟨u,hu,e⟩
    · exact .inl (old_key_retained _ _ _ _ hv)
    · rcases List.mem_append.mp hu with hc | hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with he | he
        · subst u
          exact Or.inl (e ▸ new_key_retained _ q.generalizer _)
        · exact .inr ⟨u,List.mem_append_left _ (List.mem_append_right _ he),e⟩
      · exact .inr ⟨u,List.mem_append_right _ hc,e⟩
  | abs q rest a b t s w X wf hp ty l r vty fr xty =>
    rcases hv with hv | ⟨u,hu,e⟩
    · exact .inl (old_key_retained _ _ _ _ hv)
    · rcases List.mem_append.mp hu with hc | hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with he | he
        · subst u
          exact Or.inl (e ▸ new_key_retained _ q.generalizer _)
        · exact .inr ⟨u,List.mem_append_left _ (List.mem_cons_of_mem _ he),e⟩
      · exact .inr ⟨u,List.mem_append_right _ hc,e⟩
  | sol q rest Y b wf hp ty clash fr yty =>
    rcases hv with hv | ⟨u,hu,e⟩
    · exact .inl (old_key_retained _ _ _ _ hv)
    · rcases List.mem_append.mp hu with hc | hc
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with he | he
        · subst u
          exact Or.inl (e ▸ new_key_retained _ q.generalizer _)
        · exact .inr ⟨u,List.mem_append_left _ he,e⟩
      · exact .inr ⟨u,List.mem_append_right _ (List.mem_cons_of_mem _ hc),e⟩
  | mer q r rest f wf hp mat =>
    rcases hv with hv | ⟨u,hu,e⟩
    · exact .inl (old_key_retained _ _ _ _ hv)
    · rcases List.mem_append.mp hu with hc | hc
      · exact .inr ⟨u,List.mem_append_left _ hc,e⟩
      · rcases List.mem_cons.mp (hp.mem_iff.mp hc) with he | he
        · exact .inr ⟨u,List.mem_append_right _ (List.mem_cons.mpr (Or.inl he)),e⟩
        · rcases List.mem_cons.mp he with er | er
          · subst u
            exact Or.inl (e ▸ new_key_retained _ r.generalizer _)
          · exact .inr ⟨u,List.mem_append_right _ (List.mem_cons_of_mem _ er),e⟩

theorem Steps.preservesWellFormed {s u : State} {n : Nat} (h : Steps s n u)
    (wf : s.wellFormed) : u.wellFormed := by
  induction h with
  | refl _ => exact wf
  | cons h _ ih => exact ih h.preservesWellFormed

/-- Whole-sequence transport, preserving the single common witness for
each side throughout the actual sequence. -/
theorem Steps.witnessTransport {s u : State} {n : Nat} (h : Steps s n u)
    (wf : s.wellFormed) (sc : s.scoped) (side : Side) (v : Symbol) (hv : s.tracked v) :
    Conv [] v.ty ((u.subst.apply v).substFree (u.witness side).apply)
      ((s.subst.apply v).substFree (s.witness side).apply) := by
  induction h with
  | refl s =>
    exact .refl (((s.subst.apply v).typeOf_substFree [] (s.witness side).apply
      (s.witness_typed side wf)).trans (wf.2.2.2.1 v))
  | cons h _ ih =>
    exact (ih h.preservesWellFormed (h.preservesScoped sc) (h.preservesTracked v hv)).trans
      (h.witnessTransport sc side v (State.tracked_symbol _ _ hv))

/-- The initial closed-input anti-unification problem with an empty opened argument vector. -/
@[expose] def initialAUP (X : Symbol) (a : Ty) (t s : Term) : AUP :=
  ⟨X,[],t,s,a⟩

/-- Fresh one-equation initial state with no stored AUPs or accumulated bindings. -/
@[expose] def initialState (X : Symbol) (a : Ty) (t s : Term) : State :=
  ⟨[initialAUP X a t s],[],[]⟩

theorem initialState_wellFormed (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences) :
    (initialState X a t s).wellFormed := by
  unfold initialState State.wellFormed State.problems
  simp only [List.append_nil,List.mem_singleton]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q hq
    subst q
    exact ⟨Xty,List.nodup_nil,ht,hs⟩
  · simp
  · intro q hq r hr
    subst q
    subst r
    simp [initialAUP,AUP.variables,ft,fs]
  · intro v
    rfl
  · simp

/-- Theorem 2(b): the actual raw substitution computed by any finite rule
sequence from the initial state generalizes both supplied terms, via the
same final-state substitution construction. This is the semantic instance
claim modulo typed βη conversion. The remaining normal-pattern claim
of Theorem 2(a) is separate. -/
theorem theorem_two_instances (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences)
    (final : State) (n : Nat) (h : Steps (initialState X a t s) n final) :
    Generalizes a (final.subst.apply X) t ∧ Generalizes a (final.subst.apply X) s := by
  let init := initialState X a t s
  let q := initialAUP X a t s
  have wf := initialState_wellFormed X a t s Xty ht hs ft fs
  have sc : init.scoped := initial_scoped q rfl
  have hq : q ∈ init.problems := List.mem_cons_self
  have hv : init.tracked X := Or.inr ⟨q,hq,rfl⟩
  have wff := h.preservesWellFormed wf
  have all (side : Side) : Generalizes a (final.subst.apply X) (side.input q) := by
    refine ⟨final.witness side,final.witness_typed side wff,?_⟩
    have cv := h.witnessTransport wf sc side X hv
    change Conv [] X.ty ((final.subst.apply X).substFree (final.witness side).apply)
      ((init.witness side).apply X) at cv
    rw [show (init.witness side).apply X = close q.args (side.input q) from
          init.witness_image side wf q hq, Xty] at cv
    exact cv
  exact ⟨all .left,all .right⟩

end Papers.higher_order_pattern_anti_unification
