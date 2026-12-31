module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), §4 Theorem 2
local substitution witnesses. https://doi.org/10.1007/s10817-016-9383-3
(CC BY 4.0). Independent foundational instantiation lemmas.
-/

public import Papers.higher_order_pattern_anti_unification.Closure
public import Papers.higher_order_pattern_anti_unification.Substitution
public import Papers.higher_order_pattern_anti_unification.Rules

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Opening a binder with a free variable is the special case of the
general capture-safe bound substitution. -/
theorem openAt_substBound (v : Symbol) (k : Nat) (t : Term) :
    openAt v k t = t.substBound k (.free v) := by
  induction t generalizing k with
  | bound i | free i | const i => rfl
  | lam a b ih => simp [openAt, Term.substBound, Term.shift, ih]
  | app f x ihf ihx => simp [openAt, Term.substBound, ihf, ihx]

/-- Abstraction of a typed free symbol into a new binder preserves types. -/
theorem abstract_typeOf (v : Symbol) (pre post : Context) (t : Term) :
    (abstractFree v pre.length t).typeOf (pre ++ v.ty :: post) =
      t.typeOf (pre ++ post) := by
  induction t generalizing pre with
  | bound i => exact (Term.bound i).typeOf_shift pre post v.ty
  | free w =>
    by_cases h : v = w
    · subst w
      simp only [abstractFree, ite_true, Term.typeOf]
      rw [List.getElem?_append_right (by omega)]
      simp
    · simp [abstractFree, Term.typeOf, h]
  | const c => rfl
  | lam a b ih =>
    simp only [abstractFree, Term.typeOf]
    change Option.map (Ty.arr a)
      ((abstractFree v (a :: pre).length b).typeOf ((a :: pre) ++ v.ty :: post)) =
      Option.map (Ty.arr a) (b.typeOf ((a :: pre) ++ post))
    rw [ih (a :: pre)]
  | app f x ihf ihx => simp only [abstractFree, Term.typeOf, ihf pre, ihx pre]

/-- Fold the argument symbols' types into a curried arrow type ending in the supplied result. -/
@[expose] def arrowVector (vs : List Symbol) (a : Ty) : Ty :=
  vs.foldr (fun v b => .arr v.ty b) a

theorem close_typeOf (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) : (close vs t).typeOf [] = some (arrowVector vs a) := by
  induction vs with
  | nil => exact ht
  | cons v vs ih =>
    change Option.map (Ty.arr v.ty) ((abstractFree v 0 (close vs t)).typeOf [v.ty]) =
      some (.arr v.ty (arrowVector vs a))
    rw [show (abstractFree v 0 (close vs t)).typeOf [v.ty] = (close vs t).typeOf []
      from abstract_typeOf v [] [] (close vs t), ih]
    rfl

theorem Conv.lam {Γ : Context} {a b : Ty} {t u : Term}
    (h : Conv (a :: Γ) b t u) : Conv Γ (.arr a b) (.lam a t) (.lam a u) := by
  induction h with
  | step ht _ h => exact .ofStep (.lam h) (by simp [Term.typeOf, ht])
  | refl ht => exact .refl (by simp [Term.typeOf, ht])
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Conv.appLeft {Γ : Context} {a b : Ty} {f g x : Term}
    (h : Conv Γ (.arr a b) f g) (hx : x.typeOf Γ = some a) :
    Conv Γ b (.app f x) (.app g x) := by
  induction h with
  | step hf _ h => exact .ofStep (.left h) ((Term.typeOf_app_iff Γ _ _ _).mpr ⟨a,hf,hx⟩)
  | refl hf => exact .refl ((Term.typeOf_app_iff Γ _ _ _).mpr ⟨a,hf,hx⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Conv.appRight {Γ : Context} {a b : Ty} {f x y : Term}
    (hf : f.typeOf Γ = some (.arr a b)) (h : Conv Γ a x y) :
    Conv Γ b (.app f x) (.app f y) := by
  induction h with
  | step hx _ h => exact .ofStep (.right h) ((Term.typeOf_app_iff Γ _ _ _).mpr ⟨a,hf,hx⟩)
  | refl hx => exact .refl ((Term.typeOf_app_iff Γ _ _ _).mpr ⟨a,hf,hx⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Constructive η expansion preserves type and is βη-convertible to
the input; no normalization oracle is needed for this direction. -/
theorem etaExpand_conv (Γ : Context) (a : Ty) (t : Term)
    (ht : t.typeOf Γ = some a) : Conv Γ a (etaExpand a t) t := by
  induction a generalizing Γ t with
  | base b => exact .refl ht
  | arr a b iha ihb =>
    have harg : Conv (a :: Γ) a (etaExpand a (.bound 0)) (.bound 0) := iha _ _ rfl
    have hf : (t.shift 0).typeOf (a :: Γ) = some (.arr a b) :=
      (t.typeOf_shift [] Γ a).trans ht
    have hApp : Conv (a :: Γ) b (.app (t.shift 0) (etaExpand a (.bound 0)))
        (.app (t.shift 0) (.bound 0)) := Conv.appRight hf harg
    have hBody := ihb (a :: Γ) (.app (t.shift 0) (etaExpand a (.bound 0))) hApp.typed.1
    have hLam := Conv.lam (hBody.trans hApp)
    exact hLam.trans (.ofStep (.eta a t) hLam.typed.2)

/-- Applying the same argument vector of free symbols to convertible
functions preserves conversion. -/
theorem Conv.applySymbols {Γ : Context} {a : Ty} {t u : Term}
    (vs : List Symbol) (h : Conv Γ (arrowVector vs a) t u) :
    Conv Γ a (t.apps (vs.map Term.free)) (u.apps (vs.map Term.free)) := by
  induction vs generalizing t u with
  | nil => exact h
  | cons v vs ih =>
    change Conv Γ (.arr v.ty (arrowVector vs a)) t u at h
    change Conv Γ a ((.app t (.free v) : Term).apps (vs.map Term.free))
      ((.app u (.free v) : Term).apps (vs.map Term.free))
    exact ih (h.appLeft rfl)

/-- Closing then applying the same ordered free arguments recovers the
original term modulo typed beta conversion. This works without assuming
the desired instance law as a premise. -/
theorem close_apply (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) :
    Conv [] a ((close vs t).apps (vs.map Term.free)) t := by
  induction vs with
  | nil => exact .refl ht
  | cons v vs ih =>
    let body := abstractFree v 0 (close vs t)
    have e : body.substBound 0 (.free v) = close vs t := by
      rw [← openAt_substBound v 0 body]
      exact open_abstract v 0 (close vs t)
    have hc : (close (v :: vs) t).typeOf [] =
        some (.arr v.ty (arrowVector vs a)) := close_typeOf (v :: vs) t a ht
    have hβ : BetaEtaStep (.app (close (v :: vs) t) (.free v)) (close vs t) := by
      rw [← e]
      exact .beta v.ty body (.free v)
    have h : Conv [] (arrowVector vs a) (.app (close (v :: vs) t) (.free v)) (close vs t) :=
      .ofStep hβ ((Term.typeOf_app_iff [] _ _ _).mpr ⟨v.ty,hc,rfl⟩)
    change Conv [] a
      ((Term.app (close (v :: vs) t) (.free v)).apps (vs.map Term.free)) t
    exact (h.applySymbols vs).trans ih


/-- Replace each η-expanded argument with its original free symbol,
while also transporting conversion of the function. -/
theorem Conv.applyEtaSymbols {Γ : Context} {a : Ty} {t u : Term}
    (vs : List Symbol) (h : Conv Γ (arrowVector vs a) t u) :
    Conv Γ a (t.apps (vs.map fun v => etaExpand v.ty (.free v))) (u.apps (vs.map Term.free)) := by
  induction vs generalizing t u with
  | nil => exact h
  | cons v vs ih =>
    change Conv Γ (.arr v.ty (arrowVector vs a)) t u at h
    let arg := etaExpand v.ty (.free v)
    have harg : Conv Γ v.ty arg (.free v) := etaExpand_conv Γ _ _ rfl
    have hh := (h.appLeft harg.typed.1).trans (Conv.appRight h.typed.2 harg)
    change Conv Γ a ((Term.app t arg).apps (vs.map fun v => etaExpand v.ty (.free v)))
      ((Term.app u (.free v)).apps (vs.map Term.free))
    exact ih hh

theorem close_apply_eta (vs : List Symbol) (t : Term) (a : Ty)
    (ht : t.typeOf [] = some a) :
    Conv [] a ((close vs t).apps (vs.map fun v => etaExpand v.ty (.free v))) t :=
  ((Conv.refl (close_typeOf vs t a ht)).applyEtaSymbols vs).trans (close_apply vs t a ht)

theorem Term.shift_freeOccurrences (t : Term) (k : Nat) :
    (t.shift k).freeOccurrences = t.freeOccurrences := by
  induction t generalizing k <;> simp [Term.shift, Term.freeOccurrences, *]

theorem etaExpand_freeOccurrences (a : Ty) (t : Term) :
    (etaExpand a t).freeOccurrences = t.freeOccurrences := by
  induction a generalizing t with
  | base b => rfl
  | arr a b iha ihb =>
    simp only [etaExpand, Term.freeOccurrences, ihb, Term.shift_freeOccurrences,
      iha, List.append_nil]

theorem Term.substFree_agrees (t : Term) (σ τ : Substitution)
    (h : ∀ v ∈ t.freeOccurrences, σ v = τ v) :
    t.substFree σ = t.substFree τ := by
  induction t generalizing σ τ with
  | bound i | const i => rfl
  | free v => exact h v (by simp [Term.freeOccurrences])
  | lam a b ih =>
    simp only [Term.substFree]
    congr 1
    apply ih
    intro v hv
    exact congrArg (Term.shift 0 ·) (h v hv)
  | app f x ihf ihx =>
    simp only [Term.substFree]
    rw [ihf _ _ (fun v hv => h v (List.mem_append_left _ hv)),
        ihx _ _ (fun v hv => h v (List.mem_append_right _ hv))]

theorem etaExpand_fixed (σ : Substitution) (v : Symbol) (h : σ v = .free v) :
    (etaExpand v.ty (.free v)).substFree σ = etaExpand v.ty (.free v) := by
  calc
    _ = (etaExpand v.ty (.free v)).substFree Term.free := by
      apply Term.substFree_agrees
      intro w hw
      rw [etaExpand_freeOccurrences] at hw
      have e : w = v := by simpa [Term.freeOccurrences] using hw
      subst w
      exact h
    _ = _ := Term.substFree_id _


theorem Term.substFree_apps (t : Term) (xs : List Term) (σ : Substitution) :
    (t.apps xs).substFree σ = (t.substFree σ).apps (xs.map (Term.substFree σ)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change ((Term.app t x).apps xs).substFree σ =
      (Term.app (t.substFree σ) (x.substFree σ)).apps (xs.map (Term.substFree σ))
    exact ih _

/-- The raw generalized call has the result type fixed by the AUP's
generalization symbol and its ordered input types. -/
theorem AUP.rawCall_typed (q : AUP) (h : q.generalizer.ty = q.metaType) :
    ((Term.free q.generalizer).apps (q.args.map fun v => etaExpand v.ty (.free v))).typeOf [] =
      some q.result := by
  have ht : (Term.free q.generalizer).typeOf [] = some (arrowVector q.args q.result) := by
    exact congrArg some h
  exact ((Conv.refl ht).applyEtaSymbols q.args).typed.1

theorem AUP.call_typed (q : AUP) (h : q.generalizer.ty = q.metaType) :
    q.call.typeOf [] = some q.result :=
  (etaExpand_conv [] q.result _ (q.rawCall_typed h)).typed.1

/-- The generic instantiation operation used by the store's two witness
substitutions: a simultaneous well-typed substitution maps this AUP's
generalization variable to its closed input term and fixes the AUP arguments.
The resulting call converts to the input term, not just one of its examples. -/
theorem AUP.instantiate (q : AUP) (t : Term) (σ : Substitution)
    (hq : q.generalizer.ty = q.metaType)
    (ht : t.typeOf [] = some q.result)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (image : σ q.generalizer = close q.args t)
    (fix : ∀ v ∈ q.args, σ v = .free v) :
    Conv [] q.result (q.call.substFree σ) t := by
  have c := (etaExpand_conv [] q.result _ (q.rawCall_typed hq)).substFree σ hσ
  have e : (q.args.map fun v => etaExpand v.ty (.free v)).map (Term.substFree σ) =
      q.args.map (fun v => etaExpand v.ty (.free v)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact etaExpand_fixed σ v (fix v hv)
  rw [Term.substFree_apps, e] at c
  change Conv [] q.result (q.call.substFree σ)
    ((σ q.generalizer).apps (q.args.map fun v => etaExpand v.ty (.free v))) at c
  rw [image] at c
  exact c.trans (close_apply_eta q.args t q.result ht)


/-- A single side selects the substitutions for all pending/solved AUPs
simultaneously. -/
inductive Side where
  | left | right
  deriving DecidableEq

/-- Select the left or right input of an AUP. -/
@[expose] def Side.input (side : Side) (q : AUP) : Term :=
  match side with
  | .left => q.left
  | .right => q.right

theorem Side.input_typed (side : Side) (q : AUP) (h : q.wellFormed) :
    (side.input q).typeOf [] = some q.result := by
  cases side
  · exact h.2.2.1.hasType
  · exact h.2.2.2.hasType

/-- Instantiate every active generalization variable with the closed input on the selected side. -/
@[expose] def State.witness (st : State) (side : Side) : FiniteSubstitution :=
  st.problems.map fun q => (q.generalizer, close q.args (side.input q))

theorem AUP.unique_generalizer (qs : List AUP) (h : (qs.map AUP.generalizer).Nodup)
    (q r : AUP) (hq : q ∈ qs) (hr : r ∈ qs) (e : q.generalizer = r.generalizer) :
    q = r := by
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      rcases List.mem_cons.mp hr with hr | hr
      · exact hr.symm
      · exact False.elim (hn (List.mem_map.mpr ⟨r,hr,e.symm⟩))
    · rcases List.mem_cons.mp hr with hr | hr
      · subst r
        exact False.elim (hn (List.mem_map.mpr ⟨q,hq,e⟩))
      · exact ih hnd hq hr

/-- The witnesses are finite substitutions; every image has the type of
its generalized variable. -/
theorem State.witness_typed (st : State) (side : Side) (h : st.wellFormed) :
    ∀ v, ((st.witness side).apply v).typeOf [] = some v.ty := by
  intro v
  unfold State.witness FiniteSubstitution.apply
  rw [List.find?_map]
  change ((((st.problems.find? fun q => decide (q.generalizer = v)).map
      (fun q => (q.generalizer, close q.args (side.input q)))).map Prod.snd).getD
        (.free v)).typeOf [] = some v.ty
  cases e : st.problems.find? (fun q => decide (q.generalizer = v)) with
  | none => rfl
  | some q =>
    have hm := List.mem_of_find?_eq_some e
    have he : q.generalizer = v := of_decide_eq_true (List.find?_some
      (p := fun q : AUP => decide (q.generalizer = v)) e)
    have wf := h.1 q hm
    change (close q.args (side.input q)).typeOf [] = some v.ty
    rw [← he, wf.1]
    exact close_typeOf q.args (side.input q) q.result (side.input_typed q wf)

theorem State.witness_image (st : State) (side : Side) (h : st.wellFormed)
    (q : AUP) (hq : q ∈ st.problems) :
    (st.witness side).apply q.generalizer = close q.args (side.input q) := by
  unfold State.witness FiniteSubstitution.apply
  rw [List.find?_map]
  change (((st.problems.find? fun p => decide (p.generalizer = q.generalizer)).map
      (fun r => (r.generalizer, close r.args (side.input r)))).map Prod.snd).getD
        (.free q.generalizer) = _
  cases e : st.problems.find? (fun p => decide (p.generalizer = q.generalizer)) with
  | none =>
    exact False.elim (List.find?_eq_none.mp e q hq (by simp))
  | some r =>
    have hr := List.mem_of_find?_eq_some e
    have he : r.generalizer = q.generalizer :=
      of_decide_eq_true (List.find?_some (p := fun p : AUP => decide
        (p.generalizer = q.generalizer)) e)
    have eq := AUP.unique_generalizer st.problems h.2.1 r q hr hq he
    subst r
    rfl

theorem State.witness_fixes (st : State) (side : Side) (v : Symbol)
    (h : ∀ q ∈ st.problems, q.generalizer ≠ v) :
    (st.witness side).apply v = .free v := by
  unfold State.witness FiniteSubstitution.apply
  rw [List.find?_map]
  have e : st.problems.find? (fun q => decide (q.generalizer = v)) = none :=
    List.find?_eq_none.mpr (fun q hq he => h q hq (of_decide_eq_true he))
  change (((st.problems.find? fun q => decide (q.generalizer = v)).map
    (fun q => (q.generalizer, close q.args (side.input q)))).map Prod.snd).getD (.free v) = _
  rw [e]
  rfl

/-- Both concrete shared store witnesses really instantiate every current
AUP call. This is the local witness construction, not yet the inductive
soundness theorem for an entire transformation sequence. -/
theorem State.witness_instantiates (st : State) (side : Side) (h : st.wellFormed)
    (q : AUP) (hq : q ∈ st.problems) :
    Conv [] q.result (q.call.substFree (st.witness side).apply) (side.input q) := by
  have wf := h.1 q hq
  apply AUP.instantiate q (side.input q) (st.witness side).apply wf.1
    (side.input_typed q wf) (st.witness_typed side h) (st.witness_image side h q hq)
  intro v hv
  apply st.witness_fixes side v
  intro r hr e
  exact h.2.2.1 r hr q hq (e ▸ List.mem_append_left _ (List.mem_append_left _ hv))

end Papers.higher_order_pattern_anti_unification
