module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), §2.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent de Bruijn implementation of capture-avoiding substitutions.
-/

public import Papers.higher_order_pattern_anti_unification.Syntax

public section

namespace Papers.higher_order_pattern_anti_unification

private theorem lookup_insert_shift (pre post : Context) (a : Ty) (i : Nat) :
    (pre ++ a :: post)[if i < pre.length then i else i + 1]? = (pre ++ post)[i]? := by
  by_cases h : i < pre.length
  · rw [ite_eq_left h, List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
    have e : i + 1 - pre.length = (i - pre.length) + 1 := by omega
    rw [e, List.getElem?_cons_succ]

/-- Shifting at an inserted binder preserves the computed type, including
failure on an ill-typed input. -/
theorem Term.typeOf_shift (t : Term) (pre post : Context) (a : Ty) :
    (t.shift pre.length).typeOf (pre ++ a :: post) =
      t.typeOf (pre ++ post) := by
  induction t generalizing pre with
  | bound i => exact lookup_insert_shift pre post a i
  | free v | const v => rfl
  | lam b t ih =>
    simp only [Term.shift, Term.typeOf]
    rw [show (b :: (pre ++ a :: post)) = (b :: pre) ++ a :: post from rfl,
      show (b :: (pre ++ post)) = (b :: pre) ++ post from rfl]
    rw [← List.length_cons, ih (b :: pre)]
  | app f x ihf ihx =>
    simp only [Term.shift, Term.typeOf, ihf pre, ihx pre]

/-- Substitute u for the binder at index k, removing that binder. Under a
lambda, the substituting term is shifted at zero to avoid capture. -/
@[expose] def Term.substBound (t : Term) (k : Nat) (u : Term) : Term := match t with
  | .bound i => if i < k then .bound i else if i = k then u else .bound (i - 1)
  | .free v => .free v
  | .const c => .const c
  | .lam a t => .lam a (t.substBound (k + 1) (u.shift 0))
  | .app f x => .app (f.substBound k u) (x.substBound k u)

/-- Substitution typing at an arbitrary binder depth, rather than only at
closed terms. A well-typed substituent preserves the entire type computation. -/
theorem Term.typeOf_substBound (t u : Term) (pre post : Context) (a : Ty)
    (hu : u.typeOf (pre ++ post) = some a) :
    (t.substBound pre.length u).typeOf (pre ++ post) =
      t.typeOf (pre ++ a :: post) := by
  induction t generalizing pre u with
  | bound i =>
    simp only [Term.substBound, Term.typeOf]
    by_cases h : i < pre.length
    · rw [ite_eq_left h, Term.typeOf, List.getElem?_append_left h, List.getElem?_append_left h]
    · rw [ite_eq_right h]
      by_cases e : i = pre.length
      · rw [ite_eq_left e, hu, e, List.getElem?_append_right (by omega)]
        simp
      · rw [ite_eq_right e, Term.typeOf,
            List.getElem?_append_right (by omega),
            List.getElem?_append_right (by omega)]
        have eq : i - pre.length = (i - 1 - pre.length) + 1 := by omega
        rw [eq, List.getElem?_cons_succ]
  | free v | const v => rfl
  | lam b t ih =>
    simp only [Term.substBound, Term.typeOf]
    have hu' : (u.shift 0).typeOf ((b :: pre) ++ post) = some a := by
      exact (u.typeOf_shift [] (pre ++ post) b).trans hu
    change Option.map (Ty.arr b)
      ((t.substBound (b :: pre).length (u.shift 0)).typeOf ((b :: pre) ++ post)) =
      Option.map (Ty.arr b) (t.typeOf ((b :: pre) ++ a :: post))
    rw [ih _ _ hu']
  | app f x ihf ihx =>
    simp only [Term.substBound, Term.typeOf, ihf _ _ hu, ihx _ _ hu]

/-- A simultaneous free-variable substitution, rather than sequential
replacement. Finite substitutions below are represented by a lookup that
is the identity off their finite support. -/
abbrev Substitution := Symbol → Term

/-- Lift each substitution image through one newly introduced binder. -/
@[expose] def Substitution.lift (σ : Substitution) : Substitution :=
  fun v => (σ v).shift 0

/-- Capture-avoiding simultaneous substitution on free variables, lifting images beneath lambdas. -/
@[expose] def Term.substFree (σ : Substitution) : Term → Term
  | .bound i => .bound i
  | .free v => σ v
  | .const c => .const c
  | .lam a t => .lam a (t.substFree σ.lift)
  | .app f x => .app (f.substFree σ) (x.substFree σ)

/-- Finite list of free-symbol bindings, interpreted by first-match lookup. -/
abbrev FiniteSubstitution := List (Symbol × Term)

/-- Look up the first binding for a free symbol; leave an unbound symbol unchanged. -/
@[expose] def FiniteSubstitution.apply (σ : FiniteSubstitution) : Substitution :=
  fun v => ((σ.find? fun q => decide (q.1 = v)).map Prod.snd).getD (.free v)

/-- A simultaneous free substitution preserves type computations if its
images are well typed in the current ambient binder context. -/
theorem Term.typeOf_substFree (t : Term) (Γ : Context) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf Γ = some v.ty) :
    (t.substFree σ).typeOf Γ = t.typeOf Γ := by
  induction t generalizing Γ σ with
  | bound i | const i => rfl
  | free v => exact hσ v
  | lam a b ih =>
    simp only [Term.substFree, Term.typeOf]
    rw [ih (a :: Γ) σ.lift (fun v => ((σ v).typeOf_shift [] Γ a).trans (hσ v))]
  | app f x ihf ihx =>
    simp only [Term.substFree, Term.typeOf, ihf Γ σ hσ, ihx Γ σ hσ]

/-- The primitive β and η contractions and their compatible closure. The
eta constructor encodes the usual freshness condition by shifting the
function before the new binder is introduced. -/
inductive BetaEtaStep : Term → Term → Prop where
  | beta (a : Ty) (b u : Term) : BetaEtaStep (.app (.lam a b) u) (b.substBound 0 u)
  | eta (a : Ty) (f : Term) :
      BetaEtaStep (.lam a (.app (f.shift 0) (.bound 0))) f
  | lam {a : Ty} {t u : Term} :
      BetaEtaStep t u → BetaEtaStep (.lam a t) (.lam a u)
  | left {f g x : Term} : BetaEtaStep f g → BetaEtaStep (.app f x) (.app g x)
  | right {f x y : Term} : BetaEtaStep x y → BetaEtaStep (.app f x) (.app f y)

/-- Typed βη conversion is generated by compatible contraction,
reflexivity, symmetry and transitivity, with typed endpoints. -/
inductive Conv (Γ : Context) (a : Ty) : Term → Term → Prop where
  | step {t u : Term} :
      t.typeOf Γ = some a → u.typeOf Γ = some a → BetaEtaStep t u → Conv Γ a t u
  | refl {t : Term} : t.typeOf Γ = some a → Conv Γ a t t
  | symm {t u : Term} : Conv Γ a t u → Conv Γ a u t
  | trans {t u w : Term} : Conv Γ a t u → Conv Γ a u w → Conv Γ a t w

theorem Conv.typed {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u) :
    t.typeOf Γ = some a ∧ u.typeOf Γ = some a := by
  induction h with
  | step h₁ h₂ _ => exact ⟨h₁,h₂⟩
  | refl h => exact ⟨h,h⟩
  | symm _ ih => exact ⟨ih.2,ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1,ih₂.2⟩


theorem Term.typeOf_app_iff (Γ : Context) (f x : Term) (b : Ty) :
    (.app f x : Term).typeOf Γ = some b ↔
      ∃ a, f.typeOf Γ = some (.arr a b) ∧ x.typeOf Γ = some a := by
  cases hf : f.typeOf Γ with
  | none => simp [Term.typeOf, hf]
  | some ft =>
    cases ft with
    | base c => simp [Term.typeOf, hf]
    | arr a c =>
      cases hx : x.typeOf Γ with
      | none => simp [Term.typeOf, hf, hx]
      | some d =>
        by_cases h : a = d
        · subst d
          simp [Term.typeOf, hf, hx]
        · simp [Term.typeOf, hf, hx, h]

theorem Term.typeOf_lam_iff (Γ : Context) (a b : Ty) (t : Term) :
    (.lam a t : Term).typeOf Γ = some b ↔
      ∃ c, t.typeOf (a :: Γ) = some c ∧ b = .arr a c := by
  cases ht : t.typeOf (a :: Γ) with
  | none => simp [Term.typeOf, ht]
  | some c => simp [Term.typeOf, ht, eq_comm]

/-- βη contraction preserves the type of every typable term. The conversion
relation uses typed contractions, not arbitrary untyped β-expansions. -/
theorem BetaEtaStep.preservesType {t u : Term} (h : BetaEtaStep t u) :
    ∀ (Γ : Context) (a : Ty), t.typeOf Γ = some a → u.typeOf Γ = some a := by
  induction h with
  | beta a b u =>
    intro Γ c ht
    obtain ⟨d,hf,hu⟩ := (Term.typeOf_app_iff Γ _ _ c).mp ht
    obtain ⟨e,hb,he⟩ := (Term.typeOf_lam_iff Γ a (.arr d c) b).mp hf
    obtain ⟨rfl,rfl⟩ := Ty.arr.inj he
    exact (Term.typeOf_substBound b u [] Γ _ hu).trans hb
  | eta a f =>
    intro Γ c ht
    obtain ⟨d,hb,rfl⟩ := (Term.typeOf_lam_iff Γ a c _).mp ht
    obtain ⟨e,hf,ha⟩ := (Term.typeOf_app_iff (a :: Γ) _ _ d).mp hb
    change some a = some e at ha
    obtain rfl := Option.some.inj ha
    exact (Term.typeOf_shift f [] Γ a).symm.trans hf
  | lam h ih =>
    intro Γ b ht
    obtain ⟨c,hc,rfl⟩ := (Term.typeOf_lam_iff Γ _ b _).mp ht
    exact (Term.typeOf_lam_iff Γ _ _ _).mpr ⟨c,ih _ _ hc,rfl⟩
  | left h ih =>
    intro Γ b ht
    obtain ⟨a,hf,hx⟩ := (Term.typeOf_app_iff Γ _ _ b).mp ht
    exact (Term.typeOf_app_iff Γ _ _ b).mpr ⟨a,ih _ _ hf,hx⟩
  | right h ih =>
    intro Γ b ht
    obtain ⟨a,hf,hx⟩ := (Term.typeOf_app_iff Γ _ _ b).mp ht
    exact (Term.typeOf_app_iff Γ _ _ b).mpr ⟨a,hf,ih _ _ hx⟩

theorem Conv.ofStep {Γ : Context} {a : Ty} {t u : Term}
    (h : BetaEtaStep t u) (ht : t.typeOf Γ = some a) : Conv Γ a t u :=
  .step ht (h.preservesType Γ a ht) h


/-- Two binder insertions commute after adjusting the second cutoff. -/
theorem Term.shift_comm (t : Term) (i j : Nat) (h : i ≤ j) :
    (t.shift i).shift (j + 1) = (t.shift j).shift i := by
  induction t generalizing i j with
  | bound k =>
    simp only [Term.shift]
    congr 1
    repeat' first | split | omega
  | free v | const v => rfl
  | lam a b ih =>
    simp only [Term.shift]
    rw [ih (i+1) (j+1) (by omega)]
  | app f x ihf ihx => simp [Term.shift, ihf i j h, ihx i j h]

/-- Moving a free substitution under a binder requires shifting all of its
images. This law relates the actual implementations of both operations. -/
theorem Term.shift_substFree (t : Term) (σ : Substitution) (k : Nat) :
    (t.substFree σ).shift k =
      (t.shift k).substFree (fun v => (σ v).shift k) := by
  induction t generalizing σ k with
  | bound i | free i | const i => rfl
  | app f x ihf ihx => simp [Term.substFree, Term.shift, ihf σ k, ihx σ k]
  | lam a b ih =>
    simp only [Term.substFree, Term.shift]
    rw [ih σ.lift (k+1)]
    congr 2
    funext v
    exact (σ v).shift_comm 0 k (Nat.zero_le k)

/-- Compose simultaneous substitutions by applying the second substitution to each image of the first. -/
@[expose] def Substitution.comp (σ τ : Substitution) : Substitution :=
  fun v => (σ v).substFree τ

/-- The substitution composition order is the paper's postfix order:
apply σ, then apply τ. -/
theorem Term.substFree_comp (t : Term) (σ τ : Substitution) :
    t.substFree (σ.comp τ) = (t.substFree σ).substFree τ := by
  induction t generalizing σ τ with
  | bound i | free i | const i => rfl
  | app f x ihf ihx => simp [Term.substFree, ihf σ τ, ihx σ τ]
  | lam a b ih =>
    simp only [Term.substFree]
    rw [← ih σ.lift τ.lift]
    congr 2
    funext v
    exact (σ v).shift_substFree τ 0

theorem Term.substFree_id (t : Term) :
    t.substFree Term.free = t := by
  induction t with
  | bound i | free i | const i => rfl
  | app f x ihf ihx => simp [Term.substFree, ihf, ihx]
  | lam a b ih =>
    have e : Substitution.lift Term.free = Term.free := by
      funext v
      rfl
    simp [Term.substFree, e, ih]


/-- Composition of the finite representations: apply τ to the images of
σ, then retain τ on keys not already present in σ. -/
@[expose] def FiniteSubstitution.comp (σ τ : FiniteSubstitution) : FiniteSubstitution :=
  (σ.map fun q => (q.1, q.2.substFree τ.apply)) ++ τ

theorem FiniteSubstitution.comp_apply (σ τ : FiniteSubstitution) :
    (σ.comp τ).apply = σ.apply.comp τ.apply := by
  funext v
  unfold FiniteSubstitution.comp FiniteSubstitution.apply Substitution.comp
  rw [List.find?_append, List.find?_map]
  change ((((σ.find? (fun q => decide (q.1 = v))).map
    (fun q => (q.1, q.2.substFree τ.apply))).or
    (τ.find? fun q => decide (q.1 = v))).map Prod.snd).getD (.free v) =
      (((σ.find? fun q => decide (q.1 = v)).map Prod.snd).getD (.free v)).substFree τ.apply
  cases e : σ.find? (fun q => decide (q.1 = v)) with
  | none => rfl
  | some q => rfl

theorem Term.substFinite_comp (t : Term) (σ τ : FiniteSubstitution) :
    t.substFree (σ.comp τ).apply = (t.substFree σ.apply).substFree τ.apply := by
  rw [FiniteSubstitution.comp_apply, Term.substFree_comp]

/-- Generality on same-typed terms, with a finite well-typed substitution
and typed βη conversion as in §2. Full preorder laws and the normal-form
uniqueness theorem are separate obligations. -/
@[expose] def Generalizes (a : Ty) (t u : Term) : Prop :=
  ∃ σ : FiniteSubstitution,
    (∀ v, (σ.apply v).typeOf [] = some v.ty) ∧
      Conv [] a (t.substFree σ.apply) u

theorem generalizes_refl (t : Term) (a : Ty) (h : t.typeOf [] = some a) :
    Generalizes a t t := by
  refine ⟨[], fun _ => rfl, ?_⟩
  change Conv [] a (t.substFree Term.free) t
  rw [Term.substFree_id]
  exact Conv.refl h


/-- If a binder was only inserted, substituting for it cannot capture
anything: there were no references to that binder. -/
theorem Term.substBound_shift (t u : Term) (k : Nat) :
    (t.shift k).substBound k u = t := by
  induction t generalizing k u with
  | bound i =>
    by_cases h : i < k
    · simp [Term.shift, Term.substBound, h]
    · have h' : ¬ i + 1 < k := by omega
      have h'' : i + 1 ≠ k := by omega
      simp [Term.shift, Term.substBound, h, h', h'']
  | free v | const v => rfl
  | lam a b ih => simp [Term.shift, Term.substBound, ih]
  | app f x ihf ihx => simp [Term.shift, Term.substBound, ihf, ihx]

/-- Commuting a free substitution and a bound substitution requires lifting
the free substitution across the binder which is about to be removed. -/
theorem Term.substBound_substFree (t u : Term) (σ : Substitution) (k : Nat) :
    (t.substFree (fun v => (σ v).shift k)).substBound k (u.substFree σ) =
      (t.substBound k u).substFree σ := by
  induction t generalizing u σ k with
  | bound i =>
    by_cases h : i < k
    · simp [Term.substFree, Term.substBound, h]
    · by_cases e : i = k
      · simp [Term.substFree, Term.substBound, e]
      · simp [Term.substFree, Term.substBound, h, e]
  | free v => exact (σ v).substBound_shift _ _
  | const c => rfl
  | app f x ihf ihx => simp [Term.substFree, Term.substBound, ihf, ihx]
  | lam a b ih =>
    simp only [Term.substFree, Term.substBound]
    have e : Substitution.lift (fun v => (σ v).shift k) =
        fun v => (σ.lift v).shift (k+1) := by
      funext v
      exact ((σ v).shift_comm 0 k (Nat.zero_le k)).symm
    rw [e, Term.shift_substFree u σ 0]
    exact congrArg (Term.lam a) (ih (u.shift 0) σ.lift (k+1))

theorem BetaEtaStep.substFree {t u : Term} (h : BetaEtaStep t u) :
    ∀ σ : Substitution, BetaEtaStep (t.substFree σ) (u.substFree σ) := by
  induction h with
  | beta a b u =>
    intro σ
    simp only [Term.substFree]
    rw [← Term.substBound_substFree b u σ 0]
    exact BetaEtaStep.beta a (b.substFree σ.lift) (u.substFree σ)
  | eta a f =>
    intro σ
    simp only [Term.substFree]
    change BetaEtaStep (.lam a (.app ((f.shift 0).substFree (fun v => (σ v).shift 0)) (.bound 0))) _
    rw [← Term.shift_substFree f σ 0]
    exact BetaEtaStep.eta a (f.substFree σ)
  | lam h ih => intro σ; exact .lam (ih σ.lift)
  | left h ih => intro σ; exact .left (ih σ)
  | right h ih => intro σ; exact .right (ih σ)

theorem Conv.substFree {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf Γ = some v.ty) :
    Conv Γ a (t.substFree σ) (u.substFree σ) := by
  induction h with
  | step ht _ step =>
    exact .ofStep (step.substFree σ) ((Term.typeOf_substFree _ Γ σ hσ).trans ht)
  | refl ht => exact .refl ((Term.typeOf_substFree _ Γ σ hσ).trans ht)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Transitivity of the paper's generality preorder, using the finite
composition constructed above and stability of typed βη conversion. -/
theorem generalizes_trans {a : Ty} {t u w : Term}
    (h : Generalizes a t u) (g : Generalizes a u w) : Generalizes a t w := by
  obtain ⟨σ,hσ,hs⟩ := h
  obtain ⟨τ,hτ,ht⟩ := g
  refine ⟨σ.comp τ, ?_, ?_⟩
  · intro v
    rw [FiniteSubstitution.comp_apply, Substitution.comp]
    exact ((σ.apply v).typeOf_substFree [] τ.apply hτ).trans (hσ v)
  · rw [Term.substFinite_comp]
    exact (hs.substFree τ.apply hτ).trans ht


/-- A constructive η-expansion, including expansion of the freshly bound
argument at its own type. Its output is the relation already used by the
pattern syntax. -/
@[expose] def etaExpand : Ty → Term → Term
  | .base _, t => t
  | .arr a b, t => .lam a (etaExpand b (.app (t.shift 0) (etaExpand a (.bound 0))))

theorem etaExpand_correct (a : Ty) (t : Term) :
    EtaExpand a t (etaExpand a t) := by
  induction a generalizing t with
  | base b => exact .base b t
  | arr a b iha ihb => exact .arr (iha _) (ihb _)

end Papers.higher_order_pattern_anti_unification
