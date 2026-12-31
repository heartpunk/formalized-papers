module

/- Logical-relations proof of normalization by evaluation for the typed
conversion relation underlying the paper's η-long normal-form convention.
-/
public import Papers.higher_order_pattern_anti_unification.Normalization

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Insert n unused nearest binders into a term. -/
@[expose] def Term.raise : Nat → Term → Term
  | 0, t => t
  | n+1, t => (t.raise n).shift 0

theorem Term.raise_add (t : Term) (n m : Nat) :
    t.raise (n+m) = (t.raise n).raise m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Term.raise,ih]

theorem Term.raise_typeOf (t : Term) (pre Γ : Context) :
    (t.raise pre.length).typeOf (pre ++ Γ) = t.typeOf Γ := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    change ((t.raise pre.length).shift 0).typeOf (a :: (pre ++ Γ)) = _
    exact ((t.raise pre.length).typeOf_shift [] (pre ++ Γ) a).trans ih

theorem Conv.raise {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u)
    (pre : Context) : Conv (pre ++ Γ) a (t.raise pre.length) (u.raise pre.length) := by
  induction pre with
  | nil => exact h
  | cons b pre ih =>
    exact ih.shift [] (pre ++ Γ) b rfl

theorem LongNormal.raise {Γ : Context} {a : Ty} {t : Term} (h : LongNormal Γ t a)
    (pre : Context) : LongNormal (pre ++ Γ) (t.raise pre.length) a := by
  induction pre with
  | nil => exact h
  | cons b pre ih =>
    change LongNormal (b :: (pre ++ Γ)) ((t.raise pre.length).shift 0) a
    rw [Term.shift_as_rename]
    exact ih.renameBound _ _ (shiftMap_zero_typed _ _)

theorem Neutral.raise {Γ : Context} {a : Ty} {t : Term} (h : Neutral Γ t a)
    (pre : Context) : Neutral (pre ++ Γ) (t.raise pre.length) a := by
  induction pre with
  | nil => exact h
  | cons b pre ih =>
    change Neutral (b :: (pre ++ Γ)) ((t.raise pre.length).shift 0) a
    rw [Term.shift_as_rename]
    exact ih.renameBound _ _ (shiftMap_zero_typed _ _)

/-- The semantic value realizes a well-typed syntax term at a context.
At base types all deeper quotations are the same normal term weakened by
the added prefix. At arrow types application must preserve realization
in every context extension. -/
@[expose] def Realizes (Γ : Context) : (a : Ty) → Term → SemVal a → Prop
  | .base b, t, v =>
    ∃ u, LongNormal Γ u (.base b) ∧ Conv Γ (.base b) t u ∧
      ∀ pre : Context, v (pre.length+Γ.length) = u.raise pre.length
  | .arr a b, t, v =>
    t.typeOf Γ = some (.arr a b) ∧
      ∀ (pre : Context) (u : Term) (x : SemVal a), Realizes (pre ++ Γ) a u x →
        Realizes (pre ++ Γ) b (.app (t.raise pre.length) u) (v x)

theorem Realizes.typed {Γ : Context} {a : Ty} {t : Term} {v : SemVal a}
    (h : Realizes Γ a t v) : t.typeOf Γ = some a := by
  cases a with
  | base b =>
    obtain ⟨_,_,cv,_⟩ := h
    exact cv.typed.1
  | arr a b => exact h.1

theorem Realizes.conv {Γ : Context} {a : Ty} {t u : Term} {v : SemVal a}
    (h : Realizes Γ a t v) (cv : Conv Γ a u t) : Realizes Γ a u v := by
  induction a generalizing Γ t u with
  | base b =>
    obtain ⟨w,hn,ct,he⟩ := h
    exact ⟨w,hn,cv.trans ct,he⟩
  | arr a b iha ihb =>
    refine ⟨cv.typed.1,?_⟩
    intro pre x vx hx
    exact ihb (h.2 pre x vx hx) ((cv.raise pre).appLeft hx.typed)

theorem Realizes.weaken {Γ : Context} {a : Ty} {t : Term} {v : SemVal a}
    (h : Realizes Γ a t v) (pre : Context) :
    Realizes (pre ++ Γ) a (t.raise pre.length) v := by
  cases a with
  | base b =>
    obtain ⟨u,hn,cv,he⟩ := h
    refine ⟨u.raise pre.length,hn.raise pre,cv.raise pre,?_⟩
    intro post
    have eq : post.length + (pre ++ Γ).length = (post ++ pre).length + Γ.length := by
      simp [Nat.add_assoc]
    rw [eq,he (post ++ pre),List.length_append,Nat.add_comm post.length pre.length,Term.raise_add]
  | arr a b =>
    refine ⟨(t.raise_typeOf pre Γ).trans h.typed,?_⟩
    intro post x vx hx
    have e : (post ++ pre) ++ Γ = post ++ (pre ++ Γ) := List.append_assoc _ _ _
    have h' := h.2 (post ++ pre) x vx (e ▸ hx)
    rw [e,List.length_append,Nat.add_comm post.length pre.length,Term.raise_add] at h'
    exact h'

/-- Characterization of the neutral family reflected into the model:
its value at each extended depth is the original neutral weakened. -/
@[expose] def NeutralFamily (Γ : Context) (t : Term) (fam : Nat → Term) : Prop :=
  ∀ pre : Context, fam (pre.length+Γ.length) = t.raise pre.length

theorem NeutralFamily.weaken {Γ : Context} {t : Term} {fam : Nat → Term}
    (h : NeutralFamily Γ t fam) (pre : Context) :
    NeutralFamily (pre ++ Γ) (t.raise pre.length) fam := by
  intro post
  have eq : post.length + (pre ++ Γ).length = (post ++ pre).length + Γ.length := by
    simp [Nat.add_assoc]
  rw [eq,h (post ++ pre),List.length_append,Nat.add_comm post.length pre.length,Term.raise_add]

theorem NeutralFamily.bound_zero (Γ : Context) (a : Ty) :
    NeutralFamily (a :: Γ) (.bound 0) (fun n => .bound (n - (Γ.length+1))) := by
  intro pre
  have e : pre.length + (a :: Γ).length - (Γ.length+1) = pre.length := by
    simp [List.length_cons]
  change Term.bound (pre.length + (a :: Γ).length - (Γ.length+1)) = (Term.bound 0).raise pre.length
  rw [e]
  suffices aux : ∀ k i, (Term.bound i).raise k = .bound (i+k) by
    simpa using (aux pre.length 0).symm
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [Term.raise,ih]
    simp [Term.shift,Nat.add_assoc]


theorem Term.raise_app (f x : Term) (n : Nat) :
    (.app f x : Term).raise n = .app (f.raise n) (x.raise n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Term.raise,Term.shift,ih]

theorem Neutral.hasType {Γ : Context} {t : Term} {a : Ty}
    (h : Neutral Γ t a) : t.typeOf Γ = some a :=
  Neutral.rec
    (motive_1 := fun Γ t a _ => t.typeOf Γ = some a)
    (motive_2 := fun Γ t a _ => t.typeOf Γ = some a)
    (fun _ ih => ih)
    (fun _ ih => by simp [Term.typeOf,ih])
    (fun e => e)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ hf hx => by simp [Term.typeOf,hf,hx])
    h

/-- The two mutually supporting logical-relations lemmas for quotation
and reflection. Their induction is on the simple type, not on a presumed
normalization derivation. -/
theorem reify_reflect_realizes (a : Ty) :
    (∀ (Γ : Context) (t : Term) (v : SemVal a),
      Realizes Γ a t v → LongNormal Γ (quote a v Γ.length) a ∧
        Conv Γ a t (quote a v Γ.length)) ∧
    (∀ (Γ : Context) (t : Term) (fam : Nat → Term),
      Neutral Γ t a → NeutralFamily Γ t fam → Realizes Γ a t (reflect a fam)) := by
  induction a with
  | base b =>
    constructor
    · intro Γ t v h
      obtain ⟨u,hn,cv,hfam⟩ := h
      have e := hfam []
      simp only [List.length_nil,Nat.zero_add,Term.raise] at e
      change LongNormal Γ (v Γ.length) (.base b) ∧ Conv Γ (.base b) t (v Γ.length)
      rw [e]
      exact ⟨hn,cv⟩
    · intro Γ t fam hn hf
      exact ⟨t,.base hn,.refl (.base hn : LongNormal Γ t (.base b)).hasType,hf⟩
  | arr a b iha ihb =>
    constructor
    · intro Γ t v h
      let fam : Nat → Term := fun n => .bound (n - (Γ.length+1))
      let arg := reflect a fam
      have hr : Realizes (a :: Γ) a (.bound 0) arg :=
        iha.2 _ _ _ (.bound rfl) (NeutralFamily.bound_zero Γ a)
      have hb := h.2 [a] (.bound 0) arg hr
      obtain ⟨hn,cv⟩ := ihb.1 _ _ _ hb
      change LongNormal Γ (.lam a (quote b (v arg) (Γ.length+1))) (.arr a b) ∧
        Conv Γ (.arr a b) t (.lam a (quote b (v arg) (Γ.length+1)))
      refine ⟨.lam hn,?_⟩
      have eta : Conv Γ (.arr a b) (.lam a (.app (t.shift 0) (.bound 0))) t :=
        .step (cv.lam.typed.1) h.typed (.eta a t)
      exact eta.symm.trans cv.lam
    · intro Γ t fam hn hf
      refine ⟨hn.hasType,?_⟩
      · intro pre u x hu
        obtain ⟨un,uc⟩ := iha.1 _ _ _ hu
        let p := quote a x (pre ++ Γ).length
        let fam' := fun n => Term.app (fam n) (quote a x n)
        have hneutral : Neutral (pre ++ Γ) (.app (t.raise pre.length) p) b :=
          .app (hn.raise pre) un
        have hfamily : NeutralFamily (pre ++ Γ) (.app (t.raise pre.length) p) fam' := by
          intro post
          have hraised := (hf.weaken pre) post
          obtain ⟨un',uc'⟩ := iha.1 _ _ _ (hu.weaken post)
          have eq := LongNormal.unique_of_conv (un.raise post) un'
            ((uc.raise post).symm.trans uc')
          have eq' : (p.raise post.length) =
              quote a x (post.length+(pre ++ Γ).length) := by
            simpa only [p,List.length_append] using eq
          change Term.app (fam (post.length+(pre ++ Γ).length))
            (quote a x (post.length+(pre ++ Γ).length)) = _
          rw [hraised,← eq',Term.raise_app]
        have hr := ihb.2 _ _ fam' hneutral hfamily
        exact hr.conv ((uc.appRight (hn.raise pre |>.hasType)))


theorem Term.renameBound_substIndices (t : Term) (ρ : BinderMap) (σ : BoundSubst) :
    (t.renameBound ρ).substIndices σ = t.substIndices (σ ∘ ρ) := by
  induction t generalizing ρ σ with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    simp only [Term.renameBound,Term.substIndices,ih]
    congr 2
    funext i
    cases i <;> rfl
  | app f x ihf ihx => simp [Term.renameBound,Term.substIndices,ihf,ihx]

theorem Term.substIndices_renameBound (t : Term) (σ : BoundSubst) (ρ : BinderMap) :
    (t.substIndices σ).renameBound ρ = t.substIndices (fun i => (σ i).renameBound ρ) := by
  induction t generalizing σ ρ with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    simp only [Term.substIndices,Term.renameBound,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (σ i).renameBound_shift ρ
  | app f x ihf ihx => simp [Term.substIndices,Term.renameBound,ihf,ihx]

theorem Term.shift_substIndices_zero (t : Term) (σ : BoundSubst) :
    (t.shift 0).substIndices σ.lift = (t.substIndices σ).shift 0 := by
  rw [Term.shift_as_rename,Term.renameBound_substIndices,
    Term.shift_as_rename,Term.substIndices_renameBound]
  congr 1
  funext i
  simp [shiftMap,BoundSubst.lift,Term.shift_as_rename]

theorem Term.substIndices_comp (t : Term) (σ τ : BoundSubst) :
    (t.substIndices σ).substIndices τ =
      t.substIndices (fun i => (σ i).substIndices τ) := by
  induction t generalizing σ τ with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    simp only [Term.substIndices,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (σ i).shift_substIndices_zero τ
  | app f x ihf ihx => simp [Term.substIndices,ihf,ihx]

theorem Term.substIndices_raise (t : Term) (σ : BoundSubst) (n : Nat) :
    (t.substIndices σ).raise n = t.substIndices (fun i => (σ i).raise n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Term.raise,ih,Term.shift_as_rename,Term.substIndices_renameBound]
    congr 1
    funext i
    exact (Term.shift_as_rename ((σ i).raise n) 0).symm

/-- Open the typed substitution environment with a new argument at zero. -/
@[expose] def BoundSubst.cons (σ : BoundSubst) (u : Term) : BoundSubst
  | 0 => u
  | i+1 => σ i

/-- The β contractum of a weakened instantiated abstraction is the body
instantiated directly by the new argument and the weakened old recipe. -/
theorem Term.substIndices_lam_app (body u : Term) (a : Ty) (σ : BoundSubst) (n : Nat) :
    ∃ redexBody : Term, ((.lam a body : Term).substIndices σ).raise n = .lam a redexBody ∧
      redexBody.substBound 0 u = body.substIndices (BoundSubst.cons
        (fun i => (σ i).raise n) u) := by
  let τ : BoundSubst := fun i => (σ i).raise n
  refine ⟨body.substIndices τ.lift,?_ ,?_⟩
  · rw [Term.substIndices_raise]
    rfl
  · rw [Term.substBound_as_indices,Term.substIndices_comp]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      change ((τ i).shift 0).substIndices (replaceIndex 0 u) = τ i
      rw [← Term.substBound_as_indices,Term.substBound_shift]


/-- Fundamental lemma: evaluation in any realizing semantic environment
realizes the syntactically instantiated term. The lambda case uses the
actual β step via the capture-safe substitution algebra above. -/
theorem Typed.realizes {Γ : Context} {t : Term} {a : Ty} (d : Typed Γ t a)
    (Δ : Context) (σ : BoundSubst) (env : SemEnv Γ)
    (he : ∀ i b (ht : Γ[i]? = some b), Realizes Δ b (σ i) (env i b ht)) :
    Realizes Δ a (t.substIndices σ) (d.eval env) := by
  induction d generalizing Δ σ with
  | bound ht => exact he _ _ ht
  | free Γ v =>
    apply (reify_reflect_realizes v.ty).2
    · exact .free _ _
    · intro pre
      change (Term.free v) = (Term.free v).raise pre.length
      induction pre with
      | nil => rfl
      | cons a pre ih => simp [Term.raise, ← ih,Term.shift]
  | const Γ v =>
    apply (reify_reflect_realizes v.ty).2
    · exact .const _ _
    · intro pre
      change (Term.const v) = (Term.const v).raise pre.length
      induction pre with
      | nil => rfl
      | cons a pre ih => simp [Term.raise, ← ih,Term.shift]
  | lam body ih =>
    rename_i Γ a b t
    have ds : σ.derivations Γ Δ := fun i b ht => Typed.ofType Δ (σ i) b (he i b ht).typed
    have ht := ((Typed.lam body).substIndices Δ σ ds).hasType
    refine ⟨ht,?_⟩
    intro pre u x hx
    let τ : BoundSubst := BoundSubst.cons (fun i => (σ i).raise pre.length) u
    have hτ : ∀ i b (ht : (a :: Γ)[i]? = some b),
        Realizes (pre ++ Δ) b (τ i) ((env.cons a x) i b ht) := by
      intro i c ht
      cases i with
      | zero =>
        have eq : a = c := Option.some.inj ht
        cases eq
        exact hx
      | succ i =>
        exact (he i c ht).weaken pre
    have hr := ih (pre ++ Δ) τ (env.cons a x) hτ
    obtain ⟨rb,eq1,eq2⟩ := Term.substIndices_lam_app t u a σ pre.length
    have step : BetaEtaStep
        (.app (((Term.lam a t).substIndices σ).raise pre.length) u)
        (t.substIndices τ) := by
      rw [eq1,← eq2]
      exact .beta a rb u
    have hs : (.app (((Term.lam a t).substIndices σ).raise pre.length) u : Term).typeOf
      (pre ++ Δ) = some b :=
      (Term.typeOf_app_iff _ _ _ _).mpr
        ⟨a,((Term.lam a t).substIndices σ).raise_typeOf pre Δ |>.trans ht,hx.typed⟩
    exact hr.conv (.step hs hr.typed step)
  | app f x ihf ihx =>
    have hf := ihf Δ σ env he
    have hx := ihx Δ σ env he
    exact hf.2 [] _ _ hx

theorem Term.substIndices_id (t : Term) : t.substIndices Term.bound = t := by
  induction t with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    have eq : BoundSubst.lift Term.bound = Term.bound := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [BoundSubst.lift,Term.shift]
    simp [Term.substIndices,eq,ih]
  | app f x ihf ihx => simp [Term.substIndices,ihf,ihx]

theorem Term.raise_bound (i n : Nat) : (Term.bound i).raise n = .bound (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Term.raise,ih]
    simp [Term.shift,Nat.add_assoc]

theorem reflectedEnv_realizes (Γ : Context) (i : Nat) (a : Ty)
    (ht : Γ[i]? = some a) : Realizes Γ a (.bound i) (reflectedEnv Γ i a ht) := by
  apply (reify_reflect_realizes a).2
  · exact .bound ht
  · intro pre
    have lt := (List.getElem?_eq_some_iff.mp ht).1
    change Term.bound (pre.length + Γ.length - (Γ.length-i)) =
      (Term.bound i).raise pre.length
    rw [Term.raise_bound]
    congr 1
    omega

/-- Quotation gives a typed η-long β-normal form related to the original
raw term by the actual syntactic conversion relation. -/
theorem Typed.normalize_correct {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) : LongNormal Γ (normalize d) a ∧ Conv Γ a t (normalize d) := by
  have h := d.realizes Γ Term.bound (reflectedEnv Γ) (reflectedEnv_realizes Γ)
  rw [Term.substIndices_id] at h
  exact (reify_reflect_realizes a).1 Γ t _ h

/-- Every well-typed raw term admits a unique η-long β-normal
representative modulo the typed βη conversion of this formalization. -/
theorem longNormal_exists_unique (Γ : Context) (t : Term) (a : Ty)
    (ht : t.typeOf Γ = some a) :
    ∃ u, LongNormal Γ u a ∧ Conv Γ a t u ∧
      ∀ w, LongNormal Γ w a → Conv Γ a t w → w = u := by
  let d := Typed.ofType Γ t a ht
  obtain ⟨hn,cv⟩ := d.normalize_correct
  exact ⟨normalize d,hn,cv,fun w hw cw => hw.unique_of_conv hn (cw.symm.trans cv)⟩


namespace NormalizationExamples

/-- A β redex with an identity abstraction at the base type. -/
theorem beta_identity (v : Symbol) (b : String) (ht : v.ty = .base b) :
    normalize (Typed.app (Typed.lam (Typed.bound (Γ := [Ty.base b]) (i := 0) rfl))
      (ht ▸ Typed.free [] v)) = .free v := by
  have htype : (.free v : Term).typeOf [] = some (.base b) := congrArg some ht
  have hn : LongNormal [] (.free v) (.base b) := by
    rw [← ht]
    cases v with
    | mk name ty =>
      change ty = .base b at ht
      subst ty
      exact .base (.free _ _)
  have d : Typed [] (.app (.lam (.base b) (.bound 0)) (.free v)) (.base b) :=
    .app (.lam (.bound rfl)) (Typed.ofType [] _ _ htype)
  have cv : Conv [] (.base b) (.app (.lam (.base b) (.bound 0)) (.free v)) (.free v) :=
    .step d.hasType htype (.beta _ _ _)
  let du := Typed.ofType [] (Term.free v) (.base b) htype
  exact (cv.normalize_eq _ du).trans (hn.normalize_eq du)

end NormalizationExamples

end Papers.higher_order_pattern_anti_unification
