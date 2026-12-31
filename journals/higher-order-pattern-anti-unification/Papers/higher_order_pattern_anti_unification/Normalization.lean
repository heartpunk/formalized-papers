module

/- The source paper presupposes η-long β-normal representatives.
This file develops a typed normalization-by-evaluation model for the
raw representatives used in our formulation of βη conversion.
-/
public import Papers.higher_order_pattern_anti_unification.Terminal

public section

namespace Papers.higher_order_pattern_anti_unification

/-- The semantic base domain contains depth-indexed neutral syntax.
Function types are interpreted as actual functions on semantic values.
Depth-indexing permits quotation under binders without capturing levels. -/
@[expose] def SemVal : Ty → Type
  | .base _ => Nat → Term
  | .arr a b => SemVal a → SemVal b

mutual
  /-- Reflect a depth-indexed neutral into the semantic domain. -/
  @[expose] def reflect : (a : Ty) → (Nat → Term) → SemVal a
    | .base _, t => t
    | .arr a b, t => fun x => reflect b (fun n => .app (t n) (quote a x n))
  /-- Quote a semantic value at a syntax depth, introducing one binder
  and a fresh reflected level when the value has function type. -/
  @[expose] def quote : (a : Ty) → SemVal a → Nat → Term
    | .base _, v, n => v n
    | .arr a b, v, n => .lam a (quote b (v (reflect a (fun k => .bound (k - (n+1))))) (n+1))
end

/-- A semantic environment assigns values to precisely the typed bound
indices of a context, with proof-irrelevant lookup witnesses. -/
abbrev SemEnv (Γ : Context) := ∀ (i : Nat) (a : Ty), Γ[i]? = some a → SemVal a

/-- Extend an environment at de Bruijn index zero. -/
@[expose] def SemEnv.cons {Γ : Context} (env : SemEnv Γ) (a : Ty) (x : SemVal a) :
    SemEnv (a :: Γ) :=
  fun i b h => match i with
  | 0 => by
    have e : a = b := Option.some.inj h
    exact e ▸ x
  | i+1 => env i b h


/-- A typing derivation retaining the intermediate type of each application.
Unlike the declarative Prop judgments, this inductive has computational
content, allowing evaluation by structural recursion. -/
inductive Typed : Context → Term → Ty → Type where
  | bound {Γ : Context} {i : Nat} {a : Ty} :
      Γ[i]? = some a → Typed Γ (.bound i) a
  | free (Γ : Context) (v : Symbol) : Typed Γ (.free v) v.ty
  | const (Γ : Context) (v : Symbol) : Typed Γ (.const v) v.ty
  | lam {Γ : Context} {a b : Ty} {t : Term} :
      Typed (a :: Γ) t b → Typed Γ (.lam a t) (.arr a b)
  | app {Γ : Context} {a b : Ty} {f x : Term} :
      Typed Γ f (.arr a b) → Typed Γ x a → Typed Γ (.app f x) b

/-- Recover the existing type checking result from a typing derivation. -/
theorem Typed.hasType {Γ : Context} {t : Term} {a : Ty} (d : Typed Γ t a) :
    t.typeOf Γ = some a := by
  induction d with
  | bound h => exact h
  | free _ _ | const _ _ => rfl
  | lam d ih => simp [Term.typeOf,ih]
  | app f x ihf ihx => simp [Term.typeOf,ihf,ihx]

/-- Build a typing derivation from a successful executable type check.
The application domain type is obtained from the function's computed type,
not by extracting a witness from a proposition. -/
@[expose] def Typed.ofType (Γ : Context) (t : Term) (a : Ty)
    (ht : t.typeOf Γ = some a) : Typed Γ t a :=
  match t with
  | .bound i => .bound ht
  | .free v => (Option.some.inj ht : v.ty = a) ▸ Typed.free Γ v
  | .const v => (Option.some.inj ht : v.ty = a) ▸ Typed.const Γ v
  | .lam b body => by
    cases he : body.typeOf (b :: Γ) with
    | none => simp [Term.typeOf,he] at ht
    | some c =>
      have eq : Ty.arr b c = a := Option.some.inj (by simpa [Term.typeOf,he] using ht)
      exact eq ▸ Typed.lam (ofType (b :: Γ) body c he)
  | .app f x => by
    cases hf : f.typeOf Γ with
    | none => simp [Term.typeOf,hf] at ht
    | some ty =>
      cases ty with
      | base b => simp [Term.typeOf,hf] at ht
      | arr b c =>
        cases hx : x.typeOf Γ with
        | none => simp [Term.typeOf,hf,hx] at ht
        | some d =>
          by_cases e : b = d
          · subst d
            have eq : c = a := Option.some.inj (by simpa [Term.typeOf,hf,hx] using ht)
            exact eq ▸ Typed.app (ofType Γ f (.arr b c) hf) (ofType Γ x b hx)
          · simp [Term.typeOf,hf,hx,e] at ht
termination_by sizeOf t

/-- Structural evaluation of a typing derivation in the semantic domain. -/
@[expose] def Typed.eval {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (env : SemEnv Γ) : SemVal a :=
  match d with
  | .bound h => env _ _ h
  | .free _ v => reflect v.ty (fun _ => .free v)
  | .const _ v => reflect v.ty (fun _ => .const v)
  | .lam body => fun x => body.eval (env.cons _ x)
  | .app f x => f.eval env (x.eval env)

/-- The open environment at depth equal to the context length reflects
each bound index as its corresponding de Bruijn level. -/
@[expose] def reflectedEnv (Γ : Context) : SemEnv Γ :=
  fun i a _ => reflect a (fun n => .bound (n - (Γ.length - i)))

/-- The candidate η-long quotation of a typing derivation.
Soundness, normality and uniqueness are separate proof obligations. -/
@[expose] def normalize {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) : Term :=
  quote a (d.eval (reflectedEnv Γ)) Γ.length


theorem Typed.unique {Γ : Context} {t : Term} {a : Ty} (d e : Typed Γ t a) : d = e := by
  induction d with
  | bound h => cases e; rfl
  | free _ _ => cases e; rfl
  | const _ _ => cases e; rfl
  | lam d ih =>
    cases e with
    | lam e => rw [ih e]
  | app f x ihf ihx =>
    cases e with
    | app f' x' =>
      have eq := Option.some.inj (x.hasType.symm.trans x'.hasType)
      cases eq
      rw [ihf f',ihx x']

instance {Γ : Context} {t : Term} {a : Ty} : Subsingleton (Typed Γ t a) := ⟨Typed.unique⟩

theorem reflectedEnv_extend (Γ : Context) (a : Ty) :
    (reflectedEnv Γ).cons a (reflect a (fun n => .bound (n - (Γ.length+1)))) =
      reflectedEnv (a :: Γ) := by
  funext i b ht
  cases i with
  | zero =>
    have e : a = b := Option.some.inj ht
    cases e
    rfl
  | succ i =>
    simp only [SemEnv.cons,reflectedEnv,List.length_cons]
    congr 1
    funext n
    congr 1
    omega

/-- Reflecting a neutral term and immediately quoting it amounts to the
paper's structural η expansion.  The neutral syntax family must itself
track the current depth, in particular at a newly added binder. -/
theorem quote_reflect_base (b : String) (t : Nat → Term) (n : Nat) :
    quote (.base b) (reflect (.base b) t) n = t n := rfl


/-- Quotation fixes every already η-long β-normal term. The mutually
inductive neutral case tracks the reflected head-and-argument family at
the current depth; only its value at that depth is needed. -/
theorem LongNormal.normalize_eq {Γ : Context} {t : Term} {a : Ty}
    (h : LongNormal Γ t a) : ∀ d : Typed Γ t a, normalize d = t := by
  exact LongNormal.rec
    (motive_1 := fun Γ t a _ => ∀ d : Typed Γ t a, normalize d = t)
    (motive_2 := fun Γ t a _ => ∀ d : Typed Γ t a,
      ∃ fam : Nat → Term, d.eval (reflectedEnv Γ) = reflect a fam ∧ fam Γ.length = t)
    (fun _ ih d => by
      obtain ⟨fam,e,he⟩ := ih d
      simp only [normalize,e,quote_reflect_base]
      exact he)
    (fun {_Γ} {a} {_b} {_t} _ ih d => by
      cases d with
      | lam d =>
        unfold normalize
        rw [quote]
        change Term.lam a (quote _ (d.eval ((reflectedEnv _).cons a
          (reflect a (fun k => .bound (k - (_Γ.length+1)))))) (_Γ.length+1)) = _
        rw [reflectedEnv_extend]
        exact congrArg (Term.lam a) (ih d))
    (fun {Γ} {i} {a} ht d => by
      cases d
      refine ⟨fun n => .bound (n - (Γ.length-i)),rfl,?_⟩
      have hi := (List.getElem?_eq_some_iff.mp ht).1
      have eq : Γ.length - (Γ.length - i) = i := by omega
      exact congrArg Term.bound eq)
    (fun Γ v d => by
      cases d
      exact ⟨fun _ => .free v,rfl,rfl⟩)
    (fun Γ v d => by
      cases d
      exact ⟨fun _ => .const v,rfl,rfl⟩)
    (fun {Γ} {_f} {_x} {a} {b} hf hx ihf ihx d => by
      cases d with
      | app f x =>
        have eq := Option.some.inj (x.hasType.symm.trans hx.hasType)
        cases eq
        obtain ⟨fam,e,he⟩ := ihf f
        refine ⟨fun n => .app (fam n) (quote a (x.eval (reflectedEnv Γ)) n),?_,?_⟩
        · change f.eval (reflectedEnv Γ) (x.eval (reflectedEnv Γ)) = _
          rw [e,reflect]
        · change Term.app (fam Γ.length) (normalize x) = _
          rw [he]
          exact congrArg (Term.app _) (ihx x))
    h


/-- A typing derivation is transported by a typed binder renaming. -/
@[expose] def Typed.rename {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (Δ : Context) (ρ : BinderMap) (h : ρ.typed Γ Δ) :
    Typed Δ (t.renameBound ρ) a :=
  match d with
  | .bound ht => .bound (h _ _ ht)
  | .free _ v => .free Δ v
  | .const _ v => .const Δ v
  | .lam body => .lam (body.rename (_ :: Δ) ρ.lift (ρ.lift_typed _ Δ _ h))
  | .app f x => .app (f.rename Δ ρ h) (x.rename Δ ρ h)

/-- Environments agree at all valid indices under a typed renaming. -/
@[expose] def SemEnv.agrees {Γ Δ : Context} (env : SemEnv Γ) (env' : SemEnv Δ)
    (ρ : BinderMap) (h : ρ.typed Γ Δ) : Prop :=
  ∀ i a (ht : Γ[i]? = some a), env i a ht = env' (ρ i) a (h i a ht)

theorem SemEnv.agrees_cons {Γ Δ : Context} {env : SemEnv Γ} {env' : SemEnv Δ}
    {ρ : BinderMap} (h : ρ.typed Γ Δ) (he : env.agrees env' ρ h)
    (a : Ty) (x : SemVal a) :
    (env.cons a x).agrees (env'.cons a x) ρ.lift (ρ.lift_typed Γ Δ a h) := by
  intro i b ht
  cases i with
  | zero => rfl
  | succ i => exact he i b ht

theorem Typed.eval_rename {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (Δ : Context) (ρ : BinderMap) (h : ρ.typed Γ Δ)
    (env : SemEnv Γ) (env' : SemEnv Δ) (he : env.agrees env' ρ h) :
    (d.rename Δ ρ h).eval env' = d.eval env := by
  induction d generalizing Δ ρ with
  | bound ht => exact (he _ _ ht).symm
  | free _ _ | const _ _ => rfl
  | lam body ih =>
    funext x
    exact ih _ _ _ _ _ (SemEnv.agrees_cons h he _ x)
  | app f x ihf ihx =>
    change ((f.rename Δ ρ h).eval env') ((x.rename Δ ρ h).eval env') =
      f.eval env (x.eval env)
    rw [ihf Δ ρ h env env' he,ihx Δ ρ h env env' he]

theorem Typed.eval_congr {Γ : Context} {t u : Term} {a : Ty}
    (e : t = u) (d : Typed Γ t a) (d' : Typed Γ u a) (env : SemEnv Γ) :
    d.eval env = d'.eval env := by
  cases e
  rw [Typed.unique d d']

/-- Evaluation is unaffected by inserting a binder absent from the term. -/
theorem Typed.eval_shift_zero {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (b : Ty) (shifted : Typed (b :: Γ) (t.shift 0) a)
    (env : SemEnv Γ) (x : SemVal b) : shifted.eval (env.cons b x) = d.eval env := by
  have he : env.agrees (env.cons b x) (shiftMap 0) (shiftMap_zero_typed Γ b) := by
    intro i a ht
    change env i a ht = (env.cons b x) (shiftMap 0 i) a _
    simp only [shiftMap,Nat.not_lt_zero,ite_false]
    rfl
  have h := d.eval_rename (b :: Γ) (shiftMap 0) (shiftMap_zero_typed Γ b) env (env.cons b x) he
  exact (Typed.eval_congr (Term.shift_as_rename t 0) shifted (d.rename _ _ _) _).trans h


/-- Simultaneous substitution of bound indices by raw terms. -/
abbrev BoundSubst := Nat → Term

/-- Lift a simultaneous bound substitution beneath a fresh binder. -/
@[expose] def BoundSubst.lift (σ : BoundSubst) : BoundSubst
  | 0 => .bound 0
  | i+1 => (σ i).shift 0

/-- Apply a simultaneous capture-safe bound substitution. -/
@[expose] def Term.substIndices (σ : BoundSubst) : Term → Term
  | .bound i => σ i
  | .free v => .free v
  | .const c => .const c
  | .lam a t => .lam a (t.substIndices σ.lift)
  | .app f x => .app (f.substIndices σ) (x.substIndices σ)

/-- Typed simultaneous substitution recipes, indexed by their source and
target contexts. -/
abbrev BoundSubst.derivations (σ : BoundSubst) (Γ Δ : Context) :=
  ∀ i a, Γ[i]? = some a → Typed Δ (σ i) a

/-- Lift a typed substitution recipe using the verified typed weakening. -/
@[expose] def BoundSubst.liftDerivations {σ : BoundSubst} {Γ Δ : Context}
    (ds : σ.derivations Γ Δ) (a : Ty) : σ.lift.derivations (a :: Γ) (a :: Δ) :=
  fun i b ht => match i with
  | 0 => .bound ht
  | i+1 =>
    Typed.ofType (a :: Δ) ((σ i).shift 0) b
      (((σ i).typeOf_shift [] Δ a).trans (ds i b ht).hasType)

/-- Apply a typed simultaneous bound substitution to a typing derivation. -/
@[expose] def Typed.substIndices {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (Δ : Context) (σ : BoundSubst) (ds : σ.derivations Γ Δ) :
    Typed Δ (t.substIndices σ) a :=
  match d with
  | .bound ht => ds _ _ ht
  | .free _ v => .free Δ v
  | .const _ v => .const Δ v
  | .lam body => .lam (body.substIndices (_ :: Δ) σ.lift (σ.liftDerivations ds _))
  | .app f x => .app (f.substIndices Δ σ ds) (x.substIndices Δ σ ds)

/-- Substitution recipes are semantically realized by a pair of environments. -/
@[expose] def SemEnv.realizes {Γ Δ : Context} {σ : BoundSubst}
    (ds : σ.derivations Γ Δ) (env : SemEnv Γ) (env' : SemEnv Δ) : Prop :=
  ∀ i a (ht : Γ[i]? = some a), env i a ht = (ds i a ht).eval env'

theorem SemEnv.realizes_cons {Γ Δ : Context} {σ : BoundSubst}
    (ds : σ.derivations Γ Δ) (env : SemEnv Γ) (env' : SemEnv Δ)
    (h : SemEnv.realizes ds env env') (a : Ty) (v : SemVal a) :
    SemEnv.realizes (σ.liftDerivations ds a) (env.cons a v) (env'.cons a v) := by
  intro i b ht
  cases i with
  | zero => rfl
  | succ i =>
    change env i b ht =
      (Typed.ofType (a :: Δ) ((σ i).shift 0) b _).eval (env'.cons a v)
    rw [Typed.eval_shift_zero (ds i b ht)]
    exact h i b ht

theorem Typed.eval_substIndices {Γ : Context} {t : Term} {a : Ty}
    (d : Typed Γ t a) (Δ : Context) (σ : BoundSubst) (ds : σ.derivations Γ Δ)
    (env : SemEnv Γ) (env' : SemEnv Δ) (he : SemEnv.realizes ds env env') :
    (d.substIndices Δ σ ds).eval env' = d.eval env := by
  induction d generalizing Δ σ with
  | bound ht => exact (he _ _ ht).symm
  | free _ _ | const _ _ => rfl
  | lam body ih =>
    funext x
    exact ih _ _ _ _ _ (SemEnv.realizes_cons ds env env' he _ x)
  | app f x ihf ihx =>
    change ((f.substIndices Δ σ ds).eval env') ((x.substIndices Δ σ ds).eval env') =
      f.eval env (x.eval env)
    rw [ihf Δ σ ds env env' he,ihx Δ σ ds env env' he]

/-- Single-index replacement as a simultaneous substitution that removes
the replaced binder and lowers all higher indices. -/
@[expose] def replaceIndex (k : Nat) (u : Term) : BoundSubst :=
  fun i => if i < k then .bound i else if i = k then u else .bound (i-1)

theorem replaceIndex_lift (k : Nat) (u : Term) :
    (replaceIndex k u).lift = replaceIndex (k+1) (u.shift 0) := by
  funext i
  cases i with
  | zero => simp [BoundSubst.lift,replaceIndex]
  | succ i =>
    by_cases lt : i < k
    · have h : i+1 < k+1 := by omega
      simp [BoundSubst.lift,replaceIndex,lt,h,Term.shift]
    · by_cases eq : i = k
      · subst i
        simp [BoundSubst.lift,replaceIndex]
      · have h : ¬ i+1 < k+1 := by omega
        have e : i-1+1 = i := by omega
        simp [BoundSubst.lift,replaceIndex,lt,eq,h,Term.shift,e]

theorem Term.substBound_as_indices (t u : Term) (k : Nat) :
    t.substBound k u = t.substIndices (replaceIndex k u) := by
  induction t generalizing u k with
  | bound i | free i | const i => rfl
  | lam a t ih => simp [Term.substBound,Term.substIndices,replaceIndex_lift,ih]
  | app f x ihf ihx => simp [Term.substBound,Term.substIndices,ihf,ihx]

/-- Single-index replacement at zero using a typed argument and the
identity on the remaining context indices. -/
@[expose] def replaceZeroDerivations {Γ : Context} {a : Ty} {u : Term}
    (d : Typed Γ u a) : (replaceIndex 0 u).derivations (a :: Γ) Γ :=
  fun i b ht => match i with
  | 0 => (Option.some.inj ht : a = b) ▸ d
  | _i+1 => .bound ht

theorem replaceZero_realizes {Γ : Context} {a : Ty} {u : Term}
    (d : Typed Γ u a) (env : SemEnv Γ) :
    SemEnv.realizes (replaceZeroDerivations d) (env.cons a (d.eval env)) env := by
  intro i b ht
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj ht
    cases eq
    rfl
  | succ i => rfl

theorem Typed.eval_substBound_zero {Γ : Context} {a b : Ty} {t u : Term}
    (d : Typed (a :: Γ) t b) (arg : Typed Γ u a)
    (result : Typed Γ (t.substBound 0 u) b) (env : SemEnv Γ) :
    result.eval env = d.eval (env.cons a (arg.eval env)) := by
  let ds := replaceZeroDerivations arg
  have he := d.eval_substIndices Γ (replaceIndex 0 u) ds _ env (replaceZero_realizes arg env)
  exact (Typed.eval_congr (Term.substBound_as_indices t u 0) result
    (d.substIndices Γ _ ds) env).trans he


/-- The evaluation model respects every generating βη contraction,
including compatible contraction under an abstraction or application. -/
theorem BetaEtaStep.eval_eq {t u : Term} (h : BetaEtaStep t u) :
    ∀ (Γ : Context) (a : Ty) (dt : Typed Γ t a) (du : Typed Γ u a)
      (env : SemEnv Γ), dt.eval env = du.eval env := by
  induction h with
  | beta a body arg =>
    intro Γ b dt du env
    cases dt with
    | app f x =>
      cases f with
      | lam db =>
        exact (Typed.eval_substBound_zero db x du env).symm
  | eta a f =>
    intro Γ ty dt du env
    cases dt with
    | lam d =>
      cases d with
      | app df dx =>
        cases dx with
        | bound ht =>
          have eq : _ = a := Option.some.inj ht.symm
          cases eq
          funext x
          have h := Typed.eval_shift_zero du a df env x
          change df.eval (env.cons a x) x = du.eval env x
          rw [h]
  | lam h ih =>
    intro Γ ty dt du env
    cases dt with
    | lam dt =>
      cases du with
      | lam du =>
        funext x
        exact ih _ _ dt du _
  | left h ih =>
    intro Γ b dt du env
    cases dt with
    | app f x =>
      cases du with
      | app g x' =>
        have eq := Option.some.inj (x.hasType.symm.trans x'.hasType)
        cases eq
        change f.eval env (x.eval env) = g.eval env (x'.eval env)
        rw [ih _ _ f g env,Typed.unique x x']
  | right h ih =>
    intro Γ b dt du env
    cases dt with
    | app f x =>
      cases du with
      | app f' y =>
        have eq := Ty.arr.inj (Option.some.inj (f.hasType.symm.trans f'.hasType))
        cases eq.1
        change f.eval env (x.eval env) = f'.eval env (y.eval env)
        rw [ih _ _ x y env,Typed.unique f f']

/-- The evaluation model identifies any two terms related by the paper's
typed βη conversion, not just single contractions. -/
theorem Conv.eval_eq {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u) :
    ∀ (dt : Typed Γ t a) (du : Typed Γ u a) (env : SemEnv Γ),
      dt.eval env = du.eval env := by
  induction h with
  | step _ _ h => exact h.eval_eq Γ a
  | refl _ =>
    intro dt du env
    rw [Typed.unique dt du]
  | symm _ ih =>
    intro dt du env
    exact (ih du dt env).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro dt dw env
    let du := Typed.ofType Γ _ a h₁.typed.2
    exact (ih₁ dt du env).trans (ih₂ du dw env)

/-- Quotation of the semantic model is invariant under typed βη conversion. -/
theorem Conv.normalize_eq {Γ : Context} {a : Ty} {t u : Term} (h : Conv Γ a t u)
    (dt : Typed Γ t a) (du : Typed Γ u a) : normalize dt = normalize du := by
  unfold normalize
  rw [h.eval_eq dt du (reflectedEnv Γ)]

/-- η-long β-normal representatives of a typed βη equivalence are unique.
This establishes the inversion principle needed for leastness, without
assuming confluence or importing a normalization oracle. -/
theorem LongNormal.unique_of_conv {Γ : Context} {a : Ty} {t u : Term}
    (ht : LongNormal Γ t a) (hu : LongNormal Γ u a) (h : Conv Γ a t u) : t = u := by
  let dt := Typed.ofType Γ t a ht.hasType
  let du := Typed.ofType Γ u a hu.hasType
  exact (ht.normalize_eq dt).symm.trans ((h.normalize_eq dt du).trans (hu.normalize_eq du))

end Papers.higher_order_pattern_anti_unification
