module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
negative typing rules. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeExpr

/-! # Ill typing (Appendix C.6, Theorem 6.4)

The negative judgement has its own rules. Its conclusion excludes a given result type
even for terms that have no positive typing derivation.
-/

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Appendix C.6. The only proper subtype steps are widening to Val and
widening the element type of a list. -/
inductive SubTy : Ty → Ty → Prop where
  | refl {τ} : SubTy τ τ
  | top {τ} : SubTy τ .dyn
  | list {τ σ} : SubTy τ σ → SubTy (.list τ) (.list σ)

section

variable {D : Decl} {T T' : Ctx} {θ : Env} {σ τ ξ : Ty} {v : V}

/-- Transitivity is admissible for the printed subtyping rules. -/
theorem SubTy.trans (h : SubTy σ τ) (k : SubTy τ ξ) : SubTy σ ξ := by
  induction k generalizing σ with
  | refl => exact h
  | top => exact .top
  | list _ ih =>
    cases h with
    | refl => exact .list (ih .refl)
    | list h' => exact .list (ih h')

/-- The paper's disjointness test means that the intersection is empty. -/
@[expose] def Apart (D : Decl) (σ τ : Ty) : Prop :=
  ∀ v, HasType D v σ → HasType D v τ → False

/-- Disjointness is symmetric. -/
theorem Apart.symm (h : Apart D σ τ) : Apart D τ σ :=
  fun x hx hy => h x hy hx

/-- Weaken a typing environment by deleting entries. -/
@[expose] def Extends (T' T : Ctx) : Prop :=
  ∀ x τ, T x = some τ → T' x = some τ

/-- A valuation for the larger typing environment works for the smaller one. -/
theorem Models.weaken (m : Models D T' θ) (ext : Extends T' T) : Models D T θ :=
  fun x t hx => m x t (ext x t hx)

/-- Widening preserves well-formedness, including when the list is empty. -/
theorem SubTy.wf (h : SubTy σ τ) (hs : Wf D σ) : Wf D τ := by
  induction h with
  | refl => exact hs
  | top => trivial
  | list _ ih => exact ih hs

/-- The subtype relation implies semantic inclusion. -/
theorem SubTy.widen (h : SubTy σ τ) (hv : HasType D v σ) : HasType D v τ := by
  induction h generalizing v with
  | refl => exact hv
  | top => exact .dyn hv
  | list h' ih =>
    cases hv with
    | listArgs hw ht => exact .list (h'.wf hw) (fun x hx => ih (Args.replicate.mp ht x hx))

/-- Natural numbers and Booleans have disjoint interpretations. -/
theorem nat_apart_bool (D : Decl) : Apart D .nat .bool := by
  intro x hx hy
  cases hx
  cases hy

/-- In contrast, list types over well-formed element types always share the empty list. -/
theorem lists_overlap (hs : Wf D σ) (ht : Wf D τ) :
    ¬ Apart D (.list σ) (.list τ) := by
  intro h
  exact h (.list []) (.list hs (by simp)) (.list ht (by simp))

/-- Recover the type of an argument at a specified position in a successful application. -/
private theorem args_positions {vs : List V} {ts : List Ty} (h : Args D vs ts) :
    vs.length = ts.length ∧
    ∀ (i : Nat) x t, vs[i]? = some x → ts[i]? = some t → HasType D x t := by
  induction vs generalizing ts with
  | nil =>
    cases h
    exact ⟨rfl, fun _ _ _ hx => by simp at hx⟩
  | cons v vs ih =>
    cases h with
    | cons hv ha =>
      obtain ⟨len, pos⟩ := ih ha
      refine ⟨congrArg Nat.succ len, ?_⟩
      rintro (_ | i) x t hx ht
      · cases hx
        cases ht
        exact hv
      · exact pos i x t hx ht

/-- Successful evaluation of an argument vector preserves positions and arity. -/
private theorem mapM_positions {α β : Type} {f : α → Option β} {es : List α} {vs : List β}
    (h : es.mapM f = some vs) :
    es.length = vs.length ∧
    ∀ (i : Nat) e, es[i]? = some e → ∃ v, vs[i]? = some v ∧ f e = some v := by
  induction es generalizing vs with
  | nil =>
    cases h
    exact ⟨rfl, fun i _ he => by simp at he⟩
  | cons a es ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws, hw, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨len, pos⟩ := ih hw
    refine ⟨congrArg Nat.succ len, ?_⟩
    rintro (_ | i) e he
    · cases he
      exact ⟨v, rfl, hv⟩
    · exact pos i e he

end

/-- Appendix C.6. The negative rules exclude every result in the stated type.
Constructor and function argument failures use the same position in both vectors. -/
inductive Ill (D : Decl) (T : Ctx) : Expr → Ty → Prop where
  | sub {e σ τ} : Ill D T e σ → SubTy τ σ → Ill D T e τ
  | lit {v σ τ} : HasType D v σ → Apart D σ τ → Ill D T (.lit v) τ
  | var {x σ τ} : T x = some σ → Apart D σ τ → Ill D T (.var x) τ
  | ctorMissing {c es} : D.ctor c = none → Ill D T (.ctor c es) .dyn
  | ctorArity {c es ts d} : D.ctor c = some (ts, d) → List.length es ≠ ts.length →
      Ill D T (.ctor c es) .dyn
  | ctorArg {c es ts d e τ} {i : Nat} : D.ctor c = some (ts, d) →
      (es : List Expr)[i]? = some e → ts[i]? = some τ → Ill D T e τ →
      Ill D T (.ctor c es) .dyn
  | ctorApart {c es ts d τ} : D.ctor c = some (ts, d) → Apart D (.adt d) τ →
      Ill D T (.ctor c es) τ
  | list {e es τ} : e ∈ es → Ill D T e τ → Ill D T (.list es) (.list τ)
  | appMissing {f es} : D.func f = none → Ill D T (.app f es) .dyn
  | appArity {f es ts σ} : D.func f = some (ts, σ) → List.length es ≠ ts.length →
      Ill D T (.app f es) .dyn
  | appArg {f es ts σ e τ} {i : Nat} : D.func f = some (ts, σ) →
      (es : List Expr)[i]? = some e → ts[i]? = some τ → Ill D T e τ →
      Ill D T (.app f es) .dyn
  | appApart {f es ts σ τ} : D.func f = some (ts, σ) → Apart D σ τ →
      Ill D T (.app f es) τ

variable {D : Decl} {T T' : Ctx} {θ : Env} {e : Expr} {τ : Ty} {v : V}

/-- Recording additional types preserves an existing negative derivation. -/
theorem Ill.weaken (h : Ill D T e τ) (ext : Extends T' T) : Ill D T' e τ := by
  induction h with
  | sub _ le ih => exact .sub ih le
  | lit ht bad => exact .lit ht bad
  | var hx bad => exact .var (ext _ _ hx) bad
  | ctorMissing hx => exact .ctorMissing hx
  | ctorArity hx hl => exact .ctorArity hx hl
  | ctorArg hx he ht _ ih => exact .ctorArg hx he ht ih
  | ctorApart hx bad => exact .ctorApart hx bad
  | list he _ ih => exact .list he ih
  | appMissing hx => exact .appMissing hx
  | appArity hx hl => exact .appArity hx hl
  | appArg hx he ht _ ih => exact .appArg hx he ht ih
  | appApart hx bad => exact .appApart hx bad

/-- Inversion on constructor evaluation, separating declaration lookup from argument checks. -/
private theorem ctor_success {c : String} {es : List Expr}
    (hv : eval D θ (.ctor c es) = some v) :
    ∃ ts d vs, D.ctor c = some (ts, d) ∧ es.mapM (eval D θ) = some vs ∧
      Args D vs ts ∧ v = .ctor d c vs := by
  rw [eval] at hv
  obtain ⟨⟨ts, d⟩, h, h'⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨vs, ev, hv'⟩ := Option.bind_eq_some_iff.mp h'
  refine ⟨ts, d, vs, h, ev, ?_⟩
  split at hv'
  · exact ⟨by assumption, (Option.some.inj hv').symm⟩
  · contradiction

/-- Inversion on logical calls. The precondition is enforced by the source denotation. -/
private theorem app_success {f : String} {es : List Expr}
    (hv : eval D θ (.app f es) = some v) :
    ∃ ts t vs, D.func f = some (ts, t) ∧ es.mapM (eval D θ) = some vs ∧
      Args D vs ts ∧ D.call f vs = some v := by
  rw [eval] at hv
  obtain ⟨⟨ts, t⟩, h, h'⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨vs, ev, hv'⟩ := Option.bind_eq_some_iff.mp h'
  refine ⟨ts, t, vs, h, ev, ?_⟩
  split at hv'
  · exact ⟨by assumption, hv'⟩
  · contradiction

/-- Theorem 6.4. Any successful evaluation in a model of the typing environment
lies outside the excluded type. Failure requires no conclusion about a value. -/
theorem ill_sound (hd : Good D) (hT : Models D T θ) (hi : Ill D T e τ)
    (hv : eval D θ e = some v) : ¬ HasType D v τ := by
  induction hi generalizing v with
  | sub _ le ih => exact fun ht => ih hv (le.widen ht)
  | lit ht bad =>
    rw [eval, ite_eq_left (HasType.dyn ht)] at hv
    cases hv
    exact bad _ ht
  | var hx bad =>
    obtain ⟨w, hw, ht⟩ := hT _ _ hx
    rw [eval, hw] at hv
    cases hv
    exact bad _ ht
  | ctorMissing hx =>
    obtain ⟨_, _, _, h, _⟩ := ctor_success hv
    rw [hx] at h
    contradiction
  | ctorArity hx hl =>
    obtain ⟨_, _, _, h, ev, ha, _⟩ := ctor_success hv
    cases Option.some.inj (h.symm.trans hx)
    exact (hl ((mapM_positions ev).1.trans (args_positions ha).1)).elim
  | ctorArg hx he ht _ ih =>
    obtain ⟨_, _, _, h, ev, ha, _⟩ := ctor_success hv
    cases Option.some.inj (h.symm.trans hx)
    obtain ⟨w, hw, ew⟩ := (mapM_positions ev).2 _ _ he
    exact (ih ew ((args_positions ha).2 _ _ _ hw ht)).elim
  | ctorApart hx bad =>
    obtain ⟨_, _, _, h, _, ha, rfl⟩ := ctor_success hv
    cases Option.some.inj (h.symm.trans hx)
    exact bad _ (.ctor (hd.ctor _ _ _ h).1 h ha)
  | list he _ ih =>
    rw [eval] at hv
    obtain ⟨vs, ev, eq⟩ := Option.bind_eq_some_iff.mp hv
    cases eq
    obtain ⟨i, hx⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨w, hw, ew⟩ := (mapM_positions ev).2 _ _ hx
    intro type
    cases type with
    | listArgs _ all => exact ih ew (Args.replicate.mp all w (List.mem_iff_getElem?.mpr ⟨i, hw⟩))
  | appMissing hx =>
    obtain ⟨_, _, _, h, _⟩ := app_success hv
    rw [hx] at h
    contradiction
  | appArity hx hl =>
    obtain ⟨_, _, _, h, ev, ha, _⟩ := app_success hv
    cases Option.some.inj (h.symm.trans hx)
    exact (hl ((mapM_positions ev).1.trans (args_positions ha).1)).elim
  | appArg hx he ht _ ih =>
    obtain ⟨_, _, _, h, ev, ha, _⟩ := app_success hv
    cases Option.some.inj (h.symm.trans hx)
    obtain ⟨w, hw, ew⟩ := (mapM_positions ev).2 _ _ he
    exact (ih ew ((args_positions ha).2 _ _ _ hw ht)).elim
  | appApart hx bad =>
    obtain ⟨_, _, _, h, _, ha, call⟩ := app_success hv
    cases Option.some.inj (h.symm.trans hx)
    exact bad _ (hd.call _ _ _ _ _ h ha call)

/-- The first branch of checkSat may reject a Boolean query without asking the solver. -/
theorem ill_not_true (hd : Good D) (hi : Ill D T e .bool) :
    ¬ ∃ θ, Models D T θ ∧ eval D θ e = some (.bool true) := by
  rintro ⟨θ, hT, hv⟩
  exact ill_sound hd hT hi hv .bool

/-- A single natural element rules out the type List(Bool), even though the two
list types overlap at the empty list. -/
theorem list_nat_ill_bool (D : Decl) (T : Ctx) (n : Nat) (es : List Expr) :
    Ill D T (.list (.lit (.nat n) :: es)) (.list .bool) :=
  .list List.mem_cons_self (.lit .nat (nat_apart_bool D))

/-- Widening a list with natural elements uses both covariance and top. -/
theorem widen_nat_list (hv : HasType D v (.list .nat)) : HasType D v (.list .dyn) :=
  (SubTy.list .top).widen hv

end Papers.arxiv_2611_28916.Enc
