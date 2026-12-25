module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation formalizes the mathematical definitions and proofs.
Provided without warranties or author endorsement. See README.md for details.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeOps

public import Papers.arxiv_2611_28916.EncodeUses

public section

namespace Papers.arxiv_2611_28916.Enc

variable {D : Decl} {A : Model} {θ : Env} {ρ : Valuation} {T : Ctx}

/-- Cast each actual argument to the formal sort, accumulating all tests. -/
theorem actuals (xs : List Item)
    (h : ∀ x ∈ xs, Visit D θ (xs.map Prod.fst) x.1 → Exact D A ρ x.2.2 (eval D θ x.1))
    (vs : List V) :
    (xs.map arg).mapM (fun p => (p.out D A ρ).read) = some vs ↔
      (xs.map Prod.fst).mapM (eval D θ) = some vs ∧ Args D vs (xs.map (·.2.1)) := by
  induction xs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact iff_of_true rfl ⟨rfl, .nil⟩
    | cons => simp
  | cons x xs ih =>
    have hx := h x (.head _) .head
    have rest {v} (ev : eval D θ x.1 = some v) :=
      ih (fun a ha visit => h a (.tail _ ha) (.tail ev visit))
    simp only [List.map_cons, arg, List.mapM_cons, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq]
    rw [hx.cast]
    constructor
    · rintro ⟨v, hv, vs, hs, rfl⟩
      obtain ⟨ev, tv⟩ := project_some.mp hv
      obtain ⟨es, ts⟩ := (rest ev vs).mp hs
      exact ⟨⟨v, ev, vs, es, rfl⟩, .cons tv ts⟩
    · rintro ⟨⟨v, hv, vs, hs, rfl⟩, ty⟩
      cases ty with
      | cons tv ts => exact ⟨v, project_some.mpr ⟨hv, tv⟩, vs, (rest hv vs).mpr ⟨hs, ts⟩, rfl⟩

/-- Wrapper coercions in list construction leave the normalized payloads intact. -/
theorem items (xs : List (Expr × Packet))
    (h : ∀ x ∈ xs, Visit D θ (xs.map Prod.fst) x.1 → Exact D A ρ x.2 (eval D θ x.1)) :
    (xs.map (fun x => asTy x.2 .dyn)).mapM (fun p => (p.out D A ρ).read) =
      (xs.map Prod.fst).mapM (eval D θ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mapM_cons, (h x (.head _) .head).wrap]
    cases hx : eval D θ x.1 with
    | none => rfl
    | some v => rw [ih (fun a ha visit => h a (.tail _ ha) (.tail hx visit))]

/-- An admissible call agrees with the source denotation. If the call is
inadmissible, no choice of the fallback value can supply a witness. -/
theorem invoke_agree {f : String} {t : Ty} {vs : List V}
    (hm : (A.pre f (vs.map U.rep) = true ↔ (D.call f vs).isSome) ∧
      ∀ v, D.call f vs = some v → A.apply f (vs.map U.rep) = U.rep v) :
    (Out.invoke A f t (some vs)).read = D.call f vs := by
  obtain ⟨pre, body⟩ := hm
  cases hc : D.call f vs with
  | none =>
    apply Out.read_false
    intro h
    have := pre.mp h
    simp [hc] at this
  | some v =>
    apply (Out.read_some _ _).mpr
    exact ⟨pre.mpr (by simp [hc]), body _ hc⟩

/-- Simultaneous substitution of fields preserves the type context. -/
theorem bind_models (ht : Models D T θ) (xs : List String) {vs : List V} {ts : List Ty}
    (a : Args D vs ts) : Models D (bindMany T xs ts) (bindMany θ xs vs) := by
  induction xs generalizing vs ts with
  | nil => cases a <;> exact ht
  | cons x xs ih =>
    cases a with
    | nil => exact ht
    | cons hv tail =>
      intro y t h
      by_cases eq : y = x
      · simp [bindMany, eq] at h ⊢; subst t; exact hv
      · simp only [bindMany, ite_eq_right eq] at h ⊢
        exact ih tail y t h

/-- Binding a constructor matched by a valid pattern extends the source typing. -/
theorem branch_models {d : String} {p : Pattern} {v : V} {η : Env}
    (ht : Models D T θ) (hv : HasType D v (.adt d))
    (m : p.bind θ v = some η) : Models D (branchCtx D T d p) η := by
  cases p with
  | var x =>
    cases m
    exact bind_models ht [x] (.cons hv .nil)
  | ctor k xs =>
    cases hv with
    | @ctor _ c vs ts _ decl a =>
      simp [Pattern.bind] at m
      obtain ⟨⟨rfl, _⟩, rfl⟩ := m
      simp only [branchCtx, decl, Option.map_some, Option.getD_some]
      exact bind_models ht xs a

/-- A target binding updates precisely the variables updated on the source side. -/
theorem bind_agree (he : ∀ x, Equiv (θ x) (ρ x)) (xs : List String) (vs : List V)
    (x : String) :
    Equiv (bindMany θ xs vs x)
      (((bindMany (fun _ => none) xs vs x).map U.rep).getD (ρ x)) := by
  induction xs generalizing vs with
  | nil => cases vs <;> exact he x
  | cons k xs ih =>
    cases vs with
    | nil => exact he x
    | cons v vs =>
      by_cases e : x = k
      · simp [bindMany, e, Equiv, embed]
      · simp only [bindMany, ite_eq_right e]; exact ih vs

/-- Both encodings inspect the same outer constructor and bind related payloads. -/
theorem pattern_agree (he : ∀ x, Equiv (θ x) (ρ x)) (p : Pattern) (v : V) :
    (p.bind θ v = none ∧ p.assign ρ v = none) ∨
      ∃ η ρ', p.bind θ v = some η ∧ p.assign ρ v = some ρ' ∧
        ∀ x, Equiv (η x) (ρ' x) := by
  cases p with
  | var x =>
    right
    refine ⟨_, _, rfl, rfl, fun y => ?_⟩
    by_cases e : y = x
    · simp [bindMany, e, Equiv, embed]
    · simp [bindMany, e]; exact he y
  | ctor c xs =>
    cases v with
    | ctor d k vs =>
      simp only [Pattern.bind, Pattern.assign]
      split
      · exact .inr ⟨_, _, rfl, rfl, bind_agree he xs vs⟩
      · exact .inl ⟨rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩

end Papers.arxiv_2611_28916.Enc
