module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
scope of logical variables. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeExpr

/-! # Free logical variables (Appendix C.4)

The top-level representability guards need only mention the typing environment
and variables free in the query. Branch bindings are local to their own arms.
-/

public section

namespace Papers.arxiv_2611_28916.Enc

/-- A variable pattern binds its scrutinee and a constructor binds its fields. -/
@[expose] def Pattern.binders : Pattern → List String
  | .var x => [x]
  | .ctor _ xs => xs

/-- The occurrences of free variables, allowing repetitions. -/
@[expose] def fv : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .un _ e | .test e _ | .isCtor e _ => fv e
  | .bin _ e f => fv e ++ fv f
  | .app _ es | .ctor _ es | .list es => es.flatMap (fun e => fv e)
  | .matchE e _ bs => fv e ++ bs.flatMap (fun b =>
      (fv b.2).filter (fun x => decide (x ∉ b.1.binders)))
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | skip
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    cases b
    simp at *
    omega

variable {D : Decl} {θ η : Env}

/-- Matching a vector of binders makes a branch independent of their old values. -/
private theorem update_agree {xs : List String} {vs : List V} {x : String}
    (len : xs.length = vs.length) (h : x ∉ xs → θ x = η x) :
    bindMany θ xs vs x = bindMany η xs vs x := by
  induction xs generalizing vs with
  | nil =>
    cases vs
    · exact h (by simp)
    · contradiction
  | cons y ys ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      by_cases eq : x = y
      · simp [bindMany, eq]
      · simp only [bindMany, ite_eq_right eq]
        apply ih (Nat.succ.inj len)
        exact fun n => h (by simp [eq, n])

/-- Pointwise agreement on argument expressions preserves the whole evaluation. -/
private theorem vector_agree {es : List Expr}
    (h : ∀ e ∈ es, eval D θ e = eval D η e) :
    es.mapM (eval D θ) = es.mapM (eval D η) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.mapM_cons, List.mapM_cons, h e List.mem_cons_self,
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]

/-- Select the first matching branch in both environments. Earlier failed
matches do not bind variables in the remaining branches. -/
private theorem select_agree (v : V) {bs : List (Pattern × Expr)}
    (h : ∀ b ∈ bs, ∀ {ρ κ : Env}, (∀ x ∈ fv b.2, ρ x = κ x) →
      eval D ρ b.2 = eval D κ b.2)
    (free : ∀ b ∈ bs, ∀ x ∈ fv b.2, x ∉ b.1.binders → θ x = η x) :
    select θ v (bs.map fun b => (b.1, fun ρ => eval D ρ b.2)) =
      select η v (bs.map fun b => (b.1, fun ρ => eval D ρ b.2)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem b ha))
      (fun a ha => free a (List.mem_cons_of_mem b ha))
    have body := @h b List.mem_cons_self
    have ext := free b List.mem_cons_self
    rcases b with ⟨p, e⟩
    cases p with
    | var x =>
      simp only [List.map_cons, select, Pattern.bind]
      apply body
      exact fun y hy => update_agree rfl (ext y hy)
    | ctor c xs =>
      cases v with
      | ctor d k vs =>
        by_cases hc : c = k ∧ xs.length = vs.length
        · simp only [List.map_cons, select, Pattern.bind, ite_eq_left hc]
          apply body
          exact fun y hy => update_agree hc.2 (ext y hy)
        · simp only [List.map_cons, select, Pattern.bind, ite_eq_right hc]
          exact rest
      | _ => exact rest

/-- Logical evaluation depends only on the free variables of the expression.
Agreement covers failure as well as successful evaluation. -/
theorem eval_agree {e : Expr} (h : ∀ x ∈ fv e, θ x = η x) :
    eval D θ e = eval D η e := by
  induction e using fv.induct generalizing θ η with
  | case1 => rw [eval, eval]
  | case2 x => rw [eval, eval]; exact h x (by simp [fv])
  | case3 _ _ ih | case4 _ _ ih | case5 _ _ ih =>
    rw [fv] at h
    rw [eval, eval, ih h]
  | case6 _ _ _ left right =>
    rw [fv] at h
    rw [eval, eval, left (fun x hx => h x (List.mem_append_left _ hx)),
      right (fun x hx => h x (List.mem_append_right _ hx))]
  | case7 _ es ih | case8 _ es ih | case9 es ih =>
    rw [fv] at h
    have ha := vector_agree (D := D) (θ := θ) (η := η) (es := es)
      (fun e he => ih e he (fun x hx => h x (List.mem_flatMap.mpr ⟨e, he, hx⟩)))
    rw [eval, eval, ha]
  | case10 e d bs scrutinee arms =>
    rw [fv] at h
    rw [eval, eval, scrutinee (fun x hx => h x (List.mem_append_left _ hx))]
    apply Option.bind_congr
    intro v _
    split
    · refine select_agree v (fun b hb => arms b hb) ?_
      intro b hb x hx no
      exact h x (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨b, hb, List.mem_filter.mpr ⟨hx, decide_eq_true no⟩⟩))
    · rfl

end Papers.arxiv_2611_28916.Enc
