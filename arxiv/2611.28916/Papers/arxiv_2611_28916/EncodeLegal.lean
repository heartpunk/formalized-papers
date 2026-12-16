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

public section

namespace Papers.arxiv_2611_28916.Enc

variable {D : Decl} {θ : Env} {v : V}

/-- A simultaneous extension by legal values preserves environment legality. -/
theorem extend_legal (hl : Legal D θ) (xs : List String) (vs : List V)
    (all : ∀ w ∈ vs, HasType D w .dyn) : Legal D (bindMany θ xs vs) := by
  induction xs generalizing vs with
  | nil => exact hl
  | cons x xs ih =>
    cases vs with
    | nil => exact hl
    | cons a vs =>
      intro y w eq
      simp only [bindMany] at eq
      split at eq
      · cases eq
        exact all _ (.head _)
      · exact ih vs (fun z hz => all z (.tail _ hz)) y w eq

/-- All fields of a well-typed constructor are legal values. -/
theorem args_legal {vs : List V} {ts : List Ty} (h : Args D vs ts) :
    ∀ w ∈ vs, HasType D w .dyn := by
  cases h with
  | nil => simp
  | cons hv hs =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | m
    · exact .dyn hv
    · exact args_legal hs w m

/-- First-match binding preserves legality for either kind of pattern. -/
theorem bind_legal (hl : Legal D θ) {d : String} (hv : HasType D v (.adt d))
    {p : Pattern} {ρ : Env} (h : p.bind θ v = some ρ) : Legal D ρ := by
  cases p with
  | var x =>
    rw [Pattern.bind] at h
    cases h
    exact extend_legal hl _ _ (fun w hw => by rw [List.mem_singleton.mp hw]; exact .dyn hv)
  | ctor c xs =>
    cases hv with
    | ctor _ _ hvs =>
      rw [Pattern.bind] at h
      split at h
      · cases h
        exact extend_legal hl _ _ (args_legal hvs)
      · contradiction

/-- Select the first matching arm, passing on a legal environment. -/
theorem select_legal {d : String} {a : V} (hl : Legal D θ) (ha : HasType D a (.adt d))
    {bs : List (Pattern × Expr)}
    (ih : ∀ b ∈ bs, ∀ ρ w, Legal D ρ → eval D ρ b.2 = some w → HasType D w .dyn)
    (h : select θ a (bs.map fun b => (b.1, fun ρ => eval D ρ b.2)) = some v) :
    HasType D v .dyn := by
  induction bs with
  | nil => cases h
  | cons b bs recStep =>
    rw [List.map_cons, select] at h
    split at h
    · exact recStep (fun c hc => ih c (.tail _ hc)) h
    · rename_i eq
      exact ih b (.head _) _ _ (bind_legal hl ha eq) h

/-- Successful monadic evaluation of a list yields only legal elements. -/
theorem map_legal {es : List Expr} {vs : List V}
    (ih : ∀ e ∈ es, ∀ w, eval D θ e = some w → HasType D w .dyn)
    (h : es.mapM (eval D θ) = some vs) : ∀ w ∈ vs, HasType D w .dyn := by
  induction es generalizing vs with
  | nil =>
    cases h
    simp
  | cons e es recStep =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨a, ha, xs, hs, eq⟩ := h
    cases eq
    intro w hw
    rcases List.mem_cons.mp hw with rfl | m
    · exact ih e (.head _) _ ha
    · exact recStep (fun b hb => ih b (.tail _ hb)) hs w m

/-- Successful evaluation lies in the source carrier. In particular, subsumption
to Val cannot introduce malformed data at the encoding boundary. -/
theorem eval_legal {e : Expr} (hd : Good D) (hl : Legal D θ) (h : eval D θ e = some v) :
    HasType D v .dyn := by
  induction θ, e using eval.induct D generalizing v with
  | case1 _ _ hv =>
    rw [eval, ite_eq_left hv] at h
    cases h
    exact hv
  | case2 _ _ hv => simp [eval, hv] at h
  | case3 θ x => exact hl x _ (by simpa only [eval] using h)
  | case4 θ op e ih =>
    rw [eval] at h
    obtain ⟨a, ha, r⟩ := Option.bind_eq_some_iff.mp h
    exact .dyn (unary_types (ih hl ha) r).2
  | case5 θ op e f ih ik =>
    rw [eval] at h
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, r⟩ := Option.bind_eq_some_iff.mp rest
    exact .dyn (binary_types (ih hl ha) (ik hl hb) r).2.2
  | case6 | case7 =>
    rw [eval] at h
    cases h
    exact .dyn .bool
  | case8 θ f es _ =>
    rw [eval] at h
    obtain ⟨⟨ts, t⟩, hf, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, _, r⟩ := Option.bind_eq_some_iff.mp rest
    split at r
    · exact .dyn (hd.call _ _ _ _ _ hf (by assumption) r)
    · contradiction
  | case9 θ c es _ =>
    rw [eval] at h
    obtain ⟨⟨ts, d⟩, hc, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, _, r⟩ := Option.bind_eq_some_iff.mp rest
    split at r
    · cases r
      exact .dyn (.ctor (hd.ctor _ _ _ hc).1 hc (by assumption))
    · contradiction
  | case10 θ es ih =>
    rw [eval] at h
    obtain ⟨vs, hs, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact .dyn (.list (t := .dyn) trivial (map_legal (fun e he _ => ih e he hl) hs))
  | case11 θ e d bs _ ih =>
    rw [eval] at h
    obtain ⟨a, _, r⟩ := Option.bind_eq_some_iff.mp h
    split at r
    · rename_i ha
      exact select_legal hl ha (fun b hb ρ _ => ih b hb ρ) r
    · contradiction

end Papers.arxiv_2611_28916.Enc
