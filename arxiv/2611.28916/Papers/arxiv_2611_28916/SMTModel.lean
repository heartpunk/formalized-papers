module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”,
arXiv:2611.28916v1 (21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the SMT
semantics and encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeBase

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## Query guards and a total model of guarded function equations

At the expression boundary we use the normalized SMT values of `EncodeBase`.
The generated equations of §6.4 give no constraints on calls outside their
domain beyond agreement with the corresponding uninterpreted symbol. The
construction below works for every interpretation of those symbols.
-/

open Enc

/-- Appendix C.4, at a normalized valuation. A defined payload of MaybeVal
is itself a well-formed source value, even without a type in the environment. -/
@[expose] def Guard (D : Decl) (τ : Option Ty) (u : U) : Prop :=
  ∃ r : Option V, Equiv r u ∧ (∀ t, τ = some t → ∃ v, r = some v ∧ HasType D v t) ∧
    ∀ v, r = some v → HasType D v .dyn

/-- A representable argument tuple of a declared logical function. -/
@[expose] def InDomain (D : Decl) (f : String) (us : List U) : Prop :=
  ∃ ts τ vs, D.func f = some (ts, τ) ∧ Args D vs ts ∧ us = vs.map U.rep

/-- Eliminate the wrappers on an argument vector. -/
@[expose] def unpack (us : List U) : Option (List V) :=
  us.mapM fun u => match u with
    | .rep v => some v
    | _ => none

/-- Unpacking an encoded tuple recovers its full list, including the nullary case. -/
theorem unpack_rep (vs : List V) : unpack (vs.map U.rep) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [unpack, List.mapM_cons] at ih ⊢; simp [ih]

/-- The source interpretation extended by failure on non-representable arguments.
Validity in §4.4 supplies the terminating, partial interpretation in `D.call`. -/
@[expose] noncomputable def graph (D : Decl) (f : String) (us : List U) : Option V := by
  classical
  exact if InDomain D f us then (unpack us).bind (D.call f) else none

/-- The extension preserves the interpretation at every declared source argument. -/
theorem graph_rep {D : Decl} {f : String} {ts : List Ty} {τ : Ty} {vs : List V}
    (hf : D.func f = some (ts, τ)) (hv : Args D vs ts) :
    graph D f (vs.map U.rep) = D.call f vs := by
  have dom : InDomain D f (vs.map U.rep) := ⟨ts, τ, vs, hf, hv, rfl⟩
  simp [graph, dom, unpack_rep]

/-- §6.4 equations at normalized arguments. The precondition is false outside
the representability guards. The else branch always uses the fallback symbol. -/
@[expose] def Guarded (D : Decl) (A : Model) : Prop :=
  ∀ f us, A.pre f us = (graph D f us).isSome ∧
    A.apply f us = ((graph D f us).map U.rep).getD (A.fallback f us)

/-- Background semantics on normalized SMT inputs. The first conjunct makes
the defined-call contract available to the expression encoder. -/
@[expose] def Theory (D : Decl) (A : Model) : Prop :=
  Satisfies D A ∧ Guarded D A

/-- The guarded equations imply both clauses used to encode function calls. -/
theorem Guarded.satisfies {D : Decl} {A : Model} (h : Guarded D A) :
    Satisfies D A := by
  intro f ts τ vs hf hv
  obtain ⟨pre, app⟩ := h f (vs.map U.rep)
  rw [graph_rep hf hv] at pre app
  refine ⟨by rw [pre], ?_⟩
  intro v eq
  rw [app, eq]
  rfl

/-- Choose any total fallback and selector defaults. Only defined calls
are constrained by the source program. -/
@[expose] noncomputable def totalize (D : Decl) (fallback : String → List U → U)
    (arbitrary : Option Ty → U) : Model where
  pre f us := (graph D f us).isSome
  apply f us := ((graph D f us).map U.rep).getD (fallback f us)
  fallback := fallback
  arbitrary := arbitrary

/-- Every choice gives a model of the normalized background theory. -/
theorem totalize_theory (D : Decl) (fallback : String → List U → U)
    (arbitrary : Option Ty → U) : Theory D (totalize D fallback arbitrary) := by
  have h : Guarded D (totalize D fallback arbitrary) := fun _ _ => ⟨rfl, rfl⟩
  exact ⟨h.satisfies, h⟩

/-- Lemma 6.5 at the normalized interface. The source context is supplied
extensionally. The model chooses a fixed default on every unspecified input. -/
theorem model_exists (D : Decl) : ∃ A : Model, Theory D A :=
  ⟨_, totalize_theory D (fun _ _ => .extra 0) (fun _ => .extra 0)⟩

/-- Non-representable arguments do not force any defining body, even when
its encoded test would hold on out-of-domain values. -/
theorem guarded_fallback {D : Decl} {A : Model} (h : Theory D A) {f : String}
    {us : List U} (bad : ¬ InDomain D f us) :
    A.pre f us = false ∧ A.apply f us = A.fallback f us := by
  obtain ⟨p, a⟩ := h.2 f us
  simp [graph, bad] at p a
  exact ⟨p, a⟩

/-- §6.4's unguarded recursive definition has no model at any integer input. -/
theorem inconsistent (f : Int → Int) (x : Int) : f x ≠ f x + 1 := by omega

/-- Guarding by a test that is false for all naturals can still be inconsistent
on the full integer carrier if the representability conjunct is dropped. -/
theorem negative_test : ¬ ∃ f : Int → Int, ∀ x, x < 0 → f x = f x + 1 := by
  rintro ⟨f, h⟩
  exact inconsistent f (-1) (h (-1) (by decide))

end Papers.arxiv_2611_28916.SMT
