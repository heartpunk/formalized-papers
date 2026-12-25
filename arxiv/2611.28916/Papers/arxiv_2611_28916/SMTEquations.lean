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

public import Papers.arxiv_2611_28916.SMTModel
public import Papers.arxiv_2611_28916.FrontDataBridge
public import Papers.arxiv_2611_28916.EncodeSound
public import Papers.arxiv_2611_28916.EncodeTyping

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## The generated logical function equations (§6.4 and Lemma 6.5)

We first fix the interpretation independently of the translation. Correctness
of the encoder then applies even to recursive calls in the precondition and
body. The result includes the actual packets emitted for each expression.
-/

open Enc

/-- The source syntax used by the encoder for a logical function definition. -/
structure Definition where
  /-- Formal parameters in declaration order. -/
  names : List String
  /-- The expression after 'when'. -/
  pre : Expr
  /-- The defining expression. -/
  body : Expr

/-- Close the parameter context, leaving all other variables unbound. -/
@[expose] def parameters {α : Type} (d : Definition) (xs : List α) : String → Option α :=
  bindMany (fun _ => none) d.names xs

/-- Interpret the simultaneous parameter binding in the target language. -/
@[expose] def inputs (d : Definition) (us : List U) : Enc.Valuation :=
  fun x => (parameters d us x).getD .absent

/-- The same formal parameters carry related source and target values. -/
theorem inputs_rep (d : Definition) (vs : List V) (x : String) :
    Equiv (parameters d vs x) (inputs d (vs.map U.rep) x) := by
  unfold Equiv inputs parameters
  induction d.names generalizing vs with
  | nil => cases vs <;> rfl
  | cons y ys ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      by_cases eq : x = y
      · simp [bindMany, eq, embed]
      · simp [bindMany, eq, ih]

/-- Link the expression syntax to the partial source denotation. A valid
definition never fails inside its precondition. Evaluating its body outside
the precondition is unnecessary. -/
@[expose] def Denotes (D : Decl) (F : String → Definition) : Prop :=
  ∀ f ts t, D.func f = some (ts, t) → ∀ vs, Args D vs ts →
    let θ := parameters (F f) vs
    (Enc.eval D θ (F f).pre = some (.bool true) ↔ (D.call f vs).isSome = true) ∧
    ∀ v, D.call f vs = some v → Enc.eval D θ (F f).body = some v

/-- The consistent typing assumption of §6.4. -/
@[expose] def ConsistentDefinitions (D : Decl) (F : String → Definition) : Prop :=
  ∀ f ts t, D.func f = some (ts, t) →
    let T := parameters (F f) ts
    Typed D T (F f).pre .bool ∧ Typed D T (F f).body t

/-- The precondition retains the representability and precondition guards.
The defining 'ite' uses the value channel alone for the body. -/
@[expose] def Equations (D : Decl) (A : Model) (d : Definition) (f : String)
    (p b : Packet) : Prop :=
  ∀ us, let ρ := inputs d us
        (A.pre f us = true ↔ InDomain D f us ∧ Passes D A ρ p ∧
          Enc.Term.run D A ρ p.body = .rep (.bool true)) ∧
        A.apply f us = if A.pre f us then Enc.Term.run D A ρ b.body else A.fallback f us

/-- Every declared function has two successful translations and satisfies both equations. -/
@[expose] def Generated (D : Decl) (F : String → Definition) (A : Model) : Prop :=
  ∀ f ts t, D.func f = some (ts, t) →
    let T := parameters (F f) ts
    ∃ p b, encodeAs D T (F f).pre .bool = some p ∧ encodeAs D T (F f).body t = some b ∧
      Equations D A (F f) f p b

variable {D : Decl} {A : Model} {F : String → Definition}

/-- Verification of both equations, including on non-representable inputs. -/
theorem Theory.equations (h : Theory D A) (gd : Good D) (src : Denotes D F)
    {f : String} {ts : List Ty} {t : Ty} (hf : D.func f = some (ts, t))
    {p b : Packet}
    (pre : encodeAs D (parameters (F f) ts) (F f).pre .bool = some p)
    (body : encodeAs D (parameters (F f) ts) (F f).body t = some b) :
    Equations D A (F f) f p b := by
  intro us
  by_cases dom : InDomain D f us
  · obtain ⟨ts', t', vs, hf', hv, rfl⟩ := dom
    rw [hf] at hf'
    cases hf'
    have ok : InDomain D f (vs.map U.rep) := ⟨_, _, _, hf, hv, rfl⟩
    have ht : Models D (parameters (F f) ts) (parameters (F f) vs) :=
      bind_models (T := fun _ => none) (θ := fun _ => none) (fun _ _ e => nomatch e) _ hv
    have hl : Legal D (parameters (F f) vs) :=
      extend_legal (θ := fun _ => none) (fun _ _ e => nomatch e) _ _ (args_legal hv)
    obtain ⟨hp, hb⟩ := src f ts t hf vs hv
    obtain ⟨gp, ga⟩ := h.2 f (vs.map U.rep)
    rw [graph_rep hf hv] at gp ga
    have he := inputs_rep (F f) vs
    constructor
    · rw [gp, and_iff_right ok, ← bool_iff gd h.1 ht hl he pre]
      exact hp.symm
    · rw [ga, gp]
      cases call : D.call f vs with
      | none => rfl
      | some v =>
        have val := (requested_iff gd h.1 ht hl he (of_encode body)).mp
          ⟨hb v call, gd.call _ _ _ _ _ hf hv call⟩
        exact val.2.symm
  · obtain ⟨hp, ha⟩ := guarded_fallback h dom
    simp [dom, hp, ha]

/-- Consistent typing supplies the actual packets via Theorem 6.1. -/
theorem Theory.generated (h : Theory D A) (gd : Good D) (src : Denotes D F)
    (typed : ConsistentDefinitions D F) : Generated D F A := by
  intro f ts t hf
  obtain ⟨p, hp⟩ := total (typed f ts t hf).1
  obtain ⟨b, hb⟩ := total (typed f ts t hf).2
  exact ⟨p, b, hp, hb, h.equations gd src hf hp hb⟩

/-- Lemma 6.5 for a consistently typed presentation of the source denotation. -/
theorem model_equations (gd : Good D) (src : Denotes D F)
    (typed : ConsistentDefinitions D F) :
    ∃ A, Theory D A ∧ Generated D F A := by
  obtain ⟨A, h⟩ := model_exists D
  exact ⟨A, h, h.generated gd src typed⟩

open Front.Data

/-- The denotation of recursive source functions is obtained from validity.
The expression presentation still has to denote that same source program. -/
theorem frontend_model {Ψ : Functions D} (h : Valid Ψ) (wf : WellFormed Ψ)
    (src : Denotes (backend h) F) (typed : ConsistentDefinitions (backend h) F) :
    ∃ A, Theory (backend h) A ∧ Generated (backend h) F A ∧
      ∀ f ts t vs, (backend h).func f = some (ts, t) → Args (backend h) vs ts →
        (A.pre f (vs.map U.rep) = true ↔ PreTrue Ψ f vs) := by
  obtain ⟨A, ha, eq⟩ := model_equations (good h wf) src typed
  refine ⟨A, ha, eq, ?_⟩
  intro f ts t vs hf hv
  exact (ha.1 f ts t vs hf hv).1.trans (admissible h f vs)

end Papers.arxiv_2611_28916.SMT
