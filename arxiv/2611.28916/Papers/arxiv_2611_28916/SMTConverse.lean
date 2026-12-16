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

public import Papers.arxiv_2611_28916.SMTEquations

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## From generated equations to defined calls (§§6.4–6.5)

The induction is on source calls, traversing the body only for a call whose
source precondition holds. It needs agreement just at calls made by the current
expression. In particular, none of the unrestricted fallback values can affect
the result of a successful source call.
-/

open Enc

/-- A callee precedes a caller when the latter's precondition or enabled
body consults it. Both argument lists are checked at their declared types. -/
@[expose] def Dependency (D : Decl) (F : String → Definition)
    (callee caller : String × List V) : Prop :=
  ∃ ts t us u, D.func caller.1 = some (ts, t) ∧ Args D caller.2 ts ∧
    D.func callee.1 = some (us, u) ∧ Args D callee.2 us ∧
    let θ := parameters (F caller.1) caller.2
    Uses D θ (F caller.1).pre callee.1 callee.2 ∨
      (D.call caller.1 caller.2).isSome = true ∧ Uses D θ (F caller.1).body callee.1 callee.2

variable {D : Decl} {A : Model} {F : String → Definition}

/-- The converse obligation before adding the dependency induction hypothesis.
Denotation alone specifies results, without specifying the source call tree. -/
@[expose] def ConverseObligation (D : Decl) (F : String → Definition) : Prop :=
  Good D → Denotes D F → ConsistentDefinitions D F →
    ∀ A, Generated D F A → Satisfies D A

/-- A nullary self-call in an enabled body rules out the auxiliary premise,
even when the denotation of that body agrees with the function on every input. -/
theorem self_call_obstruction {f : String} {t : Ty}
    (decl : D.func f = some ([], t))
    (enabled : (D.call f []).isSome = true) (body : (F f).body = .app f []) :
    ¬ WellFounded (Dependency D F) := by
  have loop : Dependency D F (f, []) (f, []) := by
    refine ⟨[], t, [], t, decl, .nil, decl, .nil, Or.inr ⟨enabled, ?_⟩⟩
    rw [body]
    exact .call rfl
  intro wf
  have ir : ∀ c, ¬ Dependency D F c c := by
    intro c
    induction c using wf.induction with
    | h c ih => exact fun edge => ih c edge edge
  exact ir _ loop

/-- Agreement at a single argument tuple, the induction motive for generated equations. -/
@[expose] def AgreesAt (D : Decl) (A : Model) (c : String × List V) : Prop :=
  ∀ ts t, D.func c.1 = some (ts, t) → Args D c.2 ts →
    (A.pre c.1 (c.2.map U.rep) = true ↔ (D.call c.1 c.2).isSome = true) ∧
    ∀ v, D.call c.1 c.2 = some v → A.apply c.1 (c.2.map U.rep) = U.rep v

/-- Every normalized model of the emitted equations has the call semantics
used by expression soundness, assuming well-founded source evaluation. -/
theorem Generated.satisfies (gen : Generated D F A) (gd : Good D) (src : Denotes D F)
    (wf : WellFounded (Dependency D F)) : Satisfies D A := by
  suffices all : ∀ c, AgreesAt D A c from
    fun f ts t vs hf hv => all (f, vs) ts t hf hv
  intro c
  induction c using wf.induction with
  | h c ih =>
    rcases c with ⟨f, vs⟩
    intro ts t hf hv
    change D.func f = some (ts, t) at hf
    change Args D vs ts at hv
    obtain ⟨p, b, hp, hb, eq⟩ := gen f ts t hf
    obtain ⟨pre, body⟩ := eq (vs.map U.rep)
    obtain ⟨ok, success⟩ := src f ts t hf vs hv
    have dom : InDomain D f (vs.map U.rep) := ⟨_, _, _, hf, hv, rfl⟩
    have ht : Models D (parameters (F f) ts) (parameters (F f) vs) :=
      bind_models (T := fun _ => none) (θ := fun _ => none) (fun _ _ e => nomatch e) _ hv
    have hl : Legal D (parameters (F f) vs) :=
      extend_legal (θ := fun _ => none) (fun _ _ e => nomatch e) _ _ (args_legal hv)
    have he := inputs_rep (F f) vs
    have precalls : AgreesOn D A (parameters (F f) vs) (F f).pre := by
      intro g us u ws hg hw uses
      have dep : Dependency D F (g, ws) (f, vs) :=
        ⟨ts, t, us, u, hf, hv, hg, hw, .inl uses⟩
      exact ih (g, ws) dep us u hg hw
    have valid : A.pre f (vs.map U.rep) = true ↔ (D.call f vs).isSome = true := by
      rw [pre, and_iff_right dom, ← local_requested_iff gd precalls ht hl he (of_encode hp)]
      exact ⟨fun h => ok.mp h.1, fun h => ⟨ok.mpr h, .bool⟩⟩
    refine ⟨valid, ?_⟩
    intro v call
    change D.call f vs = some v at call
    have enabled : (D.call f vs).isSome = true := by rw [call]; rfl
    have bodycalls : AgreesOn D A (parameters (F f) vs) (F f).body := by
      intro g us u ws hg hw uses
      have dep : Dependency D F (g, ws) (f, vs) :=
        ⟨ts, t, us, u, hf, hv, hg, hw, .inr ⟨enabled, uses⟩⟩
      exact ih (g, ws) dep us u hg hw
    have value := (local_requested_iff gd bodycalls ht hl he (of_encode hb)).mp
      ⟨success v call, gd.call _ _ _ _ _ hf hv call⟩
    change A.apply f (vs.map U.rep) = U.rep v
    rw [body, ite_eq_left (valid.mpr enabled)]
    exact value.2

end Papers.arxiv_2611_28916.SMT
