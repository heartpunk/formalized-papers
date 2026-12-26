module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontDataLogic

public section

namespace Papers.arxiv_2611_28916.Front.Data

open Enc

/-! ## From the relational source context Ψ to the encoder's denotation -/

variable {D D' : Decl} {Ψ : Functions D}

/-- Changing function meanings leaves type well-formedness alone. -/
theorem wf_transfer (names : D.declared = D'.declared) {t : Ty} (wt : Wf D t) : Wf D' t := by
  induction t with
  | adt n =>
    change D'.declared n
    rw [← names]
    exact wt
  | list _ ih => exact ih wt
  | _ => trivial

/-- Type membership depends on the ADT signature, never on the choice of call evaluator. -/
theorem type_transfer (names : D.declared = D'.declared) (ctors : D.ctor = D'.ctor)
    {v : V} {t : Ty} (ht : HasType D v t) : HasType D' v t := by
  induction ht using HasType.rec (motive_2 := fun vs ts _ => Args D' vs ts) with
  | null => exact .null
  | bool => exact .bool
  | nat => exact .nat
  | rat => exact .rat
  | str => exact .str
  | listArgs wf _ ih => exact .listArgs (wf_transfer names wf) ih
  | ctor hd hc _ ih => exact .ctor (names ▸ hd) (ctors ▸ hc) ih
  | dyn _ ih => exact .dyn ih
  | nil => exact .nil
  | cons _ _ ih ik => exact .cons ih ik

/-- Interpreting logical calls at the raw-value interface. The old `D.call` is unused. -/
@[expose] noncomputable def denote (h : Valid Ψ) (f : String) (vs : List V) : Option V :=
  match vs.mapM (checked D) with
  | none => none
  | some xs => (eval h (expand Ψ f xs)).map Subtype.val

/-- The declaration table for §6, obtained by replacing the placeholder call operation. -/
@[expose] noncomputable def backend (h : Valid Ψ) : Decl :=
  { D with call := denote h }

/-- The application precondition includes declaration, argument typing and evaluation
of the user-specified precondition at the actual parameters. -/
@[expose] def PreTrue (Ψ : Functions D) (f : String) (vs : List V) : Prop :=
  ∃ F xs, Ψ f = some F ∧ vs.mapM (checked D) = some xs ∧
    Args D (xs.map Subtype.val) (F.params.map Prod.snd) ∧
    Eval (expand Ψ) (F.guard xs) (some (boolean true))

/-- An answer at the SMT-facing interface is equivalent to a successful derivation
at the source level. The body must produce this very result, at the declared type. -/
theorem call_iff (h : Valid Ψ) (f : String) (vs : List V) (v : V) :
    (backend h).call f vs = some v ↔
      ∃ F xs y, Ψ f = some F ∧ vs.mapM (checked D) = some xs ∧
        Args D (xs.map Subtype.val) (F.params.map Prod.snd) ∧
        Eval (expand Ψ) (F.guard xs) (some (boolean true)) ∧
        Eval (expand Ψ) (F.actual xs) (some y) ∧ HasType D y.val F.result ∧ y.val = v := by
  classical
  change denote h f vs = some v ↔ _
  constructor
  · intro got
    unfold denote at got
    split at got
    · contradiction
    · rename_i xs check
      obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.mp got
      have ans := (eval_iff h _ _).mp ey
      cases fn : Ψ f with
      | none =>
        have eq : expand Ψ f xs = .done none := by simp only [expand, fn]
        rw [eq] at ans
        cases ans
      | some F =>
        by_cases args : Args D (xs.map Subtype.val) (F.params.map Prod.snd)
        · obtain ⟨⟨r, hr⟩, b⟩ := h f F fn xs args
          by_cases hp : r = some (boolean true)
          · subst r
            obtain ⟨z, hz, ty⟩ := b hr
            have eq := Option.some.inj (ans.unique (success fn args hr hz ty))
            subst z
            exact ⟨F, xs, y, rfl, check, args, hr, hz, ty, rfl⟩
          · cases ans.unique (failure fn args hr hp)
        · have eq : expand Ψ f xs = .done none := by
            simp only [expand, fn, Func.expandAt, ite_eq_right args]
          rw [eq] at ans
          cases ans
  · rintro ⟨F, xs, y, fn, check, args, pre, body, ty, rfl⟩
    have eq := (eval_iff h _ _).mpr (success fn args pre body ty)
    simp only [denote, check, eq, Option.map_some]

/-- The encoder can use the precondition to guard a call without excluding any values. -/
theorem admissible (h : Valid Ψ) (f : String) (vs : List V) :
    ((backend h).call f vs).isSome = true ↔ PreTrue Ψ f vs := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, out⟩
    obtain ⟨F, xs, _, fn, check, args, guard, _⟩ := (call_iff h f vs v).mp out
    exact ⟨F, xs, fn, check, args, guard⟩
  · rintro ⟨F, xs, fn, check, args, guard⟩
    obtain ⟨y, body, ty⟩ := (h f F fn xs args).2 guard
    exact ⟨y.val, (call_iff h f vs _).mpr ⟨F, xs, y, fn, check, args, guard, body, ty, rfl⟩⟩

/-- A valid source context with well-formed signatures discharges the encoder's
function typing assumption. No postulate of logical function totality is added. -/
theorem good (h : Valid Ψ) (wf : WellFormed Ψ) : Good (backend h) := by
  constructor
  · intro c ts d hc
    exact ⟨(wf.names d).mpr ⟨c, ts, hc⟩, fun t ht =>
      wf_transfer (D := D) (D' := backend h) rfl (wf.ctor _ _ _ hc t ht)⟩
  · intro f ts t hf
    change D.func f = some (ts, t) at hf
    rw [wf.signature f] at hf
    obtain ⟨F, fn, eq⟩ := Option.map_eq_some_iff.mp hf
    cases eq
    obtain ⟨wt, wa⟩ := wf.types _ _ fn
    exact ⟨wf_transfer (D := D) (D' := backend h) rfl wt,
      fun a ha => wf_transfer (D := D) (D' := backend h) rfl (wa a ha)⟩
  · intro f ts t vs v hf _ out
    obtain ⟨F, _, y, fn, _, _, _, _, ty, rfl⟩ := (call_iff h f vs v).mp out
    change D.func f = some (ts, t) at hf
    rw [wf.signature f, fn, Option.map_some] at hf
    cases hf
    exact type_transfer (D := D) (D' := backend h) rfl rfl ty

end Papers.arxiv_2611_28916.Front.Data
