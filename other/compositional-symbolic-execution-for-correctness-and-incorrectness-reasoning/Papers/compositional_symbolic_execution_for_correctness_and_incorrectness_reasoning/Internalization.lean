module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Synthesis
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Diagnostic

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Synthesis

open Core

/-- Compiled command for synthesis, including evaluation of the return expression. -/
@[expose] def program (f : Impl) : Cmd := .seq f.body (.atom (.assign "ret" f.result))

/-- D.1's defined-return condition at successful bodies reached from the *strengthened*
precondition. Faulting bodies do not evaluate their return expression. -/
@[expose] def Safe (d : Preds) (p : Policy) (γ : Core.Context)
    (f : Impl) (q : Spec) (g : Candidate) : Prop :=
  ∀ e h t, (Verify.seed (Verify.body p γ f) q).pc e → g.pre d q e h →
    Run p γ f.body
      ⟨Verify.entry (Verify.body p γ f) q ((Verify.seedSub q).val e), h⟩ .ok t →
    ∃ v, f.result.eval t.sto = some v

/-- The internal success assertion retains the entire final store and evaluates E
there. An internal fault instead exports the diagnostic from err. -/
@[expose] def exports (f : Impl) (o : Outcome) (internal external : Store) : Prop :=
  ∃ v, external (Verify.observe o) = some v ∧
    ((o = .ok ∧ f.result.eval internal = some v) ∨ (o = .err ∧ internal "err" = some v))

/-- External incorrectness specification. Every model of the projected existential
postcondition is witnessed by an input and a full, local execution of the *body*.
The heap in the internal postcondition is exactly the external one. -/
@[expose] def Internal (d : Preds) (p : Policy) (γ : Core.Context)
    (f : Impl) (q : Spec) (g : Candidate) (xs : List Nat) : Prop :=
  ∀ e σ, g.post d q xs e σ → (Verify.seed (Verify.body p γ f) q).pc e ∧
    ∃ h u, g.pre d q e h ∧
      Run p γ f.body ⟨Verify.entry (Verify.body p γ f) q ((Verify.seedSub q).val e), h⟩
        g.outcome ⟨u, σ.heap⟩ ∧ exports f g.outcome u σ.sto

variable {d : Preds} {p : Policy} {γ : Core.Context} {f : Impl} {q : Spec}
  {g : Candidate} {xs : List Nat}

/-- D.1 internalization from validity of the compiled sequence. No assertion about
the correctness of the original unstrengthened candidate is needed. -/
theorem internalize (defined : Safe d p γ f q g)
    (done : final g.outcome) (valid : g.valid d q (Verify.body p γ f) xs) :
    Internal d p γ f q g xs := by
  intro e σ hp
  obtain ⟨seed, h, u, pre, run, eqs⟩ := valid e σ hp
  refine ⟨seed, ?_⟩
  change Run p γ (program f) _ _ _ at run
  generalize ho : g.outcome = o at run eqs done ⊢
  cases run with
  | next hb ret =>
    obtain ⟨v, hv⟩ := defined e h _ seed pre hb
    cases ret with
    | atom hstep =>
      simp [Atom.step, hv] at hstep
      obtain ⟨rfl, eq⟩ := hstep
      have ret' := congrArg State.sto eq
      have heap := congrArg State.heap eq
      refine ⟨h, _, pre, ?_, v, ?_, .inl ⟨rfl, hv⟩⟩
      · rw [← heap]
        exact hb
      · apply eqs _ rfl
        change (State.sto ⟨u, σ.heap⟩) "ret" = some v
        rw [← ret']
        rfl
  | stop hne hb =>
    have he := done.resolve_left hne
    rw [he] at hb eqs ⊢
    obtain ⟨v, hv⟩ := error_set hb
    exact ⟨h, u, pre, hb, v, eqs _ rfl v hv, .inr ⟨rfl, hv⟩⟩

end Synthesis

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
