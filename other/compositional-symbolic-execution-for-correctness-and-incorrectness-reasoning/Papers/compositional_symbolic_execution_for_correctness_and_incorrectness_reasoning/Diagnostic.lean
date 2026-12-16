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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Language

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

private theorem written (s : State) (v : Val) :
    ∃ w, (put s "err" v).sto "err" = some w := ⟨v, rfl⟩

private theorem access_records {s t : State} {e : Expr} {tag : String}
    {next : Nat → Val → Outcome × State}
    (branch : ∀ n v, next n v = (.err, t) → ∃ w, t.sto "err" = some w)
    (h : access s e tag next = (.err, t)) : ∃ w, t.sto "err" = some w := by
  unfold access at h
  split at h
  · cases h
    exact written _ _
  · split at h
    · cases h
    · cases h
      exact written _ _
    · exact branch _ _ h
  · cases h
    exact written _ _

private theorem atom_records {s t : State} {a : Atom} {w : Val}
    (h : a.step .repaired s w = some (.err, t)) : ∃ v, t.sto "err" = some v := by
  cases a <;> simp only [Atom.step] at h
  case lookup => exact access_records (by intro n v he; cases he) (Option.some.inj h)
  case free => exact access_records (by intro n v he; cases he) (Option.some.inj h)
  case mutate =>
    apply access_records _ (Option.some.inj h)
    intro n v he
    split at he <;> cases he
    exact written _ _
  case new =>
    split at h
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h
      cases he
    · cases h
  all_goals first | (split at h <;> cases h <;> exact written _ _) | cases h

private theorem records {p : Policy} {γ : Core.Context} {cmd : Cmd} {s t : State}
    {o : Outcome} (run : Run p γ cmd s o t) (he : o = .err) : ∃ v, t.sto "err" = some v := by
  induction run with
  | atom h => rw [he] at h; exact atom_records h
  | next _ _ _ ih | stop _ _ ih | branch _ _ ih => exact ih he
  | badCall | badTest => exact written _ _
  | @call x f args s t u z r o d _ _ hl ih =>
    subst o
    cases r with
    | ok =>
      simp only [leave] at hl
      split at hl <;> cases hl
      exact written _ _
    | err =>
      cases hl
      exact ih rfl
    | miss | abort => cases hl

/-- All concrete language errors under either call convention store a diagnostic.
In particular, restoring the caller's locals preserves the callee's error value. -/
theorem error_set {p : Policy} {γ : Core.Context} {cmd : Cmd} {s t : State}
    (run : Run p γ cmd s .err t) : ∃ v, t.sto "err" = some v :=
  records run rfl

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
