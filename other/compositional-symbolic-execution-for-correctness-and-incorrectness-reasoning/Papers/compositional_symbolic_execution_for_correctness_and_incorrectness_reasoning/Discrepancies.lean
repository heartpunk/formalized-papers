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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

/-- Closed terms make the examples independent of any freshness convention. -/
@[expose] def emptyState : State := ⟨fun _ => none, fun _ => none⟩

/-- An empty implementation context suffices. -/
@[expose] def noFunctions : Context := fun _ => none

/-- Deallocation of a missing address. -/
@[expose] def freeZero : Cmd := .atom (.free (.lit (.nat 0)))

/-- Payload for the two incompatible spellings in A.2 and B.2. -/
@[expose] def missingZero (tag : String) : State :=
  put emptyState "err" (.list [.str tag, .str (Expr.text (.lit (.nat 0))), .nat 0])

/-- Concrete deallocation records MissingCell. -/
theorem free_concrete :
    Run .printed noFunctions freeZero emptyState .miss (missingZero "MissingCell") :=
  .atom (w := .null) rfl

/-- Every concrete deallocation of this address has the A.2 diagnostic. -/
theorem free_concrete_only {t : State}
    (h : Run .printed noFunctions freeZero emptyState .miss t) :
    t = missingZero "MissingCell" := by
  cases h with
  | atom hv =>
    change some (Outcome.miss, missingZero "MissingCell") = some (.miss, t) at hv
    exact (congrArg Prod.snd (Option.some.inj hv)).symm

/-- B.2 Free-Err-Missing instead records MissingNegCell on the same heap. -/
theorem free_symbolic :
    ∃ Q, Trace .printed noFunctions freeZero (ground emptyState) .miss Q ∧
      Q.run [] = some (missingZero "MissingNegCell") := by
  exact ⟨_, .fixed rfl ⟨[], missingZero "MissingNegCell", rfl⟩, rfl⟩

/-- This branch is forced, for all extensions of the empty interpretation. -/
theorem free_symbolic_only {t : State} {Q : Path} {ε : Env}
    (h : Trace .printed noFunctions freeZero (ground emptyState) .miss Q)
    (hm : Q.run ε = some t) : t = missingZero "MissingNegCell" := by
  cases h with
  | fixed _ _ =>
    change some (missingZero "MissingNegCell") = some t at hm
    exact (Option.some.inj hm).symm
  | choice hc _ _ => contradiction

/-- The stores can be told apart by reading err, without comparing syntax or path conditions. -/
theorem tags_differ : missingZero "MissingCell" ≠ missingZero "MissingNegCell" := by
  intro h
  have he := congrArg (fun s => s.sto "err") h
  change some (Val.list [.str "MissingCell", .str (Expr.text (.lit (.nat 0))), .nat 0]) =
    some (Val.list [.str "MissingNegCell", .str (Expr.text (.lit (.nat 0))), .nat 0]) at he
  have htag : "MissingCell" = "MissingNegCell" := by injection he; grind
  exact (by decide : "MissingCell" ≠ "MissingNegCell") htag

/-- The literal A.2/B.2 completion of the paper's omitted deallocation clauses refutes both
halves of Theorem 1, since the conclusion compares whole states, including err. -/
theorem theorem1_appendix :
    ¬ OX .printed noFunctions freeZero (ground emptyState) ∧
    ¬ UX .printed noFunctions freeZero (ground emptyState) := by
  constructor
  · intro h
    obtain ⟨Q, ε, _, ht, hm⟩ := h (fun o Q => Trace .printed noFunctions freeZero
      (ground emptyState) o Q) (fun _ _ => Iff.rfl) [] _ _ _ rfl free_concrete
    exact tags_differ (free_symbolic_only ht hm)
  · intro h
    obtain ⟨Q, ht, hm⟩ := free_symbolic
    obtain ⟨s, hs, hr⟩ := h _ _ _ _ ht hm
    change some emptyState = some s at hs
    cases hs
    exact tags_differ (free_concrete_only hr).symm

/-- Address zero is absent, and the second expression is undefined. -/
@[expose] def badMutation : Cmd := .atom (.mutate (.lit (.nat 0)) (.var "x"))

/-- Mutate-Err-Val-2 changes the outcome itself. The A.2 rule requires a live cell before
reporting a failure of the right-hand side, so no concrete error outcome exists. -/
theorem mutation_appendix :
    ¬ UX .printed noFunctions badMutation (ground emptyState) := by
  intro h
  let t := put emptyState "err" (evalError (.var "x"))
  have hv : ∃ Q, Trace .printed noFunctions badMutation (ground emptyState) .err Q ∧
      Q.run [] = some t := ⟨_, .extra rfl ⟨[], t, rfl⟩, rfl⟩
  obtain ⟨Q, hq, ht⟩ := hv
  obtain ⟨s, hs, hr⟩ := h _ _ _ _ hq ht
  change some emptyState = some s at hs
  cases hs
  cases hr with
  | atom hv =>
    change some (Outcome.miss, missingZero "MissingCell") = some (.err, t) at hv
    cases hv

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
