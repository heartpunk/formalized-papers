module

/- Source paper attribution (adapted work):
Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen,
“Compositional Correctness and Completeness for Symbolic Partial Order Reduction”,
CONCUR 2023, article 9. https://doi.org/10.4230/LIPIcs.CONCUR.2023.9
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties.
This AI-assisted adaptation gives Lean definitions, proofs and checks. No endorsement
by the authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_por.Printed

public section

namespace Papers.compositional_symbolic_por

/-! ## A separate continuation reading of Corollaries 2.14 and 5.2

The printed equalities are preserved in `Printed`. Here we start at the
incoming concrete store and apply only the new part of a symbolic computation.
For POR we first recover an equivalent direct trace since the chosen
representative need not literally extend the incoming trace.
-/

namespace Continuation

variable {s r : Stmt} {v : Val} {t t' : Sym} {u : Con}

/-- A direct step extends its incoming trace by zero or one event. -/
theorem step {s r : Stmt} {t w : Sym} (h : SStep s t r w) :
    w = t ∨ ∃ a, w = t.snoc a := by
  cases h with
  | ctx _ head =>
    cases head <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The concrete syntax of a direct symbolic trace records its prefix. -/
theorem suffix (h : Run SStep s t r t') : ∃ z, t' = t.cat z := by
  induction h with
  | refl => exact ⟨.empty, rfl⟩
  | snoc _ last ih =>
    obtain ⟨z, rfl⟩ := ih
    rcases step last with same | ⟨a, ha⟩
    · exact ⟨z, same⟩
    · exact ⟨.snoc z a, ha⟩

/-- Concretize a concatenation by threading the first valuation into the suffix. -/
theorem realize_cat (v : Val) (t z : Sym) :
    realize v (subst (t.cat z)) = realize (realize v (subst t)) (subst z) := by
  induction z with
  | empty =>
    funext x
    rfl
  | snoc z e ih =>
    cases e with
    | test => exact ih
    | write w =>
      unfold subst at *
      simp only [Trace.cat, finalSub, realize_set, ih]

/-- Direct correctness for an arbitrary reachable or abstracted prefix.
Only the substitution of the suffix is applied to the incoming store. -/
theorem direct (h : Run SStep s t r t') (a : Abstracts v t u) (ok : Feasible v t') :
    ∃ z u', t' = t.cat z ∧ Run (CStep v) s u r u' ∧
      finalVal v u' = realize (finalVal v u) (subst z) := by
  obtain ⟨z, rfl⟩ := suffix h
  obtain ⟨u', run, matchEnd⟩ := direct_correct h a ok
  exact ⟨z, u', rfl, run, by rw [matchEnd.2, a.2, realize_cat]⟩

/-- Under POR, the result is equivalent to a trace with the original prefix.
The concrete computation obtained for that representative is itself a POR run. -/
theorem reduced (h : Run SPOR s t r t') (a : Abstracts v t u) (ok : Feasible v t') :
    ∃ z u', SEq t' (t.cat z) ∧ Run (CPOR v) s u r u' ∧
      finalVal v u' = realize (finalVal v u) (subst z) := by
  obtain ⟨w, run, eq⟩ := symbolic_por_runs.toDirect (.refl _) h trivial
  obtain ⟨z, q, rfl, concrete, value⟩ := direct run a ((eq.path v).mp ok)
  obtain ⟨u', reducedRun, eq'⟩ := (concrete_por_runs v).toReduced (.refl _) concrete trivial
  exact ⟨z, u', eq, reducedRun, (eq'.store v).symm.trans value⟩

end Continuation

end Papers.compositional_symbolic_por
