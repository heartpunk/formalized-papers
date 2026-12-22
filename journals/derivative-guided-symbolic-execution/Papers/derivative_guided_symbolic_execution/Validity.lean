module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Events
public import Papers.derivative_guided_symbolic_execution.Inclusion

public section

namespace Papers.derivative_guided_symbolic_execution
namespace Table

variable {W : Type}

/-- The validity test proposed below Lemma 6.4 (p. 50:25) using the same
constraint collection as Corollary 6.1. -/
@[expose] def projected (p l : Lit W Event) : Prop :=
  ∀ σ a b, constr [fun s e => ¬ p s e ∨ l s e] σ [(a, b)]

/-- A generated label on which the proposed check would compute the wrong
derivative. Function 1 makes the constraint valid for every argument and
return. Function 0 witnesses failure of inclusion even on unit arguments. -/
theorem validity_gap :
    let l : Lit Unit Event := fun _ e => e.fn = 1
    let r := RE.lit l
    let p := (next r).dual.1
    (p, RE.zero) ∈ (next r).total ∧ projected p l ∧ includes p l = false ∧
    ∀ bits : Lit Unit Event → Bool, (∀ q, bits q = true ↔ projected p q) →
      ¬ Derivative [p] r (r.delta bits) := by
  intro l r p
  have valid : projected p l := fun _ _ _ => ⟨⟨1, .inr rfl⟩, rfl⟩
  let e : Event := ⟨0, .unit, .unit⟩
  have miss : p () e := by simp [p, dual, Hits, r, next, l, e]
  have fail : ¬ l () e := by simp [l, e]
  refine ⟨List.mem_cons_self, valid, ?_, ?_⟩
  · have no : ¬ ∀ σ x, p σ x → l σ x := fun h => fail (h () e miss)
    simp [includes, no]
  · intro bits ok der
    have accepts : (r.delta bits).lang () [] := by
      rw [show r = .lit l from rfl, RE.delta, ite_eq_left ((ok l).mpr valid)]
      rfl
    obtain ⟨_, eq, h⟩ := (der () [e] ⟨miss, rfl⟩ []).mp accepts
    cases eq
    exact fail h

/-- Keep the function shared by collecting a counterexample before projection.
This reduction uses only unsatisfiability, with no decision oracle constructed. -/
theorem counterexample_iff (p l : Lit W Event) :
    (¬ ∃ σ xs, constr [fun s e => p s e ∧ ¬ l s e] σ xs) ↔
      ∀ σ e, p σ e → l σ e := by
  constructor
  · intro none σ e hp
    apply Classical.byContradiction; intro bad
    exact none ⟨σ, [(e.arg, e.ret)], ⟨e.fn, hp, bad⟩, rfl⟩
  · rintro h ⟨σ, _ | ⟨⟨a, b⟩, xs⟩, k⟩
    · cases k
    obtain ⟨⟨f, hp, bad⟩, _⟩ := k
    exact bad (h σ ⟨f, a, b⟩ hp)

/-- The corrected reduction implements the premise at the actual consumer
for any solver exact on these counterexample queries. -/
theorem checked_delta {r t : RE W Event} {p : Lit W Event}
    (h : (p, t) ∈ (next r).total) (bits : Lit W Event → Bool)
    (solver : ∀ l, bits l = true ↔ ¬ ∃ σ xs, constr [fun s e => p s e ∧ ¬ l s e] σ xs) :
    Derivative [p] r (r.delta bits) :=
  (test_correct r (fun l => (solver l).trans (counterexample_iff p l))
    ⟨p, t, h, fun _ _ k => k⟩).singleton

end Table

end Papers.derivative_guided_symbolic_execution
