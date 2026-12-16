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

public import Papers.derivative_guided_symbolic_execution.Linked

public section

namespace Papers.derivative_guided_symbolic_execution

namespace Linked

/-- A path of Example 4.6 under the distinct-predecessor valuation. -/
@[expose] def path : List Call :=
  [.put 1 2, .store 3 5, .put 3 1, .store 1 4, .read 3 5, .next 3 1, .read 1 4,
    .next 1 2, .put 3 2]

/-- A last write followed by a suffix of non-overwriting calls remains visible. -/
theorem visible (u v : List Call) (f : Inputs → Call) (l : Lit Inputs Call)
    (h : ∀ e ∈ v, l witness e) :
    ((RE.anyEvent.star.cat (event f)).cat (RE.lit l).star).lang witness
      (u ++ [f witness] ++ v) :=
  ⟨_, _, rfl, ⟨_, _, rfl, (all_events _).mpr (fun _ _ => trivial), _, rfl, rfl⟩,
    (all_events _).mpr h⟩

/-- A successful admission followed by the observed get. -/
theorem observed {r t : R} {u : List Call} {f : Inputs → Call}
    (hr : r.lang witness u) (ht : t.lang witness u) :
    (after r t f).lang witness (u ++ [f witness]) :=
  ⟨_, _, rfl, ⟨hr, ht⟩, _, rfl, rfl⟩

/-- The path satisfies all four read constraints, has two distinct predecessors
of node 2 after the update and nevertheless satisfies the printed postcondition. -/
theorem reachable_history : condition witness ∧ history.lang witness path ∧
    (linked Inputs.a Inputs.b).lang witness path ∧
    (linked Inputs.n₀ Inputs.b).lang witness path ∧ witness.a ≠ witness.n₀ ∧
    post.lang witness path := by
  have h : history.lang witness path := by
    let u : List Call := [.put 1 2, .store 3 5, .put 3 1, .store 1 4]
    have p : pre.lang witness u :=
      visible [] [.store 3 5, .put 3 1, .store 1 4] _ _
        (by simp [witness])
    have a : (stored Inputs.n₀ Inputs.u₀).lang witness u :=
      visible [.put 1 2] [.put 3 1, .store 1 4] _ _ (by simp [witness])
    have b : (linked Inputs.n₀ Inputs.n₁).lang witness (u ++ [.read 3 5]) :=
      visible [.put 1 2, .store 3 5] [.store 1 4, .read 3 5] _ _ (by simp [witness])
    have c : (stored Inputs.n₁ Inputs.u₁).lang witness (u ++ [.read 3 5, .next 3 1]) :=
      visible [.put 1 2, .store 3 5, .put 3 1] [.read 3 5, .next 3 1] _ _
        (by simp [witness])
    have d : (linked Inputs.n₁ Inputs.n₂).lang witness
        (u ++ [.read 3 5, .next 3 1, .read 1 4]) :=
      visible [] [.store 3 5, .put 3 1, .store 1 4, .read 3 5, .next 3 1, .read 1 4] _ _
        (by simp [witness])
    refine ⟨u ++ [.read 3 5, .next 3 1, .read 1 4, .next 1 2], [.put 3 2], rfl,
      ?_, _, rfl, rfl⟩
    exact observed (observed (observed (observed p a) b) c) d
  refine ⟨by simp [condition, witness], h, ?_, ?_, by decide, history_in_post _ _ h⟩
  · exact visible [] [.store 3 5, .put 3 1, .store 1 4, .read 3 5, .next 3 1,
      .read 1 4, .next 1 2, .put 3 2] _ _ (by simp [witness])
  · exact visible [.put 1 2, .store 3 5, .put 3 1, .store 1 4, .read 3 5, .next 3 1,
      .read 1 4, .next 1 2] [] _ _ (by simp)

end Linked

end Papers.derivative_guided_symbolic_execution
