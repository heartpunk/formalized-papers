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

public import Papers.derivative_guided_symbolic_execution.Typing
public import Papers.derivative_guided_symbolic_execution.Validity
public import Papers.derivative_guided_symbolic_execution.Query
public import Papers.derivative_guided_symbolic_execution.BoundedRemove
public import Papers.derivative_guided_symbolic_execution.Automaton
public import Papers.derivative_guided_symbolic_execution.Contract
public import Papers.derivative_guided_symbolic_execution.Partition
public import Papers.derivative_guided_symbolic_execution.Signature
public import Papers.derivative_guided_symbolic_execution.Scope
public import Papers.derivative_guided_symbolic_execution.Control
public import Papers.derivative_guided_symbolic_execution.Remove
public import Papers.derivative_guided_symbolic_execution.RemoveAux

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Falsification in the core language -/

/-- Every falsification witnessed with unrestricted prefixes can be found
using only finite layers. No bound on the size of a required witness is assumed. -/
theorem finite_layers_suffice (e : Expr) (post : RE World Event) :
    (∃ x φ d, Program.terminal x ∧
      Search Program.Step .free (Program.start e) topPC ([], post) x φ d ∧
      Reachable φ d.1 ∧ ¬ d.2.nu = true) ↔
    ∃ x φ d, Program.terminal x ∧
      Search Program.Step .search (Program.start e) topPC ([], post) x φ d ∧
      Reachable φ d.1 ∧ ¬ d.2.nu = true :=
  (Program.falsification_iff .free e post).symm.trans
    (Program.falsification_iff .search e post)

/-- Every falsification witnessed with unrestricted prefixes can be found
using only finite layers. No bound on the size of a required witness is assumed. -/
theorem typed_finite_layers_suffice (inputs : List (Ty × Nat)) (e : Expr) (post : RE World Event) :
    (∃ x φ d, Program.terminal x ∧
      Program.Scoped inputs e post x φ d ∧
      Reachable (fun σ => Program.Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true) ↔
    ∃ x φ d, Program.terminal x ∧
      Search Program.Step .search (Program.start e) topPC ([], post) x φ d ∧
      Reachable (fun σ => Program.Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true := by
  constructor
  · rintro ⟨x, φ, d, v, run, ⟨σ, w, h, a⟩, bad⟩
    obtain ⟨t, path, b⟩ := run.sound h.1 a bad
    exact (Program.typed_falsification_iff inputs .search e post).mp
      ⟨x, φ, t, v, path, σ, w, h, b⟩
  · rintro ⟨x, φ, d, v, run, sat, bad⟩
    exact ⟨x, φ, d, v, .of_search run, sat, bad⟩

/-- The sorted naive, scoped and finite-layer tests agree on falsification. -/
theorem sorted_falsification (inputs : List (Ty × Nat)) (e : Expr) (post : RE World Event) :
    (∃ x φ t, Program.terminal x ∧ Naive Program.Step (Program.start e) topPC .eps x φ t ∧
      RE.Sat (fun σ => Program.Sorted inputs x σ ∧ φ σ) (t.meet post.neg)) ↔
    ∃ x φ d, Program.terminal x ∧ Program.Scoped inputs e post x φ d ∧
      Reachable (fun σ => Program.Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true :=
  (Program.typed_falsification_iff inputs .search e post).trans
    (typed_finite_layers_suffice inputs e post).symm

end Papers.derivative_guided_symbolic_execution
