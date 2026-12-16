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

public import Papers.compositional_symbolic_por.Examples

public section

namespace Papers.compositional_symbolic_por

namespace Printed

open Examples

/-- Page 9:8, Example 3.3. Read the displayed x literally as the variable
expression. This is a separate formula from the fold of Definition 2.6. -/
@[expose] def exampleSub (σ : Sub) (v : Var) : Expr :=
  if v = "y" ∨ v = "z" then .var "x" else σ v

/-- The displayed expression for the two copies is valid precisely when the
initial substitution leaves x unchanged. The two traces remain equivalent. -/
theorem example_3_3_iff (σ : Sub) :
    finalSub σ (liftWrites yz) = exampleSub σ ↔ σ "x" = .var "x" := by
  constructor
  · intro h
    have eq := congrFun h "y"
    rw [(example_stores σ (fun _ => 0) "y").1] at eq
    unfold exampleSub at eq
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl)] at eq
    exact eq
  · intro hx
    funext v
    rw [(example_stores σ (fun _ => 0) v).1, hx]
    rfl

/-- A substitution mapping every name to zero separates the two readings. -/
theorem example_3_3_literal :
    finalSub (fun _ => .num 0) (liftWrites yz) ≠ exampleSub (fun _ => .num 0) := by
  intro h
  cases (example_3_3_iff _).mp h

end Printed

/-- The concrete view of a symbolic trace, retaining every assignment. -/
@[expose] def assignments : Sym → Con
  | .empty => .empty
  | .snoc t (.test _) => assignments t
  | .snoc t (.write w) => .snoc (assignments t) w

/-- The store calculation in Example 3.6 holds even for infeasible traces. -/
theorem assignments_store (v : Val) (t : Sym) :
    finalVal v (assignments t) = realize v (subst t) := by
  induction t with
  | empty => rfl
  | snoc t e ih =>
    cases e with
    | test => exact ih
    | write w =>
      unfold subst at *
      simp only [assignments, finalVal, finalSub, realize_set, ih]

/-- Example 3.6 concerns assignment-only traces, as in the page's footnote.
If guards are erased, the exact additional requirement is feasibility. -/
theorem assignments_iff (v : Val) (t : Sym) :
    Abstracts v t (assignments t) ↔ Feasible v t :=
  ⟨And.left, fun h => ⟨h, assignments_store v t⟩⟩

/-- Merely dropping a false guard cannot supply an abstraction witness. -/
theorem false_guard (v : Val) :
    ¬ Abstracts v (.snoc .empty (.test .no)) .empty :=
  fun h => Bool.noConfusion h.1

end Papers.compositional_symbolic_por
