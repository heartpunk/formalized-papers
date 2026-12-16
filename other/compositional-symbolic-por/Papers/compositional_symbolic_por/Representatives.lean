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

/-! ## Picking one representative (§§4–5.1)

Definition 4.1 permits the original trace as well as any equivalent one.
Here we *restrict* it by fixing a choice before each continuation. Neither
direction of the following result relies on being able to choose the original.
-/

namespace Representatives

variable {α : Type} {E : α → α → Prop} {R : Rel α} {pick : Stmt → α → α}

/-- Continue from a fixed representative at the current residual statement. -/
@[expose] def Continue (pick : Stmt → α → α) (R : Rel α) : Rel α :=
  fun s t => Under R s (pick s t)

/-- Each selected step is permitted by the printed POR rules. -/
theorem included (valid : ∀ s t, E (pick s t) t) {s r : Stmt} {t u : α}
    (step : Continue pick R s t r u) : POR E R s t r u :=
  por_iff.mpr ⟨_, valid s t, step⟩

/-- Equivalent inputs with the same representative have identical continuations. -/
theorem reuse (s : Stmt) {t u : α} (h : pick s t = pick s u) :
    Continue pick R s t = Continue pick R s u := by
  unfold Continue
  rw [h]

/-- Even a single fixed choice suffices in both directions of Theorem 4.3.
The selected trace may itself be unreachable in the direct semantics. -/
theorem reduction (eq : Equivalence E) (valid : ∀ s t, E (pick s t) t)
    (compat : Matches (Under R) (Under R) E (fun _ => True)) :
    Reduction (Under R) (Continue pick R) E := by
  constructor
  · intro s r t u w h step _
    exact compat (eq.trans (valid s t) h) step trivial
  · intro s r t u w h step _
    exact compat (eq.trans h (eq.symm (valid s u))) step trivial

/-- Composing a fixed symbolic policy with the direct concrete semantics. -/
theorem total {choose : Stmt → Sym → Sym} (good : ∀ s t, SEq (choose s t) t) (v : Val) :
    Bisim (Run (Continue choose SHead)) (Run (CStep v)) (Abstracts v) (Feasible v) :=
  ((direct_bisim v).reduce_symbolic (reduction symbolic_equivalence good sym_transport)
    (fun a e => abstraction_congruence a e (.refl _))
    symbolic_equivalence (fun e => (e.path v).mp)).run
    (fun {_ _ _ _} step => por_prefix v (included good step))

/-- Both sides may commit to their own choices, independently. -/
theorem both {choose : Stmt → Sym → Sym} {chooseC : Stmt → Con → Con}
    (good : ∀ s t, SEq (choose s t) t) (valid : ∀ s t, CEq (chooseC s t) t) (v : Val) :
    Bisim (Run (Continue choose SHead)) (Run (Continue chooseC (CHead v)))
      (Abstracts v) (Feasible v) :=
  (total good v).reduce_concrete
    (reduction concrete_equivalence valid (con_transport v)).run
    (fun a e => abstraction_congruence a (.refl _) e) concrete_equivalence

open Examples

/-- Example 4.2. Always reuse the y-first trace at this pair of writes. -/
@[expose] def preferY (_ : Stmt) (t : Sym) : Sym :=
  if t = pair wx wy then pair wy wx else t

/-- The policy is admissible at every statement. -/
theorem preferY_valid (s : Stmt) (t : Sym) : SEq (preferY s t) t := by
  unfold preferY
  split
  next h => rw [h]; exact (swap_writes .empty free_xy).symm
  next => exact .refl _

/-- Two distinct reachable configurations, with one common set of successors. -/
theorem merge :
    Run SStep program .empty residual (pair wx wy) ∧
    Run SStep program .empty residual (pair wy wx) ∧ pair wx wy ≠ pair wy wx ∧
    Continue preferY SHead residual (pair wx wy) =
      Continue preferY SHead residual (pair wy wx) := by
  have neq : pair wx wy ≠ pair wy wx := by
    intro h
    have vars := congrArg Write.x (Event.write.inj (Trace.snoc.inj h).2)
    exact (by decide : ("y" : Var) ≠ "x") vars
  exact ⟨orders.1, orders.2, neq, reuse _ (by simp [preferY, neq.symm])⟩

/-- This concrete reuse still covers every direct run from the example. -/
theorem covers {v : Val} {r : Stmt} {u : Con} (path : Run (CStep v) program .empty r u) :
    ∃ t, Run (Continue preferY SHead) program .empty r t ∧ Abstracts v t u :=
  (total preferY_valid v).complete (empty_abstracts v) path trivial

end Representatives

end Papers.compositional_symbolic_por
