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

public import Papers.compositional_symbolic_por.Artifact
public import Papers.compositional_symbolic_por.Examples

public section

namespace Papers.compositional_symbolic_por.Artifact

open Examples

/-- Example 4.2 as typeset, with a lowercase guard and uppercase writes. -/
theorem mixed_choice :
    SPOR (.par (.par .skip .skip) (.cond test (.assign "Y" (.num 2)) (.assign "Y" (.num 3))))
      (pair wx wy) (.par (.par .skip .skip) (.assign "Y" (.num 3)))
      ((pair wy wx).snoc (.test (.neg test))) :=
  .ctx (.right (.par .skip .skip) .hole)
    (.choose (swap_writes .empty free_xy).symm .no)

/-- PORExamples.v branch_ex, using Expr.v's lowercase strings and Parallel.v's grouping. -/
@[expose] def branchProgram : Stmt :=
  .par (.assign "y" (.num 1)) (.par (.assign "x" (.num 3)) branch)

/-- The common continuation of the two initial schedules. -/
@[expose] def rest : Stmt := .par .skip (.par .skip branch)

/-- Events of the negative branch, appended to a given prefix. -/
@[expose] def finish (t : Sym) : Sym :=
  .snoc (.snoc t (.test (.neg test))) (.write ⟨"y", .num 3⟩)

/-- branc_ex_1 and branc_ex_2, with their initial and final equivalences. -/
theorem branch_orders :
    Run SStep branchProgram .empty .skip (finish (pair wy wx)) ∧
    Run SStep branchProgram .empty .skip target ∧
    SameS (pair wx wy) (pair wy wx) ∧ SameS target (finish (pair wy wx)) := by
  have eq : SameS (pair wx wy) (pair wy wx) := of_symbolic (swap_writes .empty free_xy)
  refine ⟨Search.terminals_sound (n := 6) ?_, Search.terminals_sound (n := 6) ?_,
    eq, (eq.snoc (.test (.neg test))).snoc (.write ⟨"y", .num 3⟩)⟩ <;> decide +kernel

/-- branc_ex_POR reaches the y-first prefix before switching to x-first at the test. -/
theorem branch_switch :
    Run SymPOR branchProgram .empty rest (pair wy wx) ∧
    Run SymPOR rest (pair wy wx) .skip target := by
  constructor
  · have a : SStep branchProgram .empty (.par .skip (.par (.assign "x" (.num 3)) branch))
        (.snoc .empty (.write wy)) :=
      .ctx (.left .hole (.par (.assign "x" (.num 3)) branch)) .assign
    have b : SStep (.par .skip (.par (.assign "x" (.num 3)) branch))
        (.snoc .empty (.write wy)) rest (pair wy wx) :=
      .ctx (.right .skip (.left .hole branch)) .assign
    exact .snoc (.snoc .refl (por_includes symbolic a)) (por_includes symbolic b)
  · have a : SymPOR rest (pair wy wx) (.par .skip (.par .skip (.assign "y" (.num 3))))
        ((pair wx wy).snoc (.test (.neg test))) :=
      .ctx (.right .skip (.right .skip .hole)) (.choose branch_orders.2.2.1 .no)
    have b := Run.snoc (Run.snoc .refl a)
      (por_includes symbolic (Under.ctx (.right .skip (.right .skip .hole)) SHead.assign))
    have c := Run.snoc b (por_includes symbolic (Under.ctx (.right .skip .hole) SHead.par))
    exact .snoc c (por_includes symbolic (.ctx .hole .par))

/-- PORExamples.v:116–146. The sequence cleanup comes between writes one and two. -/
theorem par_simple_steps :
    let x₁ := Stmt.assign "x" (.num 1)
    let y₁ := Stmt.assign "y" (.num 1)
    let y₂ := Stmt.assign "y" (.num 2)
    let x₂ := Stmt.assign "x" (.num 2)
    let t₁ : Sym := .snoc .empty (.write ⟨"x", .num 1⟩)
    let t₂ := t₁.snoc (.write ⟨"y", .num 2⟩)
    let t₃ := t₂.snoc (.write ⟨"x", .num 2⟩)
    SStep (.par (.seq x₁ y₁) (.par y₂ x₂)) .empty (.par (.seq .skip y₁) (.par y₂ x₂)) t₁ ∧
    SStep (.par (.seq .skip y₁) (.par y₂ x₂)) t₁ (.par y₁ (.par y₂ x₂)) t₁ ∧
    SStep (.par y₁ (.par y₂ x₂)) t₁ (.par y₁ (.par .skip x₂)) t₂ ∧
    SStep (.par y₁ (.par .skip x₂)) t₂ (.par y₁ (.par .skip .skip)) t₃ ∧
    SStep (.par y₁ (.par .skip .skip)) t₃ (.par .skip (.par .skip .skip))
      (t₃.snoc (.write wy)) := by
  intro x₁ y₁ y₂ x₂ t₁ t₂ t₃
  exact ⟨.ctx (.left (.seq .hole y₁) (.par y₂ x₂)) .assign,
    .ctx (.left .hole (.par y₂ x₂)) .seq,
    .ctx (.right y₁ (.left .hole x₂)) .assign,
    .ctx (.right y₁ (.right .skip .hole)) .assign,
    .ctx (.left .hole (.par .skip .skip)) .assign⟩

/-- par_simple, including sequence elimination and both parallel cleanups. -/
theorem par_simple :
    Run SStep (.par (.seq (.assign "x" (.num 1)) (.assign "y" (.num 1)))
      (.par (.assign "y" (.num 2)) (.assign "x" (.num 2)))) .empty .skip
      (((pair ⟨"x", .num 1⟩ ⟨"y", .num 2⟩).snoc (.write ⟨"x", .num 2⟩)).snoc (.write wy)) := by
  obtain ⟨a, b, c, d, e⟩ := par_simple_steps
  have w := Run.snoc (Run.snoc (Run.snoc (Run.snoc (Run.snoc .refl a) b) c) d) e
  exact .snoc (.snoc w (.ctx (.right .skip .hole) .par)) (.ctx .hole .par)

/-- The different, assignment-only program of PORExamples.v:150. -/
@[expose] def copies : Stmt :=
  .par (.assign "y" (.var "x")) (.par (.assign "z" (.var "x")) (.assign "x" (.num 2)))

/-- The other bracketing, checked independently. -/
@[expose] def copiesLeft : Stmt :=
  .par (.par (.assign "y" (.var "x")) (.assign "z" (.var "x"))) (.assign "x" (.num 2))

/-- The six traces in source order, example2_t1 through example2_t6. -/
@[expose] def six : List Sym :=
  let y := copy "y"
  let z := copy "z"
  let x : Write := ⟨"x", .num 2⟩
  let triple := fun a b c => (pair a b).snoc (.write c)
  [triple y z x, triple z y x, triple y x z, triple z x y, triple x y z, triple x z y]

/-- These are six distinct traces and the fifth is literally the stray display. -/
theorem count : six.length = 6 ∧ six.Nodup ∧ six[4]? = some lastDisplay := by decide +kernel

private theorem exact_search {s : Stmt} {t : Sym}
    (bound : Search.bounded 5 s .empty = true)
    (eq : (∀ u ∈ Search.terminals 5 s .empty, u ∈ six) ∧
      (∀ u ∈ six, u ∈ Search.terminals 5 s .empty)) :
    Run SStep s .empty .skip t ↔ t ∈ six := by
  exact ⟨fun h => eq.1 t (Search.terminals_complete bound h),
    fun h => Search.terminals_sound (eq.2 t h)⟩

/-- Exhaustiveness for each grouping, independently of the Coq witness list. -/
theorem all_orders (t : Sym) :
    (Run SStep copies .empty .skip t ↔ t ∈ six) ∧
    (Run SStep copiesLeft .empty .skip t ↔ t ∈ six) :=
  ⟨exact_search rfl (by decide +kernel), exact_search rfl (by decide +kernel)⟩

/-- Positive control for Examples.last_display_impossible. -/
theorem last_display :
    Run SStep copies .empty .skip lastDisplay ∧ Run SStep copiesLeft .empty .skip lastDisplay :=
  ⟨(all_orders _).1.mpr (by decide +kernel), (all_orders _).2.mpr (by decide +kernel)⟩

/-- example_IF and example2_t1__POR, after the import of InterferenceFreedom. -/
theorem first_if :
    Free (.write (copy "z")) (.write (copy "y")) ∧
    Run (POR (Reorder Free) SHead) copies .empty .skip
      ((pair (copy "y") (copy "z")).snoc (.write ⟨"x", .num 2⟩)) := by
  refine ⟨Free.symm free_copies, ?_⟩
  have lift {s r : Stmt} {t u : Sym} (h : Run SStep s t r u) :
      Run (POR (Reorder Free) SHead) s t r u := by
    induction h with
    | refl => exact .refl
    | snoc _ d ih => exact .snoc ih (por_includes (reorder_equivalence Free) d)
  exact lift ((all_orders _).1.mpr (by decide +kernel))

end Papers.compositional_symbolic_por.Artifact
