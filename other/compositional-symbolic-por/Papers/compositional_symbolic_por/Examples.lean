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

public import Papers.compositional_symbolic_por.Composition
public import Papers.compositional_symbolic_por.Search

public section

namespace Papers.compositional_symbolic_por

namespace Examples

deriving instance DecidableEq for Expr, Guard, Write, Event, Trace

/-- x := 3. -/
@[expose] def wx : Write := ⟨"x", .num 3⟩

/-- y := 1. -/
@[expose] def wy : Write := ⟨"y", .num 1⟩

/-- The test in Examples 2.9 and 4.2. -/
@[expose] def test : Guard := .le (.var "x") (.num 1)

/-- The third thread. Variable names are normalized to lower case. -/
@[expose] def branch : Stmt := .cond test (.assign "y" (.num 2)) (.assign "y" (.num 3))

/-- Example 2.9 with the first two threads grouped on the left. -/
@[expose] def program : Stmt :=
  .par (.par (.assign wy.x wy.e) (.assign wx.x wx.e)) branch

/-- Residual code after both assignments. -/
@[expose] def residual : Stmt := .par (.par .skip .skip) branch

/-- Two assignments as a symbolic trace. -/
@[expose] def pair (a b : Write) : Sym := .snoc (.snoc .empty (.write a)) (.write b)

/-- Both orders reach precisely the same remaining statement. -/
theorem orders : Run SStep program .empty residual (pair wx wy) ∧
    Run SStep program .empty residual (pair wy wx) := by
  constructor
  · exact .snoc (.snoc .refl
      (.ctx (.left (.right (.assign wy.x wy.e) .hole) branch) .assign))
      (.ctx (.left (.left .hole .skip) branch) .assign)
  · exact .snoc (.snoc .refl
      (.ctx (.left (.left .hole (.assign wx.x wx.e)) branch) .assign))
      (.ctx (.left (.right .skip .hole) branch) .assign)

/-- The intended trace at the start of Example 2.9. -/
@[expose] def target : Sym :=
  .snoc (.snoc (pair wx wy) (.test (.neg test))) (.write ⟨"y", .num 3⟩)

/-- The derivation includes the two silent parallel cleanups. -/
theorem example_2_9 : Run SStep program .empty .skip target := by
  have a := Run.snoc orders.1
    (Under.ctx (.right (.par .skip .skip) .hole) (SHead.no (b := test)
      (p := .assign "y" (.num 2)) (q := .assign "y" (.num 3))))
  have b := Run.snoc a (Under.ctx (.right (.par .skip .skip) .hole) SHead.assign)
  have c := Run.snoc b (Under.ctx (.left .hole .skip) SHead.par)
  exact .snoc c (.ctx .hole .par)

/-- Since x was set to 3, every input realizes this branch. -/
theorem target_feasible (v : Val) : Feasible v target := by
  change Feasible v (.snoc (pair wx wy) (.test (.neg test)))
  exact feasible_neg.mpr ⟨rfl, rfl⟩

/-- The different trace in the last display of Example 2.9. -/
@[expose] def lastDisplay : Sym :=
  .snoc (pair ⟨"x", .num 2⟩ ⟨"y", .var "x"⟩) (.write ⟨"z", .var "x"⟩)

/-- No execution of this program extends beyond this depth. -/
theorem bound : Search.bounded 6 program .empty = true := rfl

/-- Example 2.9 before normalizing the capitalization of the conditional. -/
@[expose] def literalProgram : Stmt :=
  .par (.par (.assign wy.x wy.e) (.assign wx.x wx.e))
    (.cond (.le (.var "X") (.num 1)) (.assign "Y" (.num 2)) (.assign "Y" (.num 3)))

/-- With case-sensitive identifiers the advertised lowercase trace is impossible. -/
theorem literal_no_target : ¬ Run SStep literalProgram .empty .skip target := by
  intro h
  have bad : target ∉ Search.terminals 6 literalProgram .empty := by decide
  exact bad (Search.terminals_complete (by rfl : Search.bounded 6 literalProgram .empty = true) h)

/-- The actual false-branch trace retains the uppercase guard and assignment. -/
@[expose] def literalTarget : Sym :=
  .snoc (.snoc (pair wx wy) (.test (.neg (.le (.var "X") (.num 1))))) (.write ⟨"Y", .num 3⟩)

/-- The literal guard still depends on the initial X, despite the assignment to x. -/
theorem literal_run (v : Val) :
    Run SStep literalProgram .empty .skip literalTarget ∧
    (Feasible v literalTarget ↔ Guard.eval v (.le (.var "X") (.num 1)) = false) := by
  constructor
  · exact Search.terminals_sound
      (by decide : literalTarget ∈ Search.terminals 6 literalProgram .empty)
  · change Feasible v (.snoc (pair wx wy) (.test (.neg (.le (.var "X") (.num 1))))) ↔ _
    rw [feasible_neg]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The unrelated final display also fails for the literal program. -/
theorem literal_no_last : ¬ Run SStep literalProgram .empty .skip lastDisplay := by
  intro h
  have bad : lastDisplay ∉ Search.terminals 6 literalProgram .empty := by decide
  exact bad (Search.terminals_complete (by rfl : Search.bounded 6 literalProgram .empty = true) h)

/-- All distinct symbolic traces of terminating executions of this program. -/
@[expose] def outcomes : List Sym := (Search.terminals 6 program .empty).eraseDups

/-- The checked depth bound yields an exhaustive characterization. -/
theorem outcomes_iff {t : Sym} : t ∈ outcomes ↔ Run SStep program .empty .skip t := by
  unfold outcomes
  rw [List.mem_eraseDups]
  exact ⟨Search.terminals_sound, Search.terminals_complete bound⟩

/-- The last display cannot be the result of a Figure 3 computation. -/
theorem last_display_impossible : ¬ Run SStep program .empty .skip lastDisplay := by
  intro h
  have bad : lastDisplay ∉ Search.terminals 6 program .empty := by decide
  exact bad (Search.terminals_complete bound h)

/-- Exact count with both guard polarities and all interleavings of Figure 3. -/
theorem trace_count : outcomes.length = 24 := by decide +kernel

/-- Even when the guard always goes false, the branch assignment can be delayed. -/
theorem false_count : (outcomes.filter (fun t => (pc t).eval (fun _ => 3))).length = 12 := by
  decide +kernel

/-- The example's final comment counts permutations of whole threads if the
guard and assignment are consecutive and the input forces the negative branch. -/
@[expose] def adjacent : Sym → Bool
  | .snoc (.snoc _ (.test _)) (.write ⟨"y", .num 3⟩) => true
  | .snoc t _ => adjacent t
  | .empty => false

/-- Under this additional scheduling convention there are six traces. -/
theorem adjacent_count : (outcomes.filter adjacent).length = 6 := by decide +kernel

/-- The independent assignments of Example 4.2. -/
theorem free_xy : FreeWrites wx wy := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a b
    have : wx.x = wy.x := Eq.trans (Eq.symm a) b
    exact (by decide : wx.x ≠ wy.x) this
  · intro _ _ h
    exact h
  · intro _ _ h
    exact h

/-- Example 4.2. The next symbolic POR step extends the other representative. -/
theorem example_4_2 :
    SPOR residual (pair wx wy) (.par (.par .skip .skip) (.assign "y" (.num 3)))
      ((pair wy wx).snoc (.test (.neg test))) :=
  .ctx (.right (.par .skip .skip) .hole)
    (.choose (swap_writes .empty free_xy).symm .no)

/-- The same choice with the concrete POR rule. -/
theorem concrete_choice (v : Val) :
    CPOR v residual (.snoc (.snoc .empty wx) wy)
      (.par (.par .skip .skip) (.assign "y" (.num 3))) (.snoc (.snoc .empty wy) wx) :=
  .ctx (.right (.par .skip .skip) .hole)
    (.choose (swap_concrete .empty free_xy).symm (.no rfl))

/-- A copy from x. -/
@[expose] def copy (y : Var) : Write := ⟨y, .var "x"⟩

/-- The two copies in Example 3.3 are interference free. -/
theorem free_copies : FreeWrites (copy "y") (copy "z") := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ a b
    exact (by decide : ("y" : Var) ≠ "z") (Eq.trans (Eq.symm a) b)
  · intro _ a b
    exact (by decide : ("y" : Var) ≠ "x") (Eq.trans (Eq.symm a) b)
  · intro _ a b
    exact (by decide : ("z" : Var) ≠ "x") (Eq.trans (Eq.symm a) b)

/-- The first concrete trace of Example 3.3. -/
@[expose] def yz : Con := .snoc (.snoc .empty (copy "y")) (copy "z")

/-- Its permutation. -/
@[expose] def zy : Con := .snoc (.snoc .empty (copy "z")) (copy "y")

/-- Example 3.3, both equivalences. -/
theorem example_3_3 : SEq (liftWrites yz) (liftWrites zy) ∧ CEq yz zy :=
  ⟨swap_writes .empty free_copies, swap_concrete .empty free_copies⟩

/-- Example 3.3, with the incoming substitution applied as in Definition 2.6. -/
theorem example_stores (σ : Sub) (v : Val) (x : Var) :
    finalSub σ (liftWrites yz) x = (if x = "y" ∨ x = "z" then σ "x" else σ x) ∧
    finalVal v yz x = (if x = "y" ∨ x = "z" then v "x" else v x) := by
  by_cases a : x = "y"
  · subst x
    exact ⟨rfl, rfl⟩
  by_cases b : x = "z"
  · subst x
    exact ⟨rfl, rfl⟩
  have neither : ¬ (x = "y" ∨ x = "z") := fun h => h.elim a b
  simp only [finalSub, finalVal, liftWrites, yz, copy, setVar, ite_eq_right neither,
    ite_eq_right b, ite_eq_right a, and_self]

/-- Example 3.6, including the crossed abstraction. -/
theorem example_3_6 (v : Val) :
    Abstracts v (liftWrites yz) yz ∧ Abstracts v (liftWrites yz) zy :=
  ⟨writes_abstract v yz,
    abstraction_congruence (writes_abstract v yz) (.refl _) example_3_3.2⟩

/-- Section 3.1. The identity assignment writes a variable read by the test,
even though the assignment has no semantic effect. -/
theorem dependent_but_commuting (t : Sym) (x : Var) :
    let a := Event.write ⟨x, .var x⟩
    let b := Event.test (.le (.var x) (.num 3))
    ¬ Free a b ∧ SEq ((t.snoc a).snoc b) ((t.snoc b).snoc a) := by
  intro a b
  refine ⟨fun h => h.2.1 x rfl (.inl rfl), perm_swap _ _ _, fun _ => rfl, ?_⟩
  intro v
  simp only [a, b, Feasible, pc, Guard.sub, subst, finalSub, Expr.sub, setVar, ite_true]

end Examples

end Papers.compositional_symbolic_por
