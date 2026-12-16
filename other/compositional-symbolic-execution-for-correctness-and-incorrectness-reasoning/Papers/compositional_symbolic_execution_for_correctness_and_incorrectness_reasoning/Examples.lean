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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Calls

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Examples

/-! Concrete instances of the specification-call and matching-plan rules. -/

/-- Project a logical variable. -/
@[expose] def variableAt (x : Nat) : Term Val := ⟨[x], fun θ => θ x⟩

/-- Match the address in logical slot zero and bind the cell value to slot one. -/
@[expose] def readCell : Instr where
  target := pointsTo (variableAt 0) (variableAt 1)
  ins θ := match θ 0 with | some (.nat x) => some (.cell x) | _ => none
  outputs := [(1, fun _ vs => vs.head?)]

namespace Plan

/-- Example 4. Check x ≤ 10 without binding a new name. -/
@[expose] def boundX : Instr where
  target := pureA ⟨[0], fun θ => do
    let .nat x ← θ 0 | none
    return decide (x ≤ 10)⟩
  ins := fun _ => some .pure
  outputs := []

/-- Example 4. Learn z from y and check y = z − 10. On the learned values
z is always at least ten, so subtraction never truncates. -/
@[expose] def solveZ : Instr where
  target := pureA ⟨[1, 2], fun θ => do
    let .nat y ← θ 1 | none
    let .nat z ← θ 2 | none
    return decide (y = z - 10)⟩
  ins := fun _ => some .pure
  outputs := [(2, fun θ _ => do
    let .nat y ← θ 1 | none
    return .nat (y + 10))]

/-- Both orders given in Example 4 satisfy the planning conditions. Starting with
the last instruction would leave its input y unbound. -/
theorem two_orders :
    planned [0] [boundX, readCell, solveZ] ∧ planned [0] [readCell, boundX, solveZ] ∧
    ¬ planned [0] [solveZ, readCell, boundX] := by
  simp [planned, Instr.names, boundX, readCell, solveZ, variableAt, pointsTo, pureA]

/-- Example 4's two successive output computations. -/
theorem learn (x y : Nat) (e : Env) :
    let θ : Sub := ⟨[0], fun _ i => if i = 0 then some (.nat x) else none⟩
    let η := readCell.learn θ (fun _ => some (.cell x (.live (.nat y))))
    let ρ := solveZ.learn η (fun _ => some .pure)
    ρ.val e 0 = some (.nat x) ∧ ρ.val e 1 = some (.nat y) ∧ ρ.val e 2 = some (.nat (y + 10)) :=
  ⟨rfl, rfl, rfl⟩

end Plan

/-- Example 5 uses two different thresholds. With v > 5 as the path, the printed
precondition v ≥ 0 is entailed. For the subsequent v ≥ 10 test, OX aborts at 6
and UX retains a satisfiable strengthening witnessed by 10. -/
theorem pure_thresholds :
    let p : PC := fun e => ∃ n, e[0]? = some (.nat n) ∧ 5 < n
    let q := fun a (e : Env) => ∃ n, e[0]? = some (.nat n) ∧ a ≤ n
    ConsPure .ox p (q 0) p ∧ fails p (q 10) ∧ ConsPure .ux p (q 10) (fun e => p e ∧ q 10 e) := by
  intro p q
  refine ⟨.ox ?_, ⟨[.nat 6], ⟨6, rfl, by decide⟩, ?_⟩,
    .ux ⟨[.nat 10], ⟨10, rfl, by decide⟩, ⟨10, rfl, by decide⟩⟩⟩
  · rintro _ ⟨n, eq, _⟩
    exact ⟨n, eq, Nat.zero_le n⟩
  · rintro ⟨n, eq, le⟩
    cases eq
    contradiction

/-- The conjunction under the negation in extended Fig. 10, instantiated at one
predicate symbol. Each candidate is represented by its input equality test. -/
@[expose] def printedAbort (p : PC) (matchesAt : List PC) : Prop :=
  sat (fun e => p e ∧ ¬∀ m ∈ matchesAt, m e)

/-- With zero predicate instances the printed conjunction is true. The
no-matching-instance reading used in §6 gives an abort on the same input. -/
theorem empty_candidates (p : PC) (h : sat p) :
    ¬printedAbort p [] ∧ sat (fun e => p e ∧ ¬∃ m ∈ ([] : List PC), m e) := by
  simp [printedAbort, sat] at *
  assumption


namespace Call

/-- Example 2. Logical slots 0, 1, 2, 3 name x, v, c and the renamed return.
Symbolic slots 0, 1, 2, 3 name ĉ, x̂, ŷ and the fresh r̂. -/
@[expose] def spec : Spec where
  args := [(2, .lit (.nat 50)), (0, .lit (.nat 1))]
  pre := [readCell.target]
  post
    | .ok => [[pointsTo (variableAt 0) (variableAt 2),
        pureA ⟨[2], fun θ => do
          let .nat c ← θ 2 | none
          return decide (42 ≤ c)⟩,
        pureA ⟨[3, 1], fun θ => do
          let .nat r ← θ 3 | none
          let .nat v ← θ 1 | none
          return decide (r = v)⟩]]
    | _ => []
  witnesses := fun _ => []
  result := 3

/-- The substitution after evaluating f(50, 1). -/
@[expose] def args : Sub :=
  ⟨[0, 2], fun _ i => if i = 0 then some (.nat 1) else if i = 2 then some (.nat 50) else none⟩

/-- First candidate for the cell at address one. -/
@[expose] def first : Chunk := fun e => do
  let .nat x ← e[1]? | none
  return .cell x (.live (← e[0]?))

/-- The remainder after selecting the first candidate. -/
@[expose] def frame : Res :=
  [fun e => do
    let .nat y ← e[2]? | none
    return .cell y (.live (.nat 1)),
   fun _ => some (.cell 3 (.live (.nat 5)))]

/-- The explicit heap must also be well formed, in particular neither symbolic
address may alias the literal address three. The caller's store is arbitrary. -/
@[expose] def before (s : Store) : Sym :=
  ⟨fun _ => some s, first :: frame, fun e =>
    (∃ c x y, e[0]? = some (.nat c) ∧ e[1]? = some (.nat x) ∧ e[2]? = some (.nat y) ∧
      42 ≤ c ∧ x ≠ y) ∧ wfc (first :: frame) e⟩

/-- The selected branch after consuming the precondition. -/
@[expose] def residual (s : Store) : Sym :=
  let p := fun e => (before s).pc e ∧ ready readCell args e
  ⟨(before s).sto, frame, fun e => branch readCell args p first e ∧
    checkOut readCell args first e⟩

/-- Figure 5 instantiated by the matching plans and production relation of §6. -/
@[expose] def ops : Ops :=
  ⟨(fun m q θ s ρ t => ∃ l, q.Perm (targets l) ∧ planned θ.dom l ∧ Consume m l θ s ρ t),
    (fun q θ s => ∃ l, q.Perm (targets l) ∧ planned θ.dom l ∧ Abort l θ s), Produce⟩

/-- A family of valuations witnessing the chosen match and the fresh return. -/
@[expose] def witness (c y : Nat) : Env := [.nat c, .nat 1, .nat y, .nat c]

/-- Extend a concrete heap with a live cell. -/
@[expose] def addCell (h : Heap) (x v : Nat) : Heap :=
  fun n => if n = x then some (.live (.nat v)) else h n

private theorem add_join {h : Heap} {x : Nat} (v : Nat) (free : h x = none) :
    Join (single x (.live (.nat v))) h (addCell h x v) := by
  intro i
  by_cases hi : i = x
  · right
    subst i
    exact ⟨free, by simp [addCell, single]⟩
  · left
    simp [single, addCell, hi]

/-- The concrete frame has exactly two cells. -/
@[expose] def rest (y : Nat) : Heap := addCell (single 3 (.live (.nat 5))) y 1

private theorem frame_model (c : Nat) {y : Nat} (h : y ≠ 3) :
    models opaquePreds (witness c y) frame (rest y) :=
  ⟨_, _, add_join 1 (by simp [single, h]), rfl, _, _, right_unit _, rfl, rfl⟩

private theorem cell_match (c y : Nat) :
    checkOut readCell args first (witness c y) := by
  let θ := (readCell.learn args first).val (witness c y)
  have b : bound θ readCell.target.vars := by
    change bound θ [0, 1]
    intro n hn
    simp at hn
    rcases hn with rfl | rfl
    · exact ⟨.nat 1, rfl⟩
    · exact ⟨.nat c, rfl⟩
  change Term.eval _ θ = _
  rw [Term.eval, ite_eq_left b]
  rfl

private theorem chosen (s : Store) {c y : Nat} (hc : 42 ≤ c) (hy : 1 ≠ y) (hf : y ≠ 3) :
    (residual s).pc (witness c y) := by
  have free : rest y 1 = none := by simp [rest, addCell, single, hy]
  have heap : wfc (first :: frame) (witness c y) :=
    ⟨_, _, _, add_join c free, rfl, frame_model c hf⟩
  exact ⟨⟨⟨⟨⟨c, 1, y, rfl, rfl, rfl, hc, hy⟩, heap⟩, ⟨.cell 1, rfl⟩⟩,
    .cell 1 (.live (.nat c)), rfl, rfl⟩, cell_match c y⟩

/-- The selected execution learns ĉ in slot v and removes only the first chunk. -/
theorem consume (s : Store) :
    inputs spec (before s) args ∧
    ops.cons .ux spec.pre args (before s) (readCell.learn args first) (residual s) := by
  have h := chosen s (c := 42) (y := 2) (by decide) (by decide) (by decide)
  refine ⟨⟨?_, ?_⟩, [readCell], List.Perm.refl _, ?_,
    .next (.matched (.ux ⟨_, h.1.1⟩) (.spatial (List.Perm.refl _)) ⟨_, h.1⟩
      (.ux ⟨_, h⟩)) .done⟩
  · intro a ha
    simp [spec] at ha
    rcases ha with rfl | rfl <;> simp [args]
  · intro e u _ _ a ha
    simp [spec] at ha
    rcases ha with rfl | rfl
    · exact ⟨.nat 50, rfl, rfl⟩
    · exact ⟨.nat 1, rfl, rfl⟩
  · simp [planned, args, Instr.names, readCell, pointsTo, variableAt]


/-- The matching implementation used for the example satisfies all call obligations
on this specification and initial state. -/
theorem laws (s : Store) (d : Preds) : Contract ops d .ux spec args (before s) 3 := by
  have wf : (before s).wf := by
    have h := chosen s (c := 42) (y := 2) (by decide) (by decide) (by decide)
    exact ⟨⟨_, h.1.1.1⟩, fun _ hp => ⟨⟨s, rfl⟩, hp.2⟩⟩
  have sub : args.wf (before s).pc := by
    intro _ _ n hn
    simp [args] at hn
    rcases hn with rfl | rfl
    · exact ⟨.nat 1, rfl⟩
    · exact ⟨.nat 50, rfl⟩
  refine ⟨⟨?_, by intro h; contradiction⟩, ?_⟩
  · rintro _ _ ⟨_, perm, plan, run⟩
    exact consume_sound perm plan wf sub run
  · rintro _ _ ⟨_, perm, plan, run⟩ _ _ _ _
    exact theorem6_produce (consume_sound (d := d) perm plan wf sub run).2.1

private theorem post (c y : Nat) :
    anyOf opaquePreds ((freshSub spec .ok (readCell.learn args first) 3).val (witness c y))
      (spec.post .ok) (single 1 (.live (.nat 50))) := by
  let θ := (freshSub spec .ok (readCell.learn args first) 3).val (witness c y)
  have b : bound θ [0, 2] := by
    intro n hn
    simp at hn
    rcases hn with rfl | rfl
    · exact ⟨.nat 1, rfl⟩
    · exact ⟨.nat 50, rfl⟩
  have b' : bound θ [2] := by
    intro n hn
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨.nat 50, rfl⟩
  have b'' : bound θ [3, 1] := by
    intro n hn
    simp at hn
    rcases hn with rfl | rfl <;> exact ⟨.nat c, rfl⟩
  change anyOf opaquePreds θ _ _
  refine ⟨_, List.mem_cons_self, _, _, right_unit _, ?_, _, _, right_unit _, ?_,
    _, _, right_unit _, ?_, rfl⟩
  all_goals
    simp only [interp, Term.eval, pointsTo, pureA, variableAt, List.cons_append,
      List.nil_append, b, b', b'', ↓reduceIte]
    first
    | rfl
    | change meaning opaquePreds
        (if some (decide (c = c)) = some true then some .pure else none) empty
      simp [meaning, Piece.mean, emp]

/-- Example 2, Figure 5. The first matching branch of f(50, 1) can return the
old contents of address one to the caller's y, install 50 at that address,
and preserve both frame cells. The proof uses the full Invoke relation. -/
theorem example2 (s : Store) {c y : Nat} (hc : 42 ≤ c) (hy : 1 ≠ y) (hf : y ≠ 3) :
    ∃ out, Invoke ops .ux spec "y" args (before s) 3 .ok out ∧
      out.holds opaquePreds (witness c y)
        ⟨install "y" .ok (.nat c) s, addCell (rest y) 1 50⟩ := by
  have h : (residual s).holds opaquePreds (witness c y) ⟨s, rest y⟩ :=
    ⟨chosen s hc hy hf, rfl, frame_model c hf⟩
  have free : rest y 1 = none := by simp [rest, addCell, single, hy]
  obtain ⟨r, p, prod, _, _, holds⟩ := produce_complete h (post c y) (add_join 50 free).symm
  refine ⟨_, .make (Or.inl rfl) (Nat.le_refl 3) (consume s).2 prod, ⟨holds.1, ?_⟩,
    rfl, holds.2.2⟩
  exact Nat.le_refl 1

end Call

end Examples

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
