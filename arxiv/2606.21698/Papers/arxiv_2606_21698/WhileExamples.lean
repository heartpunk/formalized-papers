module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes Examples 4
and 7 and tests a loop from Figure 1. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Coverage
public import Papers.arxiv_2606_21698.Paths
public import Papers.arxiv_2606_21698.While

public section

namespace Papers.arxiv_2606_21698.While

/-- Variable zero stands for x. Other variables are initially zero. -/
@[expose] def input (n : Int) : State lang := fun x => if x = 0 then n else 0

/-- The guard x < 0 of the absolute-value program. -/
@[expose] def negative : Test := lt (.var 0) (lit 0)

/-- The assignment x := 0 − x. -/
@[expose] def negateX : Stmt := assign 0 (sub (lit 0) (.var 0))

/-- Example 4. Negate a negative input and skip otherwise. -/
@[expose] def absProgram : Stmt := ite negative negateX skip

private theorem skip_enabled : Enabled skip := fun i => Fin.elim0 i

private theorem negate_enabled : Enabled negateX := fun i => Fin.elim0 i

private theorem pair_enabled {p q : Stmt} (hp : Enabled p) (hq : Enabled q) :
    ∀ i, Enabled (pair p q i) := by
  intro i
  refine Fin.cases hp (fun j => ?_) i
  exact Fin.cases hq (fun j => Fin.elim0 j) j

private theorem abs_enabled : Enabled absProgram := pair_enabled negate_enabled skip_enabled

/-- Example 4. Starting at −42, the first transition selects the assignment.
The second terminates with 42 in x and leaves the rest of the store unchanged. -/
theorem abs_negative : Path (CStep spec) (start absProgram (input (-42)))
    [start negateX (input (-42)), ⟨.stop, input 42⟩] := by
  refine .cons ⟨abs_enabled, rfl⟩ (.cons ⟨negate_enabled, ?_⟩ (.nil _))
  apply congrArg (Concrete.mk .stop)
  funext x
  cases x <;> rfl

/-- On input 42 the other branch executes skip and leaves the entire store unchanged. -/
theorem abs_positive : Path (CStep spec) (start absProgram (input 42))
    [start skip (input 42), ⟨.stop, input 42⟩] :=
  .cons ⟨abs_enabled, rfl⟩ (.cons ⟨skip_enabled, rfl⟩ (.nil _))

/-- Example 7. Lift the two concrete steps of Example 4, preserving the intermediate
assignment, the final value and feasibility at every point. -/
theorem abs_symbolic : ∃ xs, Path (SStep spec) (initial absProgram) xs ∧
    (∀ z ∈ initial absProgram :: xs, Feasible (input (-42)) z) ∧
    xs.map (realize (input (-42))) = [start negateX (input (-42)), ⟨.stop, input 42⟩] ∧
    xs.length = 2 :=
  completeness spec absProgram (input (-42)) _ abs_negative

/-- The assignment (b = true) or skip (b = false) with trigger polarity t. -/
@[expose] def absLeaf (b : Bool) (φ : Test) (t : Bool) : Symbolic lang :=
  if b then
    applySymbolic spec (.assign 0 (sub (lit 0) (.var 0))) Fin.elim0 .var φ Fin.elim0 t
  else
    applySymbolic spec .skip Fin.elim0 .var φ Fin.elim0 t

private theorem leaf_step (b : Bool) (φ : Test) (t : Bool) :
    symbolic spec (if b then negateX else skip) .var φ (absLeaf b φ t) := by
  cases b
  · change symbolic spec skip .var φ _
    unfold skip symbolic
    exact ⟨Fin.elim0, t, fun i => Fin.elim0 i, rfl⟩
  · change symbolic spec negateX .var φ _
    unfold negateX assign symbolic
    exact ⟨Fin.elim0, t, fun i => Fin.elim0 i, rfl⟩

private theorem leaf_feasible (v : State lang) (b : Bool) (φ : Test) (t : Bool) :
    Feasible v (absLeaf b φ t) ↔ truth (L := lang) v φ = true ∧ t = true := by
  unfold absLeaf
  split <;> erw [feasible_rule] <;>
    exact ⟨fun h => ⟨h.1, h.2.1.symm⟩, fun h => ⟨h.1, h.2.symm, fun i => Fin.elim0 i⟩⟩

/-- Definition 7 retains the conditions of both premises. The flags a and k select
the assignment and skip triggers respectively. The outer trigger b selects the branch. -/
@[expose] def absBranch (b a k : Bool) : Symbolic lang :=
  applySymbolic spec (.ite negative) (pair negateX skip) .var (top lang)
    (pair (absLeaf true (top lang) a) (absLeaf false (top lang) k)) b

/-- Both polarities of each premise give derivations of the symbolic conditional. -/
theorem abs_branch_step (b a k : Bool) : SStep spec (initial absProgram) (absBranch b a k) := by
  change symbolic spec absProgram .var (top lang) _
  unfold absProgram ite symbolic
  refine ⟨pair (absLeaf true (top lang) a) (absLeaf false (top lang) k), b, ?_, rfl⟩
  intro i
  change Fin 2 at i
  refine Fin.cases (leaf_step true (top lang) a) (fun j => ?_) i
  exact Fin.cases (leaf_step false (top lang) k) (fun j => Fin.elim0 j) j

/-- An unused premise with trigger ¬⊤ makes the entire branch infeasible. -/
theorem abs_branch_feasible (v : State lang) (b a k : Bool) :
    Feasible v (absBranch b a k) ↔ decide (v 0 < 0) = b ∧ a = true ∧ k = true := by
  unfold absBranch
  erw [feasible_rule]
  constructor
  · rintro ⟨_, hb, h⟩
    exact ⟨hb, ((leaf_feasible v true (top lang) a).mp (h (0 : Fin 2))).2,
      ((leaf_feasible v false (top lang) k).mp (h (1 : Fin 2))).2⟩
  · rintro ⟨hb, rfl, rfl⟩
    refine ⟨rfl, hb, ?_⟩
    intro i
    change Fin 2 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact Fin.cases rfl (fun j => Fin.elim0 j) j

/-- Example 7. Both final polarities yield the same value of x. Feasible paths use ⊤ in
all three nullary transitions and choose the branch matching the sign of x. -/
theorem abs_final (v : State lang) (b a k t : Bool) :
    let y := absBranch b a k
    let z := absLeaf b y.pc t
    SStep spec y z ∧ z.prog = .stop ∧ (realize v z).store 0 = (if b then 0 - v 0 else v 0) ∧
      (Feasible v z ↔ (decide (v 0 < 0) = b ∧ a = true ∧ k = true) ∧ t = true) := by
  intro y z
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases b
    · exact leaf_step false y.pc t
    · exact leaf_step true y.pc t
  · cases b <;> rfl
  · cases b <;> rfl
  · exact (leaf_feasible v b y.pc t).trans (and_congr_left' (abs_branch_feasible v b a k))

private theorem concrete_eq {x y : Concrete lang} (hp : x.prog = y.prog)
    (hs : x.store = y.store) : x = y := by
  cases x
  cases y
  cases hp
  cases hs
  rfl

private theorem seq_eq {f : Fin 2 → Stmt} {p q : Stmt} (hp : f 0 = p) (hq : f 1 = q) :
    Program.node (L := lang) Cmd.seq f = seq p q := by
  apply congrArg (Program.node (L := lang) Cmd.seq)
  funext i
  change Fin 2 at i
  refine Fin.cases hp (fun j => ?_) i
  exact Fin.cases hq (fun j => Fin.elim0 j) j

/-- Figure 1. The loop unrolls once, negates x and exits before the final skip.
The outer sequence uses seq-n twice and then seq-0. -/
theorem loop_once :
    let p := loop negative negateX
    Path (CStep spec) (start (seq p skip) (input (-42)))
      [start (seq (seq negateX p) skip) (input (-42)), start (seq p skip) (input 42),
       start skip (input 42), ⟨.stop, input 42⟩] := by
  intro p
  have body : Enabled p := fun _ => negate_enabled
  have outer : Enabled (seq p skip) := pair_enabled body skip_enabled
  have inner : Enabled (seq negateX p) := pair_enabled negate_enabled body
  have unrolled : Enabled (seq (seq negateX p) skip) := pair_enabled inner skip_enabled
  refine .cons ⟨outer, ?_⟩ (.cons ⟨unrolled, ?_⟩ (.cons ⟨outer, rfl⟩
    (.cons ⟨skip_enabled, rfl⟩ (.nil _))))
  · apply concrete_eq
    · apply seq_eq
      · exact seq_eq rfl rfl
      · rfl
    · rfl
  · apply concrete_eq
    · exact seq_eq rfl rfl
    · funext x
      cases x <;> rfl

/-- A closed counterexample to the unrestricted disjunction in Proposition 1.
Even though seq-0 ignores the second premise's result, the premise itself is required. -/
theorem seq_boundary :
    let x := initial (seq skip .stop)
    Feasible (input 0) x ∧ ¬ ∃ b, Outgoing spec x b ∧ truth (input 0) b = true := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, ⟨y, step, _⟩, _⟩
  exact (nested_boundary spec (input 0) .seq (pair skip .stop) (1 : Fin 2) rfl).2.1 y step

end Papers.arxiv_2606_21698.While
