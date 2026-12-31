module

/- Arpita Dutta, Rasool Maghareh, Joxan Jaffar, Sangharatna Godboley and Xiao Liang Yu,
TracerX: Pruning Dynamic Symbolic Execution with Deletion and Weakest Precondition
Interpolation (Competition Contribution), FASE 2024, pp. 320–325, §1.
https://doi.org/10.1007/978-3-031-57259-3_19
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Independent formalization, counterexamples and repairs. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.tracerx_fase_2024.Paths

@[expose] public section
namespace Papers.tracerx_fase_2024

/-- Three independent input bits and the mutable integer on p. 321. -/
structure Input where
  /-- First branch. -/
  b₁ : Bool
  /-- Second branch. -/
  b₂ : Bool
  /-- Third branch. -/
  b₃ : Bool
  /-- Integer register. -/
  x : Int

/-- The assumption precedes the point at which the paper states the WP. -/
def admitted (s : Input) := !(s.b₁ && !s.b₂ && !s.b₃)

/-- Final assertion. -/
def target (s : Input) := decide (s.x ≤ 24)

/-- Conditional addition followed by the shared suffix. -/
def addChoice (b : Input → Bool) (u v : Int) (next : Tree Input) : Tree Input :=
  branch b (.step (.assign fun s => {s with x := s.x + u}) next)
    (.step (.assign fun s => {s with x := s.x + v}) next)

/-- The p. 321 program at the first conditional. -/
def three : Tree Input :=
  addChoice Input.b₁ 3 2 (addChoice Input.b₂ 5 7 (addChoice Input.b₃ 9 14 .leaf))

/-- Both displayed implications, read as cases distinguished by the first guard. -/
def printed (s : Input) : Prop :=
  (s.b₁ = true → (s.b₂ = false ∧ s.b₃ = true ∧ s.x ≤ 7) ∨ (s.b₂ = true ∧ s.x ≤ 4)) ∧
  (s.b₁ = false → s.x < 3)

/-- The bound after accounting for all three updates. -/
def bound (s : Input) : Int :=
  24 - (if s.b₁ then 3 else 2) - (if s.b₂ then 5 else 7) - (if s.b₃ then 9 else 14)

theorem exact_bound (s : Input) :
    treeWP three target s = true ↔ s.x ≤ bound s := by
  rw [tree_exact]
  obtain ⟨a,b,c,x⟩ := s
  cases a <;> cases b <;> cases c <;>
    simp [three, addChoice, outcomes_branch, outcomes, target, bound] <;> omega

theorem eight_paths : (paths three).length = 8 := by decide

theorem printed_fails :
    let s : Input := ⟨true,true,false,4⟩
    let t : Input := ⟨false,true,true,5⟩
    admitted s = true ∧ printed s ∧ treeWP three target s = false ∧
    admitted t = true ∧ ¬ printed t ∧ treeWP three target t = true := by
  dsimp only
  refine ⟨by decide, by simp [printed], by decide, by decide, by simp [printed], by decide⟩

theorem with_assumption (s : Input) :
    treeWP (.step (.assume admitted) three) target s = true ↔
      (admitted s = true → s.x ≤ bound s) := by
  rw [← exact_bound, tree_exact, tree_exact]
  cases h : admitted s <;> simp [outcomes, h]

/-- The best uniform integer bound for each first branch, quantifying over
both remaining choices subject to the printed assumption. -/
theorem uniform_bound (a : Bool) (x : Int) :
    (∀ b c, admitted ⟨a,b,c,x⟩ = true → treeWP three target ⟨a,b,c,x⟩ = true) ↔
      x ≤ (if a then 2 else 1) := by
  cases a <;> simp [Bool.forall_bool, exact_bound, admitted, bound] <;> omega

/-- The assignment x := z+2 acts on a pair (x,z). -/
def plusTwo : Stmt (Int × Int) := .assign (fun s => (s.2 + 2, s.2))

theorem assignment_exact (x z : Int) :
    pre plusTwo (fun s => decide (s.1 ≤ 15)) (x,z) = true ↔ z ≤ 13 := by
  simp [pre, plusTwo]
  omega

theorem printed_assignment_fails :
    (0 : Int) ≤ 13 ∧ pre plusTwo (fun s => decide (s.1 ≤ 15)) (0,14) = false := by
  decide

/-- The p. 322 remainder example as a guarded command. -/
def guarded : Stmt (Int × Int) := .assume (fun s => decide (s.1 > s.2 - 2))

/-- The exact WP at a fixed pair, prior to forgetting x. -/
theorem guarded_exact (x z : Int) :
    pre guarded (fun s => decide (s.1 > 0)) (x,z) = true ↔ (x > z - 2 → x > 0) := by
  simp [pre, guarded]
  omega

theorem guard_uniform (z : Int) :
    (∀ x, pre guarded (fun s => decide (s.1 > 0)) (x,z) = true) ↔ z ≥ 2 := by
  simp only [guarded_exact]
  constructor
  · intro h
    specialize h 0
    omega
  · intro h x
    omega

theorem printed_guard_strict :
    (∀ x, pre guarded (fun s => decide (s.1 > 0)) (x,2) = true) ∧ ¬ ((2 : Int) > 2) :=
  ⟨(guard_uniform 2).mpr (by decide), by decide⟩

/-- Disjoining the two implications literally, as suggested by the prose
on p. 321, always leaves one implication with a false antecedent. -/
theorem literal_disjunction (s : Input) :
    (s.b₁ = true → (s.b₂ = false ∧ s.b₃ = true ∧ s.x ≤ 7) ∨ (s.b₂ = true ∧ s.x ≤ 4)) ∨
    (s.b₁ = false → s.x < 3) := by
  cases s.b₁ <;> simp

end Papers.tracerx_fase_2024
