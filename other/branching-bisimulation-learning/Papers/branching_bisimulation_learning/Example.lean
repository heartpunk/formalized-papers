module

/- Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
Branching Bisimulation Learning, CAV 2025, pp. 161–184.
https://doi.org/10.1007/978-3-031-98685-7_8
© The Authors 2025, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.branching_bisimulation_learning.Loop

@[expose] public section

namespace Papers.branching_bisimulation_learning

namespace Example

/-- Both program variables are arbitrary integers. -/
abbrev State := Int × Int

/-- Figure 4a, totalized at termination, duplicating deterministic steps. -/
def next (s : State) (i : Fin 2) : State :=
  if s.1 ≤ 0 then s
  else if 2 * s.1 ≤ s.2 ∧ i = 0 then (s.1 - s.2, s.2)
  else (s.1, s.2 - s.1)

/-- Figure 5, with the observation test fixed and a parameterized split. -/
def tree : Tree Int State 3 :=
  .node (fun _ s => decide (s.1 ≤ 0)) (.leaf 0)
    (.node (fun z s => decide (z * s.1 ≤ s.2)) (.leaf 1) (.leaf 2))

/-- The final classifier, naming a, b, c by 0, 1, 2. -/
def cls : State → Fin 3 := tree.run 2

theorem classify (s : State) :
    cls s = if s.1 ≤ 0 then 0 else if 2 * s.1 ≤ s.2 then 1 else 2 := by
  simp [cls, tree, Tree.run]

/-- Fixed observation predicates are respected for every choice of split. -/
theorem labels (z : Int) (s t : State) (h : tree.run z s = tree.run z t) :
    s.1 ≤ 0 ↔ t.1 ≤ 0 := by
  have obs (u : State) : tree.run z u = 0 ↔ u.1 ≤ 0 := by
    by_cases hs : u.1 ≤ 0 <;> by_cases hy : z * u.1 ≤ u.2 <;>
      simp [tree, Tree.run, hs, hy]
  rw [← obs s, ← obs t, h]

/-- Our witness, not reported parameters. It is only used in the b fiber. -/
def rank (s t : State) : Nat := s.2.toNat + t.2.toNat

theorem a_iff (s : State) : cls s = 0 ↔ s.1 ≤ 0 := by
  rw [classify]
  by_cases hs : s.1 ≤ 0 <;> by_cases h₁ : 2 * s.1 ≤ s.2 <;> simp [hs, h₁]
  all_goals first | contradiction | omega

theorem b_iff (s : State) : cls s = 1 ↔ 0 < s.1 ∧ 2 * s.1 ≤ s.2 := by
  rw [classify]
  by_cases hs : s.1 ≤ 0 <;> by_cases h₁ : 2 * s.1 ≤ s.2 <;> simp [hs, h₁]
  all_goals first | contradiction | omega

theorem c_iff (s : State) : cls s = 2 ↔ 0 < s.1 ∧ s.2 < 2 * s.1 := by
  rw [classify, ← Int.not_le, ← Int.not_le]
  by_cases hs : s.1 ≤ 0 <;> by_cases h₁ : 2 * s.1 ≤ s.2 <;> simp [hs, h₁]

theorem stopped {s : State} (h : cls s = 0) (i : Fin 2) : cls (next s i) = 0 := by
  simpa [next, (a_iff s).mp h] using h

theorem diverging {s : State} (h : cls s = 2) (i : Fin 2) : cls (next s i) = 2 := by
  obtain ⟨hx, hy⟩ := (c_iff s).mp h
  rw [c_iff]
  rw [next, ite_eq_right (Int.not_le.mpr hx), ite_eq_right (fun h => Int.not_le.mpr hy h.1)]
  exact ⟨hx, show s.2 - s.1 < 2 * s.1 by omega⟩

theorem halt {s : State} (h : cls s = 1) : cls (next s 0) = 0 := by
  obtain ⟨hx, hy⟩ := (b_iff s).mp h
  rw [a_iff]
  simp [next, Int.not_le.mpr hx, hy]
  omega

theorem descend {s : State} (h : cls s = 1) :
    (cls (next s 1) = 1 ∨ cls (next s 1) = 2) ∧ (next s 1).2.toNat < s.2.toNat := by
  obtain ⟨hx, hy⟩ := (b_iff s).mp h
  rw [b_iff, c_iff]
  rw [next, ite_eq_right (Int.not_le.mpr hx),
    ite_eq_right (fun h => (by decide : (1 : Fin 2) ≠ 0) h.2)]
  refine ⟨?_, show (s.2 - s.1).toNat < s.2.toNat by omega⟩
  by_cases ge : 2 * s.1 ≤ s.2 - s.1
  · exact .inl ⟨hx, ge⟩
  exact .inr ⟨hx, Int.not_le.mp ge⟩

/-- All ordered pairs, including two different states of class b where the
decrement branch exits for just one side. -/
theorem valid (s t : State) (h : cls s = cls t) :
    psi next (fun x y => cls x = cls y) rank s t := by
  intro i
  by_cases a : cls s = 0
  · exact .inl ⟨i, (stopped a i).trans (stopped (h.symm.trans a) i).symm⟩
  by_cases c : cls s = 2
  · exact .inl ⟨i, (diverging c i).trans (diverging (h.symm.trans c) i).symm⟩
  have bs : cls s = 1 := by omega
  have bt := h.symm.trans bs
  by_cases zero : i = 0
  · subst i; exact .inl ⟨0, (halt bs).trans (halt bt).symm⟩
  have one : i = 1 := by omega
  subst i
  obtain ⟨hs, ds⟩ := descend bs
  obtain ⟨ht, dt⟩ := descend bt
  rcases hs with stay | leave
  · exact .inr (.inl ⟨bs.trans stay.symm, Nat.add_lt_add ds ds⟩)
  rcases ht with stay | leave'
  · exact .inr (.inr ⟨1, bt.trans stay.symm, Nat.add_lt_add_left dt _⟩)
  exact .inl ⟨1, leave.trans leave'.symm⟩

/-- Figure 5c satisfies Definition 4 on the entire integer plane. -/
theorem figureFour : Bisim (edgeOf next) (fun x y => cls x = cls y)
    (fun s t => s.1 ≤ 0 ↔ t.1 ≤ 0) :=
  corollaryOne tree.run (fun _ : Unit => rank) labels 2 () valid

/-- Every classifier name is realized by an initial input. -/
theorem inhabited (c : Fin 3) : initial cls (fun _ => True) c := by
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨(0,0), rfl, trivial⟩
  · exact ⟨(1,2), rfl, trivial⟩
  exact ⟨(1,0), rfl, trivial⟩

/-- All nine entries of Figure 4b. At (1,2) both branches leave b, even
though (1,3) has a transition inside b. -/
theorem quotient (c d : Fin 3) :
    abstractStep (edgeOf next) cls c d ↔
    (c = d ∧ c ≠ 1) ∨ (c = 1 ∧ d ≠ 1) := by
  unfold abstractStep
  by_cases eq : c = d
  · rw [ite_eq_left eq]
    subst d
    constructor
    · intro all
      refine .inl ⟨rfl, ?_⟩
      intro b
      subst c
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := all (1,2) rfl
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> contradiction
    intro h s hs
    have ne : c ≠ 1 := h.elim And.right And.right
    have : c = 0 ∨ c = 2 := (by decide : ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2) c ne
    rcases this with rfl | rfl
    · exact ⟨_, ⟨0, rfl⟩, stopped hs 0⟩
    exact ⟨_, ⟨0, rfl⟩, diverging hs 0⟩
  rw [ite_eq_right eq]
  constructor
  · rintro ⟨s, _, hs, ⟨i, rfl⟩, hd⟩
    by_cases a : c = 0
    · exact False.elim (eq (a.trans ((stopped (hs.trans a) i).symm.trans hd)))
    by_cases z : c = 2
    · exact False.elim (eq (z.trans ((diverging (hs.trans z) i).symm.trans hd)))
    have b : c = 1 := by omega
    exact .inr ⟨b, fun e => eq (b.trans e.symm)⟩
  rintro (⟨e, _⟩ | ⟨rfl, ne⟩)
  · exact False.elim (eq e)
  have : d = 0 ∨ d = 2 := (by decide : ∀ i : Fin 3, i ≠ 1 → i = 0 ∨ i = 2) d ne
  rcases this with rfl | rfl
  · exact ⟨(1,2), _, rfl, ⟨0, rfl⟩, rfl⟩
  exact ⟨(1,2), _, rfl, ⟨1, rfl⟩, rfl⟩

/-- A two-point parameter family for an independent replay of Figure 3. -/
def family (b : Bool) : State → Fin 3 := tree.run (if b then 2 else 1)

/-- First try the split at y = x. -/
def learner := search next family (fun _ : Unit => rank) [(false, ()), (true, ())]

/-- One pair catches the incorrect candidate. -/
def verifier := challenge next family (fun _ : Unit => rank) [((1,2),(1,1))]

theorem separates : verifier (false, ()) = some ((1,2),(1,1)) := by decide

theorem complete (p : Bool × Unit) (h : verifier p = none) (s t : State) :
    accepts next (family p.1) rank (s,t) := by
  rcases p with ⟨b, ⟨⟩⟩
  cases b with
  | false => rw [separates] at h; contradiction
  | true => exact (accepts_iff _ _ _ s t).mpr (valid s t)

/-- Two iterations, with the first counterexample incorporated in the second. -/
theorem replay : loop learner verifier 1 [] = none ∧
    loop learner verifier 2 [] = some (true, ()) := by decide

/-- Validity for any successful return from the executable loop. -/
theorem learned (n : Nat) (p : Bool × Unit) (ok : loop learner verifier n [] = some p) :
    Bisim (edgeOf next) (fun s t => family p.1 s = family p.1 t)
      (fun s t => s.1 ≤ 0 ↔ t.1 ≤ 0) :=
  sound next family (fun _ : Unit => rank) (fun b => labels (if b then 2 else 1))
    learner verifier complete n [] p ok


/-- Resolve every non-deterministic choice with a fixed index. -/
def run (s : State) (i : Fin 2) : Nat → State :=
  Nat.rec s (fun _ u => next u i)

theorem run_path (s : State) (i : Fin 2) : Path (edgeOf next) (run s i) :=
  fun _ => ⟨i, rfl⟩

/-- The specific branching-time assertion of §6.1, p. 176. -/
theorem both_behaviors (s : State) :
    cls s = 1 ↔
      (∃ p : Nat → State, p 0 = s ∧ Path (edgeOf next) p ∧ ∃ n, (p n).1 ≤ 0) ∧
      (∃ q : Nat → State, q 0 = s ∧ Path (edgeOf next) q ∧ ∀ n, 0 < (q n).1) := by
  constructor
  · intro h
    refine ⟨⟨run s 0, rfl, run_path _ _, 1, (a_iff _).mp (halt h)⟩,
      run s 1, rfl, run_path _ _, ?_⟩
    intro n
    induction n with
    | zero => exact ((b_iff s).mp h).1
    | succ n ih =>
      change 0 < (next (run s 1 n) 1).1
      rw [next, ite_eq_right (Int.not_le.mpr ih),
        ite_eq_right (fun e => (by decide : (1 : Fin 2) ≠ 0) e.2)]
      exact ih
  rintro ⟨⟨p, hp, path, n, hn⟩, ⟨q, hq, _, positive⟩⟩
  have hx := positive 0
  rw [hq] at hx
  apply (b_iff _).mpr
  refine ⟨hx, ?_⟩
  by_cases ge : 2 * s.1 ≤ s.2
  · exact ge
  have inv (j : Nat) : cls (p j) = 2 := by
    induction j with
    | zero => rw [hp]; exact (c_iff s).mpr ⟨hx, Int.not_le.mp ge⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := path j
      rw [← hi]
      exact diverging ih i
  exact False.elim (Int.not_le.mpr ((c_iff _).mp (inv n)).1 hn)

end Example
end Papers.branching_bisimulation_learning
