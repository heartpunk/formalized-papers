module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Motion

variable {V : Type}

/-- The value of the loop-invariant P and the costs of P and Q depend on parameters
fixed throughout Figure 8. The Q step receives i and the previous y. -/
def body (p : V) (q : Nat → V → V) (cp cq : Nat) :
    Nat → Nat → V × V → (V × V) × Nat
  | 0, _, s => (s, 0)
  | n+1, i, s =>
    let rest := body p q cp cq n (i+1) (p, q i s.2)
    (rest.1, cp + cq + 2 + rest.2)

/-- After code motion the body only updates y and charges Q and the loop overhead. -/
def rest (q : Nat → V → V) (cq : Nat) : Nat → Nat → V → V × Nat
  | 0, _, y => (y, 0)
  | n+1, i, y =>
    let r := rest q cq n (i+1) (q i y)
    (r.1, cq + 2 + r.2)

/-- The two programs, including their common fixed overhead and the hoisted P. -/
def before (p : V) (q : Nat → V → V) (cp cq n : Nat) (s : V × V) :=
  let r := body p q cp cq n 0 s
  (r.1, 2 + r.2)

/-- Output model of Figure 8. -/
def after (p : V) (q : Nat → V → V) (cp cq n : Nat) (s : V × V) :=
  let r := rest q cq n 0 s.2
  ((p, r.1), 2 + cp + r.2)

theorem costs (p : V) (q : Nat → V → V) (cp cq n i : Nat) (s : V × V) :
    (body p q cp cq n i s).2 = n * (cp + cq + 2) ∧
    (rest q cq n i s.2).2 = n * (cq + 2) := by
  induction n generalizing i s with
  | zero => simp [body, rest]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (i+1) (p, q i s.2)
    simp only [body, rest, a, b, Nat.succ_mul]
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem hoist (p : V) (q : Nat → V → V) (cp cq n i : Nat) (s : V × V) :
    (body p q cp cq (n+1) i s).1 = (p, (rest q cq (n+1) i s.2).1) ∧
    (body p q cp cq (n+1) i s).2 = cp + (rest q cq (n+1) i s.2).2 + n * cp := by
  constructor
  · induction n generalizing i s with
    | zero => rfl
    | succ n ih => exact ih (i+1) (p, q i s.2)
  · obtain ⟨a,b⟩ := costs p q cp cq (n+1) i s
    rw [a,b]
    simp only [Nat.succ_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem positiveTrips (p : V) (q : Nat → V → V) (cp cq n : Nat) (s : V × V) :
    (before p q cp cq (n+1) s).1 = (after p q cp cq (n+1) s).1 ∧
    (before p q cp cq (n+1) s).2 = (after p q cp cq (n+1) s).2 + n * cp := by
  obtain ⟨a,b⟩ := hoist p q cp cq n 0 s
  exact ⟨a, by simp only [before, after, b, Nat.add_assoc]⟩

/-- Zero trips can increase the cost and change x. One trip gives equality even
with a strictly positive cost for P. -/
theorem boundaries :
    let q := fun (_ : Nat) (y : Bool) => y
    let a := before true q 1 1
    let b := after true q 1 1
    let s := (false, false)
    (a 0 s).2 < (b 0 s).2 ∧ (a 0 s).1 ≠ (b 0 s).1 ∧ (a 1 s).2 = (b 1 s).2 := by decide

end Motion

namespace Pipeline

/-- Figure 9 with distinct arrays and defined accesses. -/
structure Arrays (V : Type) where
  /-- First array. -/
  a : Store Nat V
  /-- Carried array. -/
  b : Store Nat V
  /-- Output array. -/
  c : Store Nat V

variable {V : Type}

/-- First two statements. The second read uses the updated array. -/
def first (i : Nat) (s : Arrays V) : Arrays V :=
  let a := applyPatch (write i (s.b i)) s.a
  ⟨a, s.b, applyPatch (write i (a i)) s.c⟩

/-- The statement moved to the start of the iteration. -/
def third (i : Nat) (s : Arrays V) : Arrays V :=
  { s with b := applyPatch (write (i+1) (s.b i)) s.b }

theorem move (i : Nat) (s : Arrays V) :
    third i (first i s) = first i (third i s) := by
  have e : (third i s).b i = s.b i := by
    unfold third applyPatch write
    dsimp only
    rw [ite_eq_right (Ne.symm (Nat.succ_ne_self i))]
    rfl
  unfold first
  rw [e]
  rfl

/-- The original and restructured loops, with n−1 actual iterations. -/
def run (step : Nat → Arrays V → Arrays V) : Nat → Nat → Arrays V → Arrays V
  | 0, _, s => s
  | k+1, i, s => run step k (i+1) (step i s)

theorem reposition (n : Nat) (s : Arrays V) :
    run (fun i => third i ∘ first i) (n-1) 0 s =
    run (fun i => first i ∘ third i) (n-1) 0 s := by
  have e : (fun i => third (V := V) i ∘ first i) = (fun i => first i ∘ third i) :=
    funext fun i => funext (move i)
  rw [e]

/-- In a two-stage pipeline the producer can already be ahead of the consumer. -/
theorem later (i k : Nat) (s : Arrays V) (h : i ≤ k) :
    third k (first i s) = first i (third k s) := by
  have e : (third k s).b i = s.b i := by
    unfold third applyPatch write
    dsimp only
    rw [ite_eq_right (show i ≠ k+1 by omega)]
    rfl
  unfold first
  rw [e]
  rfl

/-- Page 39. The two stages execute in index order. Before statements 1 and 2
of iteration i+1, statement 3 of iteration i must have run. There is no extra
same-iteration constraint. The counters record how many items each stage finished. -/
inductive Interleave (s : Arrays V) : Nat → Nat → Arrays V → Prop where
  /-- Empty pipeline. -/
  | start : Interleave s 0 0 s
  /-- Produce at index i. -/
  | send {i j t} (r : Interleave s i j t) : Interleave s (i+1) j (third i t)
  /-- Consume at index j when all earlier producer indices are finished. -/
  | receive {i j t} (r : Interleave s i j t) (ready : j ≤ i) :
      Interleave s i (j+1) (first j t)

/-- A reference execution of the completed steps, with producer steps first. -/
def staged (s : Arrays V) (i j : Nat) := run first j 0 (run third i 0 s)

theorem runLast (step : Nat → Arrays V → Arrays V) (n i : Nat) (s : Arrays V) :
    run step (n+1) i s = step (i+n) (run step n i s) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, run]
    rw [show i+1+n = i+(n+1) by omega]

/-- Producer step i can pass consumer indices 0 through i. -/
theorem passConsumers (s : Arrays V) (i j : Nat) (ready : j ≤ i+1) :
    third i (run first j 0 s) = run first j 0 (third i s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runLast, runLast, Nat.zero_add, later _ _ _ (by omega), ih (by omega)]

theorem intermediate {s t : Arrays V} {i j} (r : Interleave s i j t) :
    j ≤ i+1 ∧ t = staged s i j := by
  induction r with
  | start => exact ⟨by decide, rfl⟩
  | send _ ih =>
    refine ⟨Nat.le.step ih.1, ?_⟩
    rw [ih.2]
    unfold staged
    rw [runLast third, Nat.zero_add, passConsumers _ _ _ ih.1]
  | receive _ ready ih =>
    refine ⟨Nat.succ_le_succ ready, ?_⟩
    rw [ih.2]
    unfold staged
    rw [runLast first, Nat.zero_add]

/-- The order in Listing 10 is itself legal. Its consumer goes first in
every iteration, so a same-index handoff requirement would exclude it. -/
theorem originalSchedule (s : Arrays V) (n : Nat) :
    Interleave s n n (run (fun i => third i ∘ first i) n 0 s) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [runLast, Nat.zero_add]
    exact .send (.receive ih (Nat.le_refl _))

/-- Every finished interleaving of these two ordered stages equals Listing 10. -/
theorem pipeline (n : Nat) {s t : Arrays V} (r : Interleave s (n-1) (n-1) t) :
    run (fun i => third i ∘ first i) (n-1) 0 s = t :=
  (intermediate (originalSchedule s (n-1))).2.trans (intermediate r).2.symm

/-- An overlapping schedule with two outstanding producer results. -/
theorem overlap (s : Arrays V) :
    ∃ u t, Interleave s 2 0 u ∧ Interleave s 2 2 t ∧ t = first 1 (first 0 u) := by
  have r := Interleave.send (Interleave.send (Interleave.start (s := s)))
  exact ⟨_, _, r, .receive (.receive r (by decide)) (by decide), rfl⟩

end Pipeline

namespace Compiler

variable {L V : Type}

/-- Page 42 justifying formula, treating observations as a tuple passed to a
fresh predicate. Start after applying the shared update. -/
def Dual (path : Store L V → Prop) (obs : Region L)
    (p q : Store L V → Option (Store L V)) : Prop :=
  ∀ s, path s → ∀ test : Store {l // obs l = true} V → Prop,
    (∀ t, p s = some t → test (value obs t)) ↔ (∀ t, q s = some t → test (value obs t))

/-- Decoded two-way branch with labels and register names erased. -/
def branch (g : Store L V → Bool) (p q : Store L V → Option (Store L V)) :=
  fun s => if g s then p s else q s

/-- The rule works when both premises establish the required observation set. -/
theorem sameObservations {path : Store L V → Prop} {obs : Region L}
    (g : Store L V → Bool) {p q u v}
    (yes : Dual (fun s => path s ∧ g s = true) obs p u)
    (no : Dual (fun s => path s ∧ g s = false) obs q v) :
    Dual path obs (branch g p q) (branch g u v) := by
  intro s h test
  cases e : g s with
  | false => simpa [branch, e] using no s ⟨h, e⟩ test
  | true => simpa [branch, e] using yes s ⟨h, e⟩ test

/-- The union in Figure 10 is unjustified with different branch observables.
A true-branch translation can disagree just on a false-branch observable. -/
theorem unionGap :
    let g := fun s : Store Bool Bool => s false
    let writeY := fun s => some (applyPatch (write true true) s)
    let keep := fun s : Store Bool Bool => some s
    Dual (fun s => g s = true) (!·) writeY keep ∧
    Dual (fun s => g s = false) id keep keep ∧
    ¬Dual (fun _ => True) (fun i => !i || i)
      (branch g writeY keep) (branch g keep keep) := by
  dsimp only
  refine ⟨?_, fun _ _ _ => Iff.rfl, ?_⟩
  · intro s _ test
    simp only [Option.some.injEq, forall_eq']
    have e : value (!·) (applyPatch (write true true) s) = value (!·) s := by
      apply agree_iff.mp
      intro l hl
      cases l <;> first | rfl | contradiction
    rw [e]
  · intro h
    let s : Store Bool Bool := fun b => !b
    have bad := (h s trivial (fun v => v ⟨true, rfl⟩ = false)).mpr
    have ok : ∀ t, branch (fun s => s false) some some s = some t →
        value (fun i => !i || i) t ⟨true, rfl⟩ = false := by
      intro t ht
      cases Option.some.inj (show some s = some t from ht)
      rfl
    exact Bool.false_ne_true (bad ok (applyPatch (write true true) s) rfl).symm

end Compiler

end Papers.schematic_program_proofs_with_abstract_execution
