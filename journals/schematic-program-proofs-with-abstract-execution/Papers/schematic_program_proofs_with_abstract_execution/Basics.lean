module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Execution

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Examples

/-- Integer loop of Example 1, in big-step form. -/
inductive Countdown : Int → Int → Prop where
  /-- The guard was false. -/
  | done {i : Int} (h : i ≤ 0) : Countdown i i
  /-- Take the decrementing branch and run the remainder of the loop. -/
  | step {i j : Int} (h : 0 < i) (tail : Countdown (i - 1) j) : Countdown i j

theorem countdown (i : Int) (h : 0 ≤ i) : Countdown i 0 := by
  have he : i = (i.toNat : Int) := by omega
  rw [he]
  generalize i.toNat = n
  induction n with
  | zero => exact .done (by decide)
  | succ n ih =>
    apply Countdown.step (by omega)
    rw [show ((n + 1 : Nat) : Int) - 1 = n by omega]
    exact ih

/-- For every k ≤ 0, a guarded decrement preserves the lower bound. -/
theorem inductiveBound (k i : Int) (hk : k ≤ 0) (guard : 0 < i) : k ≤ i - 1 := by omega

theorem exitValue {i j : Int} (h : Countdown i j) (pre : 0 ≤ i) : j + 2 = 2 := by
  induction h with
  | done e => omega
  | step g _ ih => exact ih (by omega)

/-- The abstracted suffix of Example 1, with an untouched component of arbitrary type. -/
def suffix (A : Type) (k : Int) : SES Unit Int (Int × A) where
  names _ := True
  path ρ _ := k ≤ ρ ⟨(), trivial⟩ ∧ ρ ⟨(), trivial⟩ ≤ 0
  store ρ s := (ρ ⟨(), trivial⟩, s.2)
  pc _ s := some (s.1 + 2, s.2)

theorem exampleOne {A : Type} (k i : Int) (x : A) :
    meaning (suffix A k) (i,x) ↔ k + 2 ≤ i ∧ i ≤ 2 := by
  constructor
  · rintro ⟨s, ρ, ⟨a, b⟩, e⟩
    change k ≤ ρ () at a
    change ρ () ≤ 0 at b
    have z : ρ () + 2 = i := congrArg Prod.fst (Option.some.inj e)
    rw [← z]
    exact ⟨Int.add_le_add_right a 2, Int.add_le_add_right b 2⟩
  · intro h
    refine ⟨(i,x), fun _ => i-2, ⟨?_, ?_⟩, ?_⟩
    · exact Int.le_sub_right_of_add_le h.1
    · exact Int.sub_nonpos_of_le h.2
    · change some (i - 2 + 2,x) = some (i,x)
      rw [Int.sub_add_cancel]

theorem weakInvariant :
    meaning (suffix Unit (-1)) (1, ()) ∧ meaning (suffix Unit (-1)) (2, ()) :=
  ⟨(exampleOne _ _ _).mpr (by decide), (exampleOne _ _ _).mpr (by decide)⟩

/-- Figure 2 as an operation on an arbitrary continuation state. -/
def prefixUpdate {N D S : Type} (o : SES N D S) (act : S → S) : SES N D S :=
  { o with pc := fun k s => o.pc k (act s) }

/-- Install the assignment before the program counter instead. -/
def push {N D S : Type} (o : SES N D S) (act : S → S) : SES N D S :=
  { o with store := fun k s => act (o.store k s) }

theorem assignment {N D S : Type} (o : SES N D S) (act : S → S) (k : Env N D) (s t : S) :
    concrK (prefixUpdate o act) k s t ↔ concrK (push o act) k s t := Iff.rfl

/-- Path condition extension in the store after update. -/
def choose {N D S : Type} (o : SES N D S) (g : S → Bool) (b : Bool) : SES N D S :=
  { o with path := fun k s => o.path k s ∧ g (o.store k s) = b }

theorem branch {N D S : Type} (o : SES N D S) (g : S → Bool)
    (yes no : S → Option S) (k : Env N D) (s t : S) :
    concrK { o with pc := fun _ u => if g u then yes u else no u } k s t ↔
    concrK (choose {o with pc := fun _ => yes} g true) k s t ∨
    concrK (choose {o with pc := fun _ => no} g false) k s t := by
  let ρ := restrict o.names k
  let u := o.store ρ s
  change (o.path ρ s ∧ (if g u then yes u else no u) = some t) ↔
    ((o.path ρ s ∧ g u = true) ∧ yes u = some t) ∨
    ((o.path ρ s ∧ g u = false) ∧ no u = some t)
  cases e : g u <;> simp

/-- Example after Definition 6. -/
def decrement : SES Unit Unit Int :=
  ⟨fun _ => False, fun _ x => 0 ≤ x, fun _ => id, fun _ x => some (x-1)⟩

theorem labelExample (x : Int) :
    label decrement (fun _ y => 0 ≤ y) id x ↔ x < 0 ∨ 0 < x := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · exact .inr (Int.le_sub_one_iff.mp (h (x-1) ⟨hx, rfl⟩))
    · exact .inl (Int.lt_of_not_ge hx)
  · rintro (neg | pos) t ⟨a,b⟩
    · exact False.elim (Int.lt_irrefl x (Int.lt_of_lt_of_le neg a))
    · cases Option.some.inj (show some (x-1) = some t from b)
      exact Int.le_sub_one_of_lt pos

/-- Read literally as an iff between an implication and a conjunction, Definition 6
has no truth value at all. Taking the auxiliary formula to be false suffices. -/
theorem literalLabel : ¬∃ l : Prop, ∀ ψ : Prop, (ψ → l) ↔ (ψ ∧ True) := by
  rintro ⟨_, h⟩
  exact ((h False).mp False.elim).1

end Examples

end Papers.schematic_program_proofs_with_abstract_execution
