module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Slide

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Loops

variable {S : Type}

/-- A finite run including every abrupt completion via a separate exit constructor.
The state may be the pair of frame and footprint values in Listing 5. -/
inductive RunLoop (g : S → Prop) (step : S → Bool → S → Prop) : S → S → Prop where
  /-- The guard is false. -/
  | done {s} (outside : ¬g s) : RunLoop g step s s
  /-- The body broke, threw or returned. -/
  | abrupt {s t} (inside : g s) (exit : step s true t) : RunLoop g step s t
  /-- Normal or continuing iteration. -/
  | next {s t u} (inside : g s) (body : step s false t) (rest : RunLoop g step t u) :
      RunLoop g step s u

/-- Section 5.1.2, taking the parentheses from Listing 5. Markers combine the
exception, return and break predicates. For ordinary loops use the empty marker. -/
def Strong (inv g marker : S → Prop) : Prop :=
  ∃ v, ∀ x, (inv x ∧ (¬g x ∨ marker x)) ↔ x = v

theorem finalMarker {inv g marker : S → Prop} {step : S → Bool → S → Prop} {s t}
    (preserve : ∀ x b y, inv x → g x → step x b y → inv y ∧ (b = true → marker y))
    (init : inv s) (r : RunLoop g step s t) : inv t ∧ (¬g t ∨ marker t) := by
  induction r with
  | done h => exact ⟨init, .inl h⟩
  | abrupt h e =>
    have m := preserve _ _ _ init h e
    exact ⟨m.1, .inr (m.2 rfl)⟩
  | next h e _ ih => exact ih (preserve _ _ _ init h e).1

/-- Strongest invariants leave no freedom in either final component. -/
theorem uniqueExit {inv g marker : S → Prop} {step : S → Bool → S → Prop} {s r t u}
    (strong : Strong inv g marker)
    (preserve : ∀ x b y, inv x → g x → step x b y → inv y ∧ (b = true → marker y))
    (start : inv s) (another : inv r) (left : RunLoop g step s t)
    (right : RunLoop g step r u) : t = u := by
  obtain ⟨_, uniq⟩ := strong
  exact ((uniq _).mp (finalMarker preserve start left)).trans
    ((uniq _).mp (finalMarker preserve another right)).symm

/-- An ordinary deterministic loop. -/
def ordinary (f : S → S) (s : S) (exit : Bool) (t : S) : Prop := exit = false ∧ t = f s

/-- A finite run supplies the actual exit at which to anchor an invariant. -/
theorem ordinaryExit {g : S → Prop} {f : S → S} {s t}
    (r : RunLoop g (ordinary f) s t) : ¬g t := by
  induction r with
  | done h => exact h
  | abrupt _ h => exact False.elim (Bool.false_ne_true (Eq.symm h.1))
  | next _ _ _ ih => exact ih

/-- With a fixed terminating input one can use the set of states reaching the
same final value. This constructs a semantic invariant, with no JML claim. -/
theorem perInput {g : S → Prop} {f : S → S} {s t} (r : RunLoop g (ordinary f) s t) :
    let inv := fun x => RunLoop g (ordinary f) x t
    inv s ∧ (∀ x, inv x → g x → inv (f x)) ∧ Strong inv g (fun _ => False) := by
  refine ⟨r, ?_, t, ?_⟩
  · intro x start gx
    cases start with
    | done h => exact False.elim (h gx)
    | abrupt _ e => exact False.elim (Bool.false_ne_true (Eq.symm e.1))
    | next _ e tail => rw [← e.2]; exact tail
  · intro x
    constructor
    · rintro ⟨run, h | impossible⟩
      · cases run with
        | done _ => rfl
        | abrupt hit _ => exact False.elim (h hit)
        | next hit _ _ => exact False.elim (h hit)
      · exact impossible.elim
    · rintro rfl
      exact ⟨.done (ordinaryExit r), Or.inl (ordinaryExit r)⟩

/-- A deterministic infinite loop has no exit witness at all. -/
theorem strongestFails :
    ¬∃ inv : Unit → Prop, Strong inv (fun _ => True) (fun _ => False) := by
  rintro ⟨_, v, h⟩
  rcases ((h v).mpr rfl).2 with impossible | no
  · exact impossible trivial
  · exact no

/-- Determinism and even immediate termination do not suffice for one global invariant
covering two different starting inputs when both already fail the guard. -/
theorem twoInputs :
    ¬∃ inv : Bool → Prop, (∀ x, inv x) ∧ Strong inv (fun _ => False) (fun _ => False) := by
  rintro ⟨_, init, v, h⟩
  have eq : ∀ x, x = v := fun x => (h x).mp ⟨init x, Or.inl id⟩
  exact Bool.false_ne_true ((eq false).trans (eq true).symm)

/-- The guard and update operate on the counter, disjoint from the two workers.
The head worker uses the updated counter. -/
def iterate (worker : Nat → S → S) : Nat → S → S
  | 0, s => s
  | n+1, s => iterate worker n (worker n s)

theorem independent {p q : Nat → S → S}
    (apart : ∀ i j s, p i (q j s) = q j (p i s)) (n j : Nat) (s : S) :
    iterate p n (q j s) = q j (iterate p n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterate, apart, ih, iterate]

/-- A sufficient split discipline without reinitializing either worker's memory. -/
theorem split {p q : Nat → S → S} (apart : ∀ i j s, p i (q j s) = q j (p i s))
    (n : Nat) (s : S) :
    iterate (fun i t => q i (p i t)) n s = iterate q n (iterate p n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih, independent apart]
    rfl

/-- A loop split on two Boolean cells, the guard bit and the committed result. -/
abbrev Bits := Store Bool Bool

/-- An initializer with empty footprint writing the guard and also the result. -/
def init : Slide.Action Bool Bool Unit := fun _ => (none, fun l => !l)

/-- Update the guard from its own value. -/
def update : Slide.Action Bool Bool Unit := fun s =>
  (none, fun l => if l then s true else !(s false))

/-- The first worker commits the result. -/
def commitResult : Slide.Action Bool Bool Unit := fun s =>
  (none, fun l => if l then true else s false)

/-- The second worker is inert. -/
def idle : Slide.Action Bool Bool Unit := fun s => (none, s)

/-- Preconditions of p. 37 read as *must write* the guard, with no exclusion on
additional initialization. The second initialization can erase the first worker's result. -/
theorem initGap :
    Slide.Effects init (fun _ => true) (fun _ => false) ∧
    Slide.Effects update (!·) (!·) ∧
    Slide.Effects commitResult id (fun _ => false) ∧
    Slide.Effects idle (fun _ => false) (fun _ => false) ∧
    (∀ s, (init s).2 false = true ∧ (update (init s).2).2 false = false) ∧
    (∀ s, let combined := Slide.seq init (Slide.seq update (Slide.seq commitResult idle))
          let first := Slide.seq init (Slide.seq update commitResult)
          let second := Slide.seq init (Slide.seq update idle)
          (combined s).2 true = true ∧ (Slide.seq first second s).2 true = false) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · intro _ _ h
    contradiction
  · exact fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩
  · intro _ l h
    cases l <;> first | rfl | contradiction
  · intro s t h
    refine ⟨rfl, ?_⟩
    intro l hl
    cases l with
    | false => exact congrArg Bool.not (h false rfl)
    | true => contradiction
  · intro _ l h
    cases l <;> first | rfl | contradiction
  · intro s t _
    refine ⟨rfl, ?_⟩
    intro l h
    cases l <;> first | rfl | contradiction
  · exact fun _ _ _ => rfl
  · intro _ _ _
    exact ⟨rfl, fun _ h => False.elim (Bool.false_ne_true h)⟩

/-- Remove Control Flag. The condition is true, P is empty and Q decrements the
counter then continues, so the original flag is inspected at the next iteration. -/
def flagged : Nat → Bool → Nat
  | 0, _ => 0
  | n+1, done => if done then n+1 else flagged n true

/-- The duplicated Q executes a continue before reaching the inserted break. -/
def duplicated : Nat → Nat
  | 0 => 0
  | n+1 => duplicated n

/-- The uncorrected shortcut omits Q. The proposed duplication also needs a
control-flow restriction. With two iterations possible, all three outcomes differ. -/
theorem flagWitness :
    let skipped := 2
    flagged 2 false = 1 ∧ skipped ≠ flagged 2 false ∧ duplicated 2 = 0 ∧
      duplicated 2 ≠ flagged 2 false := by decide

/-- The same Java fragment Q on both sides of p. 37. After decrement,
continue when the new signed counter is nonnegative. The test is not a
constant expression, so the subsequent break is syntactically reachable. -/
def decrementQ (i : Int32) : Int32 × Bool :=
  let j := i - 1
  (j, decide (0 ≤ j))

/-- True condition, empty P, set the flag then run Q. Normal fallthrough
or continue goes to the next test, since Q is at the end of the body. -/
def setFlag (s : Bool × Int32) (exit : Bool) (t : Bool × Int32) : Prop :=
  exit = false ∧ t = (true, (decrementQ s.2).1)

/-- True condition, empty P, run Q before the inserted break. Only normal
fallthrough takes that break. -/
def beforeBreak (n : Int32) (exit : Bool) (m : Int32) : Prop :=
  let q := decrementQ n
  exit = !q.2 ∧ m = q.1

/-- All three concrete runs, including the immediate break, on signed counters.
The first two guarded decrements take the continue branch. The zero case
shows that Q itself can also fall through. -/
theorem sameFragment :
    RunLoop (fun s => s.1 = false ∧ 0 < s.2) setFlag (false, 2) (true, 1) ∧
    RunLoop (fun n : Int32 => 0 < n) (fun n exit m => exit = true ∧ m = n) 2 2 ∧
    RunLoop (fun n : Int32 => 0 < n) beforeBreak 2 0 ∧
    decrementQ 0 = (-1, false) := by
  refine ⟨.next (t := (true, 1)) (by decide) ⟨rfl, rfl⟩ (.done (by decide)),
    .abrupt (by decide) ⟨rfl, rfl⟩,
    .next (t := 1) (by decide) ?_ (.next (t := 0) (by decide) ?_ (.done (by decide))),
    by decide⟩
  all_goals exact ⟨rfl, rfl⟩

/-- Count the guard preceding each iteration, the update, both worker costs
at the updated index, and the final guard. Cost functions can vary by index. -/
def bodyCost (guard updateCost p q : Nat → Nat) : Nat → Nat
  | 0 => guard 0
  | n+1 => guard (n+1) + updateCost n + p n + q n + bodyCost guard updateCost p q n

/-- The initializer, all guards and all updates are repeated, even at zero trips.
The extra cost never exceeds the original in this additive model, where both
worker costs at a given index remain the same under splitting. -/
theorem splitCosts (guard updateCost p q : Nat → Nat) (setup n : Nat) :
    let skipCost := fun _ : Nat => 0
    let original := setup + bodyCost guard updateCost p q n
    let divided := (setup + bodyCost guard updateCost p skipCost n) +
      (setup + bodyCost guard updateCost skipCost q n)
    divided = original + (setup + bodyCost guard updateCost skipCost skipCost n) ∧
      divided ≤ 2 * original := by
  induction n with
  | zero =>
    dsimp only [bodyCost]
    rw [Nat.two_mul]
    exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    dsimp only [bodyCost] at *
    obtain ⟨eq, le⟩ := ih
    constructor <;> omega

/-- Even with a free guard an extra initialization costs something. -/
theorem extraSetup :
    let free := fun _ : Nat => 0
    let price := 1 + bodyCost free free free free 0
    price < price + price := by decide

end Loops

end Papers.schematic_program_proofs_with_abstract_execution
