module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Slide

variable {L V E A B : Type}

/-- An abrupt exit carries its reason and payload. Every exit has a resulting store. -/
abbrev Action (L V E : Type) := Store L V → Option E × Store L V

/-- Execute the next action only on normal completion. -/
def seq (p q : Action L V E) : Action L V E := fun s =>
  let t := p s
  match t.1 with
  | none => q t.2
  | some _ => t

/-- A frame bound, and the dependency and repetition discipline of Section 1.2. -/
def Effects (p : Action L V E) (frame reads : Region L) : Prop :=
  (∀ s l, frame l = false → (p s).2 l = s l) ∧
  ∀ s t, Agree reads s t → (p s).1 = (p t).1 ∧ Agree frame (p s).2 (p t).2

/-- Observable results of a refactoring include the returned value or exception. -/
def result (r : Region L) (t : Option E × Store L V) := (t.1, value r t.2)

theorem frameAgree {p : Action L V E} {w f r} (hp : Effects p w f)
    (a : Apart w r) (s : Store L V) : Agree r (p s).2 s := by
  intro l hl
  apply hp.1
  cases e : w l with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true ((a l e).symm.trans hl))

/-- Page 2. With distinct x and y, swapping the example assignments changes y
when the old x differs from 1. The value of x itself is 1 in both orders. -/
theorem introductorySwap (s : Store Bool Int32) (h : s false ≠ 1) :
    let p : Action Bool Int32 Unit := fun t => (none, applyPatch (write false 1) t)
    let q : Action Bool Int32 Unit := fun t => (none, applyPatch (write true (t false)) t)
    (seq p q s).2 false = 1 ∧ (seq q p s).2 false = 1 ∧
      (seq p q s).2 true = 1 ∧ (seq q p s).2 true = s false ∧
      (seq p q s).2 true ≠ (seq q p s).2 true := ⟨rfl, rfl, rfl, rfl, Ne.symm h⟩

/-- The equality needed in the normal branch of Example 4 on page 31. -/
theorem commute {p q : Action L V E} {a b c d}
    (hp : Effects p a b) (hq : Effects q c d) (ac : Apart a c)
    (ad : Apart a d) (cb : Apart c b) (s : Store L V) :
    (p (q s).2).2 = (q (p s).2).2 := by
  have x := (hp.2 _ _ (frameAgree hq cb s)).2
  have y := (hq.2 _ _ (frameAgree hp ad s)).2
  funext l
  cases ha : a l with
  | true => exact (x l ha).trans (hq.1 _ _ (ac l ha)).symm
  | false =>
    rw [hp.1 _ _ ha]
    cases hc : c l with
    | true => exact (y l hc).symm
    | false => rw [hq.1 _ _ hc, hq.1 _ _ hc, hp.1 _ _ ha]

/-- Figure 1. Conditions (4) and (5) are needed only at the initial state. -/
theorem swap {p q : Action L V E} {a b c d}
    (hp : Effects p a b) (hq : Effects q c d) (ac : Apart a c)
    (ad : Apart a d) (cb : Apart c b) (r : Region L) (s : Store L V)
    (left : (p s).1 ≠ none → (q s).1 = none ∧ Apart c r)
    (right : (q s).1 ≠ none → (p s).1 = none ∧ Apart a r) :
    result r (seq p q s) = result r (seq q p s) := by
  have xp := (hp.2 _ _ (frameAgree hq cb s)).1
  have xq := (hq.2 _ _ (frameAgree hp ad s)).1
  have commuteAt := commute hp hq ac ad cb s
  cases ep : (p s).1 with
  | some e =>
    have h := left (by simp [ep])
    simp only [seq, ep, h.1, result, xp, commuteAt, agree_iff.mp (frameAgree hq h.2 _)]
  | none =>
    cases eq : (q s).1 with
    | some e =>
      have h := right (by simp [eq])
      simp only [seq, eq, ep, result, xq, ← commuteAt, agree_iff.mp (frameAgree hp h.2 _)]
    | none => simp only [seq, eq, ep, result, xq, xp, commuteAt]

/-- Fresh uninterpreted predicates in equation (1). The diamond has no result on
divergence. Tests are Boolean truth valuations as in JavaDL. -/
def collected (u : Option A) (p : A → Bool) : Prop :=
  ¬∃ a, u = some a ∧ p a ≠ true

/-- The refactoring proof obligation at an input satisfying its precondition. -/
def obligation (u : Option A) (v : Option B) (post : A → B → Prop) : Prop :=
  ∀ p q, collected u p → collected v q → ∃ a b, p a = true ∧ q b = true ∧ post a b

theorem test {a : A} {p : A → Bool} (h : collected (some a) p) : p a = true := by
  cases e : p a with
  | true => rfl
  | false => exact False.elim (h ⟨a, rfl, fun e' => Bool.false_ne_true (e.symm.trans e')⟩)

/-- The predicates force termination, even though each negated diamond alone does not. -/
theorem obligationIff [DecidableEq A] [DecidableEq B] (u : Option A) (v : Option B)
    (post : A → B → Prop) :
    obligation u v post ↔ ∃ a b, u = some a ∧ v = some b ∧ post a b := by
  constructor
  · intro h
    have exactTest {T : Type} [DecidableEq T] (o : Option T) :
        collected o (fun i => decide (o = some i)) := by
      rintro ⟨i, e, ne⟩
      exact ne (decide_eq_true e)
    obtain ⟨a, b, ha, hb, r⟩ := h _ _ (exactTest u) (exactTest v)
    exact ⟨a, b, of_decide_eq_true ha, of_decide_eq_true hb, r⟩
  · rintro ⟨a,b,rfl,rfl,h⟩ p q hp hq
    exact ⟨a, b, test hp, test hq, h⟩

/-- The normal branch discharges the actual existential goal, with arbitrary predicates. -/
theorem exampleFour {p q : Action L V E} {a b c d}
    (hp : Effects p a b) (hq : Effects q c d) (ac : Apart a c)
    (ad : Apart a d) (cb : Apart c b) (r : Region L) (s : Store L V)
    (ep : (p s).1 = none) (eq : (q s).1 = none) :
    obligation (some (result r (seq p q s))) (some (result r (seq q p s)))
      (fun l t => l.2 = t.2) := by
  have e := swap hp hq ac ad cb r s (fun h => (h ep).elim) (fun h => (h eq).elim)
  intro _ _ x y
  exact ⟨_, _, test x, test y, congrArg Prod.snd e⟩

/-- Listing 3. The assertion is never reached. Its formula holds even at the
exceptional result if the tested footprint predicate is preserved. -/
theorem listingThree {S : Type} (throws : S → Bool) (guard : S → Bool)
    (body : S → Bool × Int × S) (testOK : ∀ s, guard s = throws s)
    (spec : ∀ s, (body s).1 = throws s)
    (exceptional : ∀ s, (body s).1 = true → (body s).2.1 = -1)
    (frame : ∀ s, throws (body s).2.2 = throws s)
    (s : S) (entered : guard s = true) :
    (body s).1 = true ∧ (0 ≤ (body s).2.1 ↔ throws (body s).2.2 = false) := by
  rw [testOK] at entered
  have h := (spec s).trans entered
  refine ⟨h, ?_⟩
  rw [frame, entered, exceptional s h]
  decide

/-- Section 3.1, set and reset with a mandatory write to the temporary cell. -/
theorem temporary [DecidableEq L] (s : Store L V) (x y tmp : L) (f : V → V → V)
    (ty : y ≠ tmp) :
    let before := applyPatch (write tmp (s x)) s
    let body := applyPatch (write tmp (f (before tmp) (before y))) before
    let direct := applyPatch (write tmp (f (s x) (s y))) s
    let result := applyPatch (write x (body tmp)) body
    let compact := applyPatch (write x (f (s x) (s y))) s
    body = direct ∧ (∀ l, l ≠ tmp → result l = compact l) ∧
      (s tmp ≠ s x → before tmp ≠ s tmp) := by
  dsimp only
  rw [applyOnTarget]
  constructor
  · funext l
    by_cases h : l = tmp <;> simp [applyPatch, write, ty, h]
  · constructor
    · intro l h
      simp [applyPatch, write, h, ty]
    · exact Ne.symm

end Slide

end Papers.schematic_program_proofs_with_abstract_execution
