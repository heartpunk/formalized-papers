module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Refactoring
public import Papers.schematic_program_proofs_with_abstract_execution.Slide

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Refactoring

variable {S E L V : Type}

/-- A terminating, possibly throwing guard with direct access to the store. -/
abbrev Test (L V E : Type) := Store L V → Except E Bool × Store L V

/-- Forget only the returned Boolean for the Slide Statements frame test. -/
def discard (g : Test L V E) : Slide.Action L V E := fun s =>
  ((match (g s).1 with | .error e => some e | .ok _ => none), (g s).2)

/-- Embed a terminating action in the general statement semantics. -/
def action (r : Slide.Action L V E) : Stmt (Store L V) E := fun s =>
  some ((match (r s).1 with | some e => .error e | none => .ok ()), (r s).2)

theorem onAll {r : Slide.Action L V E} {a b} (hr : Slide.Effects r a b)
    (h : Apart a (fun _ => true)) (s : Store L V) : (r s).2 = s :=
  funext fun l => Slide.frameAgree hr h s l rfl

/-- Derive the side condition of commonPrefix from the five Slide hypotheses.
Every cell is observable here. The guard's returned Boolean is part of its effect. -/
theorem prefixFromEffects {g : Test L V E} {r : Slide.Action L V E} {a b c d}
    (hg : Slide.Effects (discard g) a b)
    (returns : ∀ s t, Agree b s t → (g s).1 = (g t).1)
    (hr : Slide.Effects r c d) (ac : Apart a c) (ad : Apart a d) (cb : Apart c b)
    (left : ∀ s, (discard g s).1 ≠ none → (r s).1 = none ∧ Apart c (fun _ => true))
    (right : ∀ s, (r s).1 ≠ none → (discard g s).1 = none ∧ Apart a (fun _ => true))
    (p q : Stmt (Store L V) E) :
    cond (fun s => some (g s)) (followed (action r) p) (followed (action r) q) =
      followed (action r) (cond (fun s => some (g s)) p q) := by
  apply commonPrefix
  funext s
  have eqG := returns _ _ (Slide.frameAgree hr cb s)
  have eqR : (r (g s).2).1 = (r s).1 := (hr.2 _ _ (Slide.frameAgree hg ad s)).1
  have eqM : (g (r s).2).2 = (r (g s).2).2 := Slide.commute hg hr ac ad cb s
  obtain ⟨e, t, eq⟩ : ∃ e t, g s = (e, t) := ⟨_, _, rfl⟩
  cases e with
  | error e =>
    have h := left s (by simp [discard, eq])
    have same := onAll hr h.2 s
    simp only [bind, action, h.1, same, eq]
  | ok b =>
    simp only [eq] at eqG eqR eqM
    cases er : (r s).1 with
    | none =>
      have eg' : g (r s).2 = (.ok b, (r t).2) := Prod.ext eqG eqM
      simp only [bind, ret, action, eqR, er, eq, eg']
    | some e =>
      have same : (g s).2 = s := onAll hg (right s (by simp [er])).2 s
      rw [eq] at same
      change t = s at same
      simp only [bind, action, er, eq, same]

/-- Method bodies can return as well as throw exceptions. A return is distinct
from the ordinary fall-through to the next statement. -/
abbrev Body (S E : Type) := Stmt S (Option E)

/-- Catch exceptions, propagating explicit returns. -/
def catchOnly (p : Body S E) (q : E → Body S E) : Body S E := fun s =>
  match p s with
  | some (.error (some e), t) => q e t
  | other => other

/-- A finally block runs on all terminating exits and can override a pending exit. -/
def withFinally (p r : Body S E) : Body S E := fun s =>
  match p s with
  | none => none
  | some (e, t) =>
    match r t with
    | some (.ok _, u) => some (e, u)
    | other => other

/-- Page 34, exception handler variant. The postfix has no access to any local
catch parameter and cannot throw. It may return or diverge. -/
theorem outsideCatch (p : Body S E) (q : E → Body S E) (r : Body S E)
    (noThrow : ∀ s e t, r s ≠ some (.error (some e), t)) :
    catchOnly (followed p r) (fun e => followed (q e) r) = followed (catchOnly p q) r := by
  funext s
  simp only [catchOnly, followed, bind]
  cases p s with
  | none => rfl
  | some z =>
    rcases z with ⟨((_ | _) | _), t⟩
    · rfl
    · rfl
    · dsimp only
      cases h : r t with
      | none => rfl
      | some w =>
        rcases w with ⟨((_ | e) | _), u⟩
        · rfl
        · exact False.elim (noThrow t e u h)
        · rfl

/-- Sufficient repair when the handled body, including the handler itself,
has only normal terminating exits. -/
theorem intoFinally (p : Body S E) (q : E → Body S E) (r : Body S E)
    (noThrow : ∀ s e t, r s ≠ some (.error (some e), t))
    (fallThrough : ∀ s e t, catchOnly p q s ≠ some (.error e, t)) :
    catchOnly (followed p r) (fun e => followed (q e) r) = withFinally (catchOnly p q) r := by
  rw [outsideCatch _ _ _ noThrow]
  funext s
  unfold followed bind withFinally
  cases h : catchOnly p q s with
  | none => rfl
  | some z =>
    rcases z with ⟨(e | ⟨⟩), t⟩
    · exact False.elim (fallThrough s e t h)
    · dsimp only
      cases r t with
      | none => rfl
      | some w => rcases w with ⟨(_ | ⟨⟩), _⟩ <;> rfl

/-- Ruling out returns in the try block alone leaves returns in the catch block.
The postfix is a simple write and the throwing statement never returns. -/
theorem finallyGap :
    let p : Body Bool Unit := fun s => some (.error (some ()), s)
    let q : Unit → Body Bool Unit := fun _ s => some (.error none, s)
    let r : Body Bool Unit := fun _ => some (.ok (), true)
    catchOnly (followed p r) (fun e => followed (q e) r) false = some (.error none, false) ∧
      withFinally (catchOnly p q) r false = some (.error none, true) :=
  ⟨rfl, rfl⟩

/-- Section 5.1.3. A single externally visible local is passed by value and
returned on success. Other state is shared even on an exception. An explicit
return exits only the extracted method. -/
def extracted (p : Body (L × S) E) : Body (L × S) E := fun s =>
  match p s with
  | some (.error none, t) => some (.ok (), t)
  | some (.error (some e), t) => some (.error (some e), (s.1, t.2))
  | other => other

/-- The exact semantic version of both conditions on page 34. Writing back the
old local before throwing is harmless. A static no-write check is sufficient. -/
theorem extractIff (p : Body (L × S) E) :
    extracted p = p ↔
      (∀ s t, p s ≠ some (.error none, t)) ∧
      (∀ s e t, p s = some (.error (some e), t) → s.1 = t.1) := by
  constructor
  · intro h
    constructor
    · intro s t e
      have bad := congrFun h s
      simp [extracted, e] at bad
    · intro s e t he
      have eq := congrFun h s
      simpa [extracted, he, Prod.ext_iff] using eq
  · rintro ⟨nr, stable⟩
    funext s
    unfold extracted
    cases h : p s with
    | none => rfl
    | some z =>
      rcases z with ⟨((_ | e) | _), t⟩
      · exact False.elim (nr s t h)
      · rw [stable s e t h]
      · rfl

/-- Inlining a call to p when the following code q is already in the caller. -/
theorem inlineBeforeSuffix (p q : Body (L × S) E)
    (nr : ∀ s t, p s ≠ some (.error none, t))
    (stable : ∀ s e t, p s = some (.error (some e), t) → s.1 = t.1) :
    followed (extracted p) q = followed p q := by rw [(extractIff p).mpr ⟨nr, stable⟩]

/-- Page 36. Before movement the whole body is inside a call. Afterwards the
caller executes p directly and invokes the remaining method q. In particular a
throw in q restores the local as it was on *entry to the call*, not on entry to q
in the original program. -/
theorem moveToCallerIff (p q : Body (L × S) E) :
    extracted (followed p q) = followed p (extracted q) ↔
      (∀ s t, p s ≠ some (.error none, t)) ∧
      (∀ s e t, p s = some (.error (some e), t) → s.1 = t.1) ∧
      (∀ s u e t, p s = some (.ok (), u) → q u = some (.error (some e), t) → s.1 = u.1) := by
  constructor
  · intro equal
    refine ⟨?_, ?_, ?_⟩
    · intro s t hp
      have bad := congrFun equal s
      simp [extracted, followed, bind, hp] at bad
    · intro s e t hp
      have same := congrFun equal s
      simpa [extracted, followed, bind, hp, Prod.ext_iff] using same
    · intro s u e t hp hq
      have same := congrFun equal s
      simpa [extracted, followed, bind, hp, hq, Prod.ext_iff] using same
  · rintro ⟨nr, stable, suffix⟩
    funext s
    unfold extracted followed bind
    cases hp : p s with
    | none => rfl
    | some a =>
      rcases a with ⟨((_ | e) | ⟨⟩), u⟩
      · exact False.elim (nr s u hp)
      · rw [stable _ _ _ hp]
      · dsimp only
        cases hq : q u with
        | none => rfl
        | some b =>
          rcases b with ⟨((_ | e) | ⟨⟩), t⟩
          · rfl
          · rw [suffix _ _ _ _ hp hq]
          · rfl

/-- Sufficient conditions for moving a prefix, including a possible later throw. -/
theorem moveToCaller (p q : Body (L × S) E)
    (nr : ∀ s t, p s ≠ some (.error none, t))
    (stable : ∀ s e t, p s = some (.error (some e), t) → s.1 = t.1)
    (suffix : ∀ s u e t, p s = some (.ok (), u) → q u = some (.error (some e), t) →
      s.1 = u.1) :
    extracted (followed p q) = followed p (extracted q) :=
  (moveToCallerIff p q).mpr ⟨nr, stable, suffix⟩

/-- Reading p. 36 as a restriction on the original method and its remaining
suffix suffices. Stability for throws in each of those two calls supplies
the relation between their different entry states. -/
theorem moveByWholeBody (p q : Body (L × S) E)
    (nr : ∀ s t, p s ≠ some (.error none, t))
    (whole : ∀ s e t, followed p q s = some (.error (some e), t) → s.1 = t.1)
    (suffix : ∀ s e t, q s = some (.error (some e), t) → s.1 = t.1) :
    extracted (followed p q) = followed p (extracted q) := by
  apply moveToCaller p q nr
  · intro s e t h
    exact whole s e t (by simp [followed, bind, h])
  · intro s u e t hp hq
    have eq := whole s e t (by simp [followed, bind, hp, hq])
    exact eq.trans (suffix u e t hq).symm

/-- The fragment-by-fragment reading misses a change before a later throw.
Applying the restriction to the original full body would exclude this example. -/
theorem moveGap :
    let p : Body (Bool × Unit) Unit := fun _ => some (.ok (), true, ())
    let q : Body (Bool × Unit) Unit := fun s => some (.error (some ()), s)
    extracted p = p ∧ extracted q = q ∧
      extracted (followed p q) (false, ()) = some (.error (some ()), false, ()) ∧
      followed p (extracted q) (false, ()) = some (.error (some ()), true, ()) ∧
      extracted (followed p q) ≠ followed p (extracted q) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro eq
  have bad := congrFun eq (false, ())
  exact Bool.false_ne_true (congrArg (fun x => x.2.1) (Option.some.inj bad))

/-- Extracting a Boolean guard into a method that returns only the Boolean
loses writes to the caller's local. Both branches are empty here. -/
theorem decomposedCondition :
    let g : Expr Int Unit Bool := fun i => some (.ok (decide (i + 1 > 0)), i + 1)
    let byValue : Expr Int Unit Bool := fun i => (g i).map (fun t => (t.1, i))
    cond g (ret ()) (ret ()) 0 = some (.ok (), 1) ∧
      cond byValue (ret ()) (ret ()) 0 = some (.ok (), 0) := ⟨rfl, rfl⟩

end Refactoring

end Papers.schematic_program_proofs_with_abstract_execution
