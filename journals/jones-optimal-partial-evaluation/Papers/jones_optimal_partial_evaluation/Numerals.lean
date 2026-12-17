module

public import Papers.jones_optimal_partial_evaluation.Church

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Numerals
open Term

/-- Iteration in the body of a Church numeral. -/
@[expose] def iter : Nat → Term
  | 0 => var 0
  | n+1 => app (var 1) (iter n)

/-- Figure 5 Church numeral. -/
@[expose] def num (n : Nat) := lam (lam (iter n))
/-- Church successor. -/
@[expose] def succ := lam (lam (lam (app (var 1) (call (var 2) (var 1) (var 0)))))
/-- Iterate successor. -/
@[expose] def plus := lam (lam (call (var 1) succ (var 0)))
/-- Iterate addition starting at zero. -/
@[expose] def times := lam (lam (call (var 1) (app plus (var 0)) (num 0)))
/-- Multiply the input by itself. -/
@[expose] def square := lam (call times (var 0) (var 0))
/-- The two-input program of Figure 5. -/
@[expose] def f := lam (lam (call times (var 1) (app square (var 0))))
/-- Static input two. -/
@[expose] def g := app f (num 2)

/-- Compute the next Figure 3 step together with its derivation. -/
def next (e : Term) : Option {t // CBV e t} :=
  match e with
  | var _ | lam _ => none
  | app fn x =>
    match fn with
    | lam b =>
      match x with
      | lam a => some ⟨_, .contract b a⟩
      | var _ => none
      | app y z =>
        (next (app y z)).map fun t => ⟨_, .right t.property⟩
    | var _ => none
    | app u v => (next (app u v)).map fun t => ⟨_, .left t.property⟩

/-- Check a claimed exact cost. Reaching a stuck open term is not success. -/
def check (e : Term) : Nat → Bool
  | 0 => match e with
    | lam _ => true
    | _ => false
  | n+1 => match next e with
    | none => false
    | some t => check t.val n

theorem check_sound (e : Term) (n : Nat) (h : check e n = true) : TimeCBV e n := by
  induction n generalizing e with
  | zero =>
    cases e <;> simp [check] at h
    exact ⟨_, .done _⟩
  | succ n ih =>
    simp only [check] at h
    split at h
    · contradiction
    · rename_i t _
      obtain ⟨b, hb⟩ := ih t.val h
      exact ⟨b, .step t.property hb⟩

/-- A certified one-step search, including proof that failure means normality. -/
inductive Search (e : Term) where
  | stop : Normal Beta e → Search e
  | more (t) : Beta e t → Search e

/-- Leftmost outermost reduction, including reduction under binders. -/
@[expose] def search : (e : Term) → Search e
  | var _ => .stop (by intro t h; cases h)
  | lam b =>
    match search b with
    | .stop n => .stop (by intro t h; cases h with | under g => exact n _ g)
    | .more t h => .more _ (.under h)
  | app a x =>
    match a with
    | lam b => .more _ (.contract b x)
    | var i =>
      match search x with
      | .more t h => .more _ (.right h)
      | .stop n => .stop (by
          intro t h
          cases h with
          | left h => cases h
          | right h => exact n _ h)
    | app u v =>
      match search (app u v) with
      | .more t h => .more _ (.left h)
      | .stop n =>
        match search x with
        | .more t h => .more _ (.right h)
        | .stop p => .stop (by
            intro t h
            cases h with
            | left h => exact n _ h
            | right h => exact p _ h)

/-- A successful search carries both reduction and irreducibility proofs. -/
def normalize (e : Term) : Nat → Option {t // NF Beta e t}
  | 0 => none
  | n+1 => match search e with
    | .stop h => some ⟨e, .refl _, h⟩
    | .more t h => (normalize t n).map fun y => ⟨y.val, .cons h y.property.1, y.property.2⟩

theorem original : TimeCBV (app g (num 3)) 91 := by
  apply check_sound
  rfl

theorem not_printed : ¬ TimeCBV (app g (num 3)) 82 := by
  rintro ⟨_, h⟩
  obtain ⟨_, k⟩ := original
  have e := (run_unique h k).1
  contradiction

private theorem certify (a d : Term) (fuel n : Nat)
    (h : ((normalize a fuel).map fun t => check (app t.val d) n) = some true) :
    ∃ t, NF Beta a t ∧ TimeCBV (app t d) n := by
  cases eq : normalize a fuel with
  | none => simp [eq] at h
  | some t =>
    simp [eq] at h
    exact ⟨_, t.property, check_sound _ _ h⟩

theorem specialized : ∃ t, NF Beta g t ∧ TimeCBV (app t (num 3)) 99 := by
  apply certify g (num 3) 100 99
  decide +kernel

private theorem seq {a b c} (h : Steps Beta a b) (k : Steps Beta b c) :
    Steps Beta a c := by
  induction h with
  | refl => exact k
  | cons h _ ih => exact .cons h (ih k)

/-- A common normal form for the two source expressions on page 6. -/
theorem example_slowdown :
    ∃ t, NF Beta (app Church.u (Church.rep g)) t ∧ NF Beta g t ∧
      TimeCBV (app g (num 3)) 91 ∧ TimeCBV (app t (num 3)) 99 ∧
      ¬ TimeCBV (app t (num 3)) 89 := by
  obtain ⟨t, ht, cost⟩ := specialized
  refine ⟨t, ⟨seq (Church.interprets g) ht.1, ht.2⟩, ht, original, cost, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨_, k⟩ := cost
  have e := (run_unique h k).1
  contradiction

end Numerals
end Papers.jones_optimal_partial_evaluation
