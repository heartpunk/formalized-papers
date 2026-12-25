module

public import Papers.jones_optimal_partial_evaluation.Machine
public import Papers.jones_optimal_partial_evaluation.Readings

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

open Affine

/- Adapted from the two-encoding test in PR #16, issuecomment-7823832648. -/
/-- Definition 2.3 with the outer representation q and interpreter representation rep (p.12). -/
@[expose] def JonesComparison₂ (time : Term → Nat → Prop) (q rep : Term → Term)
    (mix u p d : Term) :=
  ∀ r, Conv (call mix (q u) (q (rep p))) (q r) →
    ∀ n, time (.app p d) n → ∃ m, m ≤ n ∧ time (.app r d) m

/-- All-term reading with two representations. -/
@[expose] def JonesOptimal₂ (time : Term → Nat → Prop) (q rep : Term → Term)
    (mix u : Term) :=
  PartialEvaluator q mix ∧ SelfInterpreter rep u ∧
    ∀ p d, JonesComparison₂ time q rep mix u p d

theorem jones_special (time q mix u) :
    JonesOptimal time q mix u ↔ JonesOptimal₂ time q q mix u := Iff.rfl

/-- The domain of the strong interpretation lemmas. Dynamic correctness still tests all y. -/
@[expose] def ClosedOptimal (time : Term → Nat → Prop) (q rep : Term → Term)
    (mix u : Term) :=
  (∀ f x, Ground (.app f x) → ∃ r, (∀ t, NF Beta (call mix (q f) (q x)) t → t = q r) ∧
    ∀ y, Conv (.app r y) (call f x y)) ∧
  (∀ p, Ground p → Conv (.app u (rep p)) p) ∧
  ∀ p d, Ground p → Ground d → JonesComparison₂ time q rep mix u p d

theorem JonesOptimal₂.closed {time q rep mix u} (h : JonesOptimal₂ time q rep mix u) :
    ClosedOptimal time q rep mix u :=
  ⟨fun f x _ => h.1 f x, fun p _ => h.2.1 p, fun p d _ _ => h.2.2 p d⟩

/-- Theorem 5.4 as a closed object-language obligation. -/
@[expose] def Theorem54 (mix : Term) :=
  ClosedOptimal TimeCBV Church.rep Church.rep mix Church.u

/-- Theorem 5.6 with Scott inside Church. -/
@[expose] def Theorem56 (mix : Term) :=
  ClosedOptimal TimeCBV Church.rep Scott.rep mix (erase Scott.msint)

/-- Theorem 5.8 with de Bruijn inside Church. -/
@[expose] def Theorem58 (mix : Term) :=
  ClosedOptimal TimeCBV Church.rep DB.rep mix (erase DB.dbint)

namespace Affine

theorem returns_code {f x r} (g : Ground (.app f x)) :
    Returns (Church.rep f) (Church.rep x) (Church.rep r) ↔ Residual f x r := by
  rw [returns_iff g]
  constructor
  · rintro ⟨t, ht, e⟩
    exact Church.rep_injective e ▸ ht
  · exact fun h => ⟨r, h, rfl⟩

/-- Every successful observation supplies a program correct on *all* dynamic arguments.
Later observations keep the same code. No closedness is needed for these properties. -/
theorem mix_correct {k f x out} (h : mixAt k (Church.rep f) (Church.rep x) = some out) :
    ∃ r, out = Church.rep r ∧ Normal Beta out ∧ (∀ y, Conv (.app r y) (call f x y)) ∧
      ∀ n, mixAt (k+n) (Church.rep f) (Church.rep x) = some out := by
  rw [mix_rep] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i, hi⟩ := probe_sound hr
  refine ⟨r, rfl, Church.rep_normal r, search_dynamic hi, fun n => ?_⟩
  rw [mix_rep, probe_stable hr n]
  rfl

/-- Each finite observation satisfies both clauses of the host counterpart of 2.1.
The fallback witnesses the implication at an unanswered observation only. -/
theorem observation (k : Nat) (f x : Term) :
    ∃ r, (∀ t, mixAt k (Church.rep f) (Church.rep x) = some t → t = Church.rep r) ∧
      ∀ y, Conv (.app r y) (call f x y) := by
  cases h : mixAt k (Church.rep f) (Church.rep x) with
  | none => exact ⟨.app f x, by simp, fun _ => .refl _⟩
  | some t =>
    obtain ⟨r, rfl, _, hy, _⟩ := mix_correct h
    exact ⟨r, by simp, hy⟩

/-- §5 for the actual machine. Every closed program has the interpretation equation
and the exact return graph. Every returned code has the finite CBV comparison. -/
@[expose] def MachineBound (rep : Term → Term) (u : Term) :=
  ∀ p, Ground p → Conv (.app u (rep p)) p ∧
    (∀ out, Returns (Church.rep u) (Church.rep (rep p)) out ↔
      ∃ r, Residual u (rep p) r ∧ out = Church.rep r) ∧
    ∀ r, Returns (Church.rep u) (Church.rep (rep p)) (Church.rep r) →
      ∀ d, Ground d → NoSlowerCBV (.app r d) (.app p d)

theorem machine54 : MachineBound Church.rep Church.u :=
  fun p hp => ⟨Church.selfInterpreter p, fun _ => returns_iff (church_ground hp),
    fun _ h _ hd => church_cost hp hd ((returns_code (church_ground hp)).mp h)⟩

theorem machine56 : MachineBound Scott.rep (erase Scott.msint) :=
  fun p hp => ⟨scott_interpreter p, fun _ => returns_iff (scott_ground hp),
    fun _ h _ hd => scott_cost hp hd ((returns_code (scott_ground hp)).mp h)⟩

theorem machine58 : MachineBound DB.rep (erase DB.dbint) :=
  fun p hp => ⟨db_interpreter hp, fun _ => returns_iff (db_ground p),
    fun _ h _ hd => db_cost hp hd ((returns_code (db_ground p)).mp h)⟩

private theorem ident_returns {f x} (g : Ground (.app f x))
    (s : Specializes (.app f x) Church.ident) :
    Returns (Church.rep f) (Church.rep x) (Church.rep Church.ident) := by
  obtain ⟨a, ra, ea⟩ := s
  refine (returns_code g).mpr ⟨a, ⟨ra, ?_⟩, ea⟩
  intro t step
  have h := step.beta
  rw [ea] at h
  generalize erase t = u at h
  cases h with
  | under inner => cases inner

theorem three_successes :
    Returns (Church.rep Church.u) (Church.rep (Church.rep Church.ident))
      (Church.rep Church.ident) ∧
    Returns (Church.rep (erase Scott.msint)) (Church.rep (Scott.rep Church.ident))
      (Church.rep Church.ident) ∧
    Returns (Church.rep (erase DB.dbint)) (Church.rep (DB.rep Church.ident))
      (Church.rep Church.ident) := by
  have h : Ground Church.ident := fun _ => rfl
  exact ⟨ident_returns (church_ground h) (church_strong _),
    ident_returns (scott_ground h) (Scott.strong _),
    ident_returns (db_ground _) (DB.strong _ (ground_scoped (fun i _ => h i)))⟩

private theorem unanswered {f x} (g : Ground (.app f x)) (h : ¬ ∃ r, Residual f x r)
    (k : Nat) : mixAt k (Church.rep f) (Church.rep x) = none := by
  cases e : mixAt k (Church.rep f) (Church.rep x) with
  | none => rfl
  | some t =>
    obtain ⟨r, hr, _⟩ := (returns_iff g).mp ⟨k, e⟩
    exact (h ⟨r, hr⟩).elim

theorem three_failures (k : Nat) :
    mixAt k (Church.rep Church.u) (Church.rep (Church.rep suspended)) = none ∧
    mixAt k (Church.rep (erase Scott.msint)) (Church.rep (Scott.rep suspended)) = none ∧
    mixAt k (Church.rep (erase DB.dbint)) (Church.rep (DB.rep suspended)) = none :=
  ⟨unanswered (church_ground suspended_ground) no_three_results.1 k,
    unanswered (scott_ground suspended_ground) no_three_results.2.1 k,
    unanswered (db_ground _) no_three_results.2.2 k⟩

end Affine

namespace Typed
open Affine.DB

private theorem inputs (s : Version) {a e} (p : Der .repaired [] [] e a) :
    Ground (.app (te interpreter) (te (represent s p))) := by
  have h : Scoped 0 (.app (te interpreter) (te (represent s p))) :=
    ⟨interpreter_scope, quote_scope s p 0⟩
  exact fun i => scoped_ground h i (Nat.zero_le _)

theorem machine64 (s : Version) {a b e x r}
    (p : Der .repaired [] [] e (.arrow a b)) (d : Der .repaired [] [] x a)
    (h : Returns (Church.rep (te interpreter)) (Church.rep (te (represent s p))) (Church.rep r)) :
    NoSlowerCBV (.app r (te x)) (te (.app e x)) :=
  typed_cost s p d ((returns_code (inputs s p)).mp h)

theorem machine_identity (s : Version) (b : Bool) :
    Returns (Church.rep (te interpreter)) (Church.rep (te (represent s (fixedDer b))))
      (Church.rep Church.ident) ∧
    NoSlowerCBV (.app Church.ident Church.ident) (te (.app fixedId (.tabs .star
      (.lam (.var 0) (.var 0))))) := by
  have h := ident_returns (inputs s (fixedDer b)) (interpret s (fixedDer b))
  exact ⟨h, machine64 s (fixedDer b) (polyId .repaired) h⟩

theorem machine_delayed (s : Version) (k : Nat) :
    mixAt k (Church.rep (te interpreter)) (Church.rep (te (represent s delayedDer))) = none :=
  unanswered (inputs s delayedDer) (no_erased_result s) k

/-- No type evidence or choice of derivation enters the runtime input. -/
@[expose] def specializeTyped (k : Nat) (e : Tm) :=
  mixAt k (Church.rep (te interpreter)) (Church.rep (erasedCode e))

theorem specializeTyped_eq (k : Nat) (s : Version) {e t} (p : Der .repaired [] [] e t) :
    specializeTyped k e =
      mixAt k (Church.rep (te interpreter)) (Church.rep (te (represent s p))) := by
  rw [represent_erased]
  rfl

theorem specializeTyped_exact {e t out} (p : Der .repaired [] [] e t) :
    (∃ k, specializeTyped k e = some out) ↔
      ∃ r, Residual (te interpreter) (erasedCode e) r ∧ out = Church.rep r := by
  have g := inputs .repaired p
  rw [represent_erased] at g
  exact returns_iff g

theorem specializeTyped_cost {k a b e x out}
    (p : Der .repaired [] [] e (.arrow a b)) (d : Der .repaired [] [] x a)
    (h : specializeTyped k e = some out) :
    ∃ r, out = Church.rep r ∧ NoSlowerCBV (.app r (te x)) (te (.app e x)) := by
  rw [specializeTyped_eq k .repaired p] at h
  obtain ⟨r, rfl, _⟩ := mix_correct h
  exact ⟨r, rfl, machine64 .repaired p d ⟨k, h⟩⟩

end Typed

end Papers.jones_optimal_partial_evaluation
