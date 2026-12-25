module

public import Papers.jones_optimal_partial_evaluation.Suspended
public import Papers.jones_optimal_partial_evaluation.TypedSuspended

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

open Term

/-- Definition 2.3 with the static program quoted twice. The paper uses a fixed
time function, here represented by the graph of its finite measurements. -/
@[expose] def JonesComparison (time : Term → Nat → Prop) (q : Term → Term)
    (mix u p d : Term) :=
  ∀ r, Conv (call mix (q u) (q (q p))) (q r) →
    ∀ n, time (app p d) n → ∃ m, m ≤ n ∧ time (app r d) m

/-- Definition 2.3 in the untyped setting. Every pair of terms is tested.
The final clause retains the distinction between the existence and cost of the result. -/
@[expose] def JonesOptimal (time : Term → Nat → Prop) (q : Term → Term) (mix u : Term) :=
  PartialEvaluator q mix ∧ SelfInterpreter q u ∧
    ∀ p d, JonesComparison time q mix u p d

/-- Stronger total reading of the displayed output equation in Definition 2.3. -/
@[expose] def JonesTotal (time : Term → Nat → Prop) (q : Term → Term) (mix u : Term) :=
  JonesOptimal time q mix u ∧ ∀ p, ∃ r, Conv (call mix (q u) (q (q p))) (q r)

namespace Affine

theorem Specializes.convertible {p r} (h : Specializes p r) : Conv p r := by
  obtain ⟨a, s, rfl⟩ := h
  have c := s.beta.conv
  rw [erase_annotate] at c
  exact c

theorem scott_interpreter : SelfInterpreter Scott.rep (erase Scott.msint) :=
  fun p => (Scott.strong p).convertible

theorem db_interpreter {p} (h : Ground p) :
    Conv (.app (erase DB.dbint) (DB.rep p)) p :=
  (DB.strong p (ground_scoped (fun i _ => h i))).convertible

/-- A returned specialization is unique across all search depths. -/
theorem search_unique {f x a b k l} (g : Ground (.app f x))
    (ha : a ∈ specializeAt k f x) (hb : b ∈ specializeAt l f x) : a = b := by
  obtain ⟨u, hu, rfl⟩ := (search_exact f x a).mp ⟨_, ha⟩
  obtain ⟨v, hv, rfl⟩ := (search_exact f x b).mp ⟨_, hb⟩
  exact congrArg erase (normal_unique g hu hv)

/-- Direct consumer of the Section 5 search. No caller-supplied residual graph proof. -/
theorem search_cost {u q p d r k} (g : Ground (.app u q)) (hd : Ground d)
    (h : Specializes (.app u q) p) (out : r ∈ specializeAt k u q) :
    NoSlowerCBV (.app r d) (.app p d) :=
  bridge g hd h ((search_exact u q r).mp ⟨k, out⟩)

end Affine

end Papers.jones_optimal_partial_evaluation
