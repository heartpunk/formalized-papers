module

public import Papers.jones_optimal_partial_evaluation.Calculus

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

/-- Left-associated application to two arguments. -/
@[expose] def call (f x y : Term) := app (app f x) y

/-- Definition 2.1. Quantification over normal forms does not require normalization. -/
@[expose] def PartialEvaluator (q : Term → Term) (mix : Term) :=
  ∀ p x, ∃ px, (∀ t, NF Beta (call mix (q p) (q x)) t → t = q px) ∧
    ∀ y, Conv (app px y) (call p x y)

/-- Definition 2.2. -/
@[expose] def SelfInterpreter (q : Term → Term) (u : Term) :=
  ∀ p, Conv (app u (q p)) p

/-- Figure 2 as a graph law for inputs with a beta normal form. -/
@[expose] def MogensenSpec (q : Term → Term) (mix : Term) :=
  ∀ f d t, NF Beta (app f d) t → Conv (call mix (q f) (q d)) (q t)

theorem Steps.conv {s t} (h : Steps Beta s t) : Conv s t := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .trans (.beta h) ih

variable {q : Term → Term} {mix : Term}

/-- The left column of Figure 1 is conditional on finding a normal form. -/
theorem specialize (h : PartialEvaluator q mix) (p x : Term) :
    ∃ t, ((∃ n, NF Beta (call mix (q p) (q x)) n) →
      Conv (call mix (q p) (q x)) (q t)) ∧ ∀ y, Conv (app t y) (call p x y) := by
  obtain ⟨t, ht, e⟩ := h p x
  refine ⟨t, ?_, e⟩
  rintro ⟨n, hn⟩
  rw [← ht n hn]
  exact hn.1.conv

theorem compile (h : PartialEvaluator q mix) (int s : Term) :
    ∃ t, ((∃ n, NF Beta (call mix (q int) (q (q s))) n) →
      Conv (call mix (q int) (q (q s))) (q t)) ∧
      ∀ x, Conv (app t x) (call int (q s) x) :=
  specialize h int (q s)

theorem compiler (h : PartialEvaluator q mix) (int : Term) :
    ∃ comp, ((∃ n, NF Beta (call mix (q mix) (q (q int))) n) →
      Conv (call mix (q mix) (q (q int))) (q comp)) ∧
      ∀ s, Conv (app comp (q (q s))) (call mix (q int) (q (q s))) := by
  obtain ⟨c, hc, e⟩ := specialize h mix (q int)
  exact ⟨c, hc, fun s => e (q (q s))⟩

/-- Rows three and four share a single witness. -/
theorem generator (h : PartialEvaluator q mix) :
    ∃ cogen, ((∃ n, NF Beta (call mix (q mix) (q (q mix))) n) →
      Conv (call mix (q mix) (q (q mix))) (q cogen)) ∧
      ∀ int, Conv (app cogen (q (q int))) (call mix (q mix) (q (q int))) := by
  obtain ⟨c, hc, e⟩ := specialize h mix (q mix)
  exact ⟨c, hc, fun int => e (q (q int))⟩

theorem fourth {c : Term}
    (out : Conv (call mix (q mix) (q (q mix))) (q c))
    (spec : ∀ int, Conv (app c (q (q int))) (call mix (q mix) (q (q int)))) :
    Conv (app c (q (q mix))) (q c) :=
  .trans (spec mix) out

theorem mixpoint (h : PartialEvaluator q mix)
    (hn : ∃ n, NF Beta (call mix (q mix) (q (q mix))) n) :
    ∃ cogen, Conv (call mix (q mix) (q (q mix))) (q cogen) ∧
      (∀ int, Conv (app cogen (q (q int))) (call mix (q mix) (q (q int)))) ∧
      Conv (app cogen (q (q mix))) (q cogen) := by
  obtain ⟨c, hc, e⟩ := generator h
  exact ⟨c, hc hn, e, fourth (hc hn) e⟩

/-- Definitions 3.1 and 3.2. The comparison is applied to whole runs. -/
@[expose] def Safe (r : Term → Term → Prop) (noSlower : Term → Term → Prop) :=
  ∀ ⦃s t⦄, Steps r s t → ∀ x, noSlower (app t x) (app s x)

/-- Definition 3.2 requires reduction to the source program for every input. -/
@[expose] def Strong (r : Term → Term → Prop) (u : Term) (rep : Term → Term) :=
  ∀ p, Steps r (app u (rep p)) p

/-- Every pair of finite reductions from the same source can be joined. -/
@[expose] def Confluent (r : Term → Term → Prop) :=
  ∀ ⦃s t v⦄, Steps r s t → Steps r s v → ∃ w, Steps r t w ∧ Steps r v w

/-- Theorem 3.3 with the partial NF operator expressed by its graph. -/
theorem normalization_bound {r cost : Term → Term → Prop} {u : Term}
    (hc : Confluent r) (hs : Safe r cost) (hu : Strong r u q)
    (p d t : Term) (hn : NF r (app u (q p)) t) : cost (app t d) (app p d) := by
  obtain ⟨w, hp, ht⟩ := hc (hu p) hn.1
  cases ht with
  | refl => exact hs hp d
  | cons h _ => exact (hn.2 _ h).elim

/-- Finite-cost reading of a time comparison, as in Corollary 4.6. -/
@[expose] def NoSlowerCBV (t s : Term) :=
  ∀ n, TimeCBV s n → ∃ m, m ≤ n ∧ TimeCBV t m

theorem cbv_bound {r : Term → Term → Prop} {u : Term}
    (hc : Confluent r) (hs : Safe r NoSlowerCBV) (hu : Strong r u q)
    (p d t : Term) (hn : NF r (app u (q p)) t)
    (n : Nat) (run : TimeCBV (app p d) n) :
    ∃ m, m ≤ n ∧ TimeCBV (app t d) m :=
  normalization_bound hc hs hu p d t hn n run

end Papers.jones_optimal_partial_evaluation
