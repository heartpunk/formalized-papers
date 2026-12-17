module

public import Papers.jones_optimal_partial_evaluation.Bounds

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

namespace Affine
open A Mode

theorem SSR.beta {a b} (s : SSR a b) : Beta (erase a) (erase b) := by
  induction s with
  | value | variableArg | affine => rw [erase_plug]; exact .contract _ _
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | under _ ih => exact .under ih

theorem Red.beta {a b} (r : Red a b) : Steps Beta (erase a) (erase b) := by
  induction r with
  | refl => exact .refl _
  | cons h _ ih => exact .cons h.beta ih

/-- Every program returned by the search satisfies the dynamic equation in Definition 2.1. -/
theorem search_dynamic {k f x t} (h : t ∈ specializeAt k f x) (y : Term) :
    Conv (.app t y) (call f x y) := by
  obtain ⟨a, ⟨r, _⟩, rfl⟩ := (search_exact f x t).mp ⟨k, h⟩
  have z := r.beta
  rw [erase_annotate] at z
  suffices ∀ {s u}, Steps Beta s u → Conv (.app u y) (.app s y) from this z
  intro s u v
  induction v with
  | refl => exact .refl _
  | cons h _ ih => exact .trans ih (.symm (.beta (.left h)))

/-- A value returning a suspended loop. -/
@[expose] def suspended := Term.lam (.lam (.app delta delta))

theorem suspended_ground : Ground suspended :=
  fun i => scoped_ground (n := 0) (e := suspended)
    (by simp only [suspended, delta, DB.Scoped]; decide) i (Nat.zero_le _)

theorem suspended_cost : TimeCBV (.app suspended Church.ident) 1 :=
  ⟨.app delta delta, .step (.contract _ _) (.done _)⟩

private theorem delta_normal : Normal Beta delta := by
  intro u h
  cases h with
  | under s => cases s with
    | left v | right v => cases v

private theorem only_loop {u} (h : Beta suspended u) : u = suspended := by
  cases h with
  | under s => cases s with
    | under t => cases t with
      | contract => rfl
      | left v | right v => exact (delta_normal _ v).elim

private theorem loop_steps {s t} (r : Steps Beta s t) (e : s = suspended) :
    t = suspended := by
  induction r with
  | refl => exact e
  | cons h _ ih => subst_vars; exact ih (only_loop h)

private theorem reducible {a} (h : erase a = suspended) : ∃ b, SSR a b := by
  cases a with
  | lam _ b =>
    cases b with
    | lam _ c =>
      cases c with
      | app f x =>
        cases f <;> cases x <;> simp only [suspended, delta, erase, Term.lam.injEq,
          Term.app.injEq, reduceCtorEq, and_false, false_and] at h
        rename_i m _ _ _
        cases m with
        | one => exact ⟨_, .under (.under (.affine _ _))⟩
        | many => exact ⟨_, .under (.under (.value _ _ _))⟩
      | _ => simp [suspended, erase] at h
    | _ => simp [suspended, erase] at h
  | _ => simp [suspended, erase] at h

/-- Confluence forces any normal result to be reachable from the suspended loop. -/
theorem suspended_no_result {u q} (g : Ground (.app u q))
    (h : Specializes (.app u q) suspended) : ¬ ∃ t, Residual u q t := by
  rintro ⟨_, b, ⟨rb, nb⟩, _⟩
  obtain ⟨a, ra, ea⟩ := h
  obtain ⟨z, az, bz⟩ := confluent ⟨_, (annotate_wf g).closed (fun _ => many)⟩ ra rb
  have same : b = z.raw := by
    generalize z.raw = c at bz ⊢
    cases bz with
    | refl => rfl
    | cons step _ => exact (nb _ step).elim
  obtain ⟨w, step⟩ := reducible (loop_steps az.beta ea)
  exact nb w (same.symm ▸ step)

/-- All three untyped interpreters encounter this failure on a closed function. -/
theorem no_three_results :
    (¬ ∃ t, Residual Church.u (Church.rep suspended) t) ∧
    (¬ ∃ t, Residual (erase Scott.msint) (Scott.rep suspended) t) ∧
    (¬ ∃ t, Residual (erase DB.dbint) (DB.rep suspended) t) :=
  ⟨suspended_no_result (church_ground suspended_ground) (church_strong _),
   suspended_no_result (scott_ground suspended_ground) (Scott.strong _),
   suspended_no_result (db_ground _)
     (DB.strong _ (ground_scoped (fun i _ => suspended_ground i)))⟩

end Affine

end Papers.jones_optimal_partial_evaluation
