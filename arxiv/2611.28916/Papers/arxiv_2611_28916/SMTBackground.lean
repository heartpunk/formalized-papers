module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”,
arXiv:2611.28916v1 (21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the SMT
semantics and encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.SMTSignature
public import Papers.arxiv_2611_28916.Query

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## Ground queries at the interface to the solver (§§6.5–6.7)

Queries use the generated signature. Normalization removes constructor
tags only after their corresponding guards have been checked. The equivalence
below is for the mathematical, paired target circuits of `Enc.Packet`; it does
not assume that a string printer or a solver implementation is correct.
-/

open Enc Check

variable {R : Type} {D : Decl} {T : Ctx} {q : Query} {names : List String}

/-- The assignment seen by a target circuit after guard checking. -/
@[expose] noncomputable def values (B : Reals R) (D : Decl) (T : Ctx)
    (gs : String → Ground R) : Enc.Valuation :=
  fun x => normalize B D (T x) (gs x)

/-- Existence of typed ground assignments for all declared variables. -/
@[expose] def GroundGuards (B : Reals R) (D : Decl) (T : Ctx) (names : List String)
    (gs : String → Ground R) : Prop :=
  ∀ x, Declared T names x → ∃ r, ReadVar B D (T x) (gs x) r

/-- Every ground assignment satisfying the guard equations supplies a query valuation. -/
theorem ground_guards_iff (B : Reals R) (gs : String → Ground R) :
    GroundGuards B D T names gs ↔ Guards D T names (values B D T gs) := by
  simp only [GroundGuards, Guards, values, guard_iff]

/-- Lift a guarded valuation back to constructor trees. Outside the domain,
both valuations are completed by the same absent term. -/
theorem lift_valuation (B : Reals R) {ρ : Enc.Valuation} (h : Guards D T names ρ) :
    ∃ gs, GroundGuards B D T names gs ∧
      restrict T names (values B D T gs) .absent = restrict T names ρ .absent := by
  classical
  have all : ∀ x, ∃ g, Declared T names x →
      normalize B D (T x) g = ρ x ∧ ∃ r, ReadVar B D (T x) g r := by
    intro x
    by_cases hx : Declared T names x
    · obtain ⟨g, hg⟩ := realize B (h x hx)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨.absent, fun k => (hx k).elim⟩
  let gs := fun x => (all x).choose
  have ok := fun x => (all x).choose_spec
  refine ⟨gs, fun x hx => (ok x hx).2, ?_⟩
  funext x
  by_cases hx : Declared T names x
  · simp only [restrict, ite_eq_left hx, values]
    exact (ok x hx).1
  · simp [restrict, hx]

/-- Query satisfiability with ground terms for variables. Both value and
guard channels of the encoded packet use the same interpretation. -/
@[expose] def GroundSat (B : Reals R) (D : Decl) (q : Query) : Prop :=
  ∃ A gs, Theory D A ∧ GroundGuards B D q.types q.names gs ∧
    let η := restrict q.types q.names (values B D q.types gs) .absent
    Passes D A η q.terms ∧ Enc.Term.run D A η q.terms.body = .rep (.bool true)

/-- Ground satisfiability and normalized query satisfiability agree in both directions. -/
theorem ground_sat_iff (B : Reals R) (D : Decl) (q : Query) :
    GroundSat B D q ↔ Query.sat D q := by
  constructor
  · rintro ⟨A, gs, h, hg, eq⟩
    exact ⟨A, _, h, (ground_guards_iff B gs).mp hg, eq⟩
  · rintro ⟨A, ρ, h, hr, eq⟩
    obtain ⟨gs, hg, ev⟩ := lift_valuation B hr
    refine ⟨A, gs, h, hg, ?_⟩
    rw [ev]
    exact eq

/-- A well-sorted query uses a valid background vocabulary and a Boolean result rank. -/
theorem query_signature (gd : Good D) (w : Query.sorted D q) (std : Ranks)
    (base : ∀ n ss s, std n ss s → Sorted (signature D q.types std) s ∧
      ∀ t ∈ ss, Sorted (signature D q.types std) t) :
    (signature D q.types std).Valid ∧ sortOf q.terms.sort = .bool :=
  ⟨signature_valid gd w.1 base, by rw [w.2.2]; rfl⟩

/-- Solver compliance stated on ground values gives exactly the contract needed by 6.6. -/
theorem compliant {B : Reals R} {solve : Query → Answer}
    (solver : Compliant (Query.sorted D) (GroundSat B D) solve) :
    SolverOK D solve := by
  constructor
  · intro q h yes
    exact (ground_sat_iff B D q).mp (solver.yes h yes)
  · intro q h no sat
    exact solver.no h no ((ground_sat_iff B D q).mpr sat)

/-- The complete expression check accepts solver correctness on the ground model. -/
theorem ground_check {B : Reals R} {solve : Query → Answer}
    (gd : Good D) (enc : BooleanEncoding D)
    (solver : Compliant (Query.sorted D) (GroundSat B D) solve) :
    Reliable D (checkSat D solve) :=
  of_encoding gd enc (compliant solver)

end Papers.arxiv_2611_28916.SMT
