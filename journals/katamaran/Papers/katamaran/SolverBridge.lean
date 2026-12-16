module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Symbolic

public section

namespace Papers.katamaran.Artifact

/-!
§3.2. Comparison to the solver contract in Katamaran 0.2.0, Zenodo record 6865817,
v3, `theories/Symbolic/Worlds.v` (`inst_triangular`, `wsubst` and `SolverSpec`).
We express the clauses independently on the Lean contexts. Reordering by an
isomorphism is an additional case of the Lean representation. The proof relates
these Lean predicates and does not require an imported Rocq theorem.
-/

variable {G H : Type}

/-- Test each equation at the time its variable is removed. -/
@[expose] def equations {G H : Type} : Tri G H → G → Prop
  | .refl _, _ => True
  | .drop t, g => g.2 = t.eval g.1
  | .rename .., _ => True
  | .comp a b, g => equations a g ∧ equations b (a.project g)

/-- Path in the world reached by successive eliminations, before adding the residual. -/
@[expose] def solvedPath {G H : Type} : Tri G H → Path G → Path H
  | .refl _, p => p
  | .drop t, p => transport (.pair .var t) p
  | .rename _ r _ _, p => transport (.app r .var) p
  | .comp a b, p => solvedPath b (solvedPath a p)

/-- The sequence of local equations is equivalent to the reconstruction test. -/
theorem equations_iff (t : Tri G H) (g : G) : equations t g ↔ t.agrees g := by
  induction t with
  | refl => exact iff_of_true trivial rfl
  | drop t =>
    cases g
    simp [equations, Tri.agrees, Tri.project, Tri.build, Term.eval, eq_comm]
  | rename f r left _ => exact iff_of_true trivial (left g)
  | comp a b ih ik =>
    rw [equations, ih, ik]
    unfold Tri.agrees
    rw [Tri.build, Tri.project, Term.eval_sub]
    constructor
    · exact fun ⟨ha, hb⟩ => (congrArg (Term.eval · a.build) hb).trans ha
    · intro h
      have hb := congrArg a.project h
      rw [Tri.retract] at hb
      exact ⟨by rwa [hb] at h, hb⟩

/-- The transported path is equivalent to testing the old path after reconstruction. -/
theorem solvedPath_iff (t : Tri G H) (p : Path G) (h : H) :
    Holds h (solvedPath t p) ↔ Holds (t.build.eval h) p := by
  induction t with
  | refl => rfl
  | drop | rename => exact holds_transport _ _ _
  | comp a b ih ik => rw [solvedPath, ik, ih, Tri.build, Term.eval_sub]

/-- The two obligations for a successful solver answer. It must establish each
eliminated equation and preserve the query at every compatible target valuation. -/
@[expose] def success (w : World) (p : Path w.ctx) (s : Solution w.ctx) : Prop :=
  ∀ g, Holds g w.pc →
    (Holds g p → equations s.tri g) ∧
    (∀ h, Holds h (solvedPath s.tri w.pc) → g = s.tri.build.eval h →
      (Holds g p ↔ Holds h s.residual))

/-- Result-indexed solver obligations. A failing answer certifies inconsistency. -/
@[expose] def Spec (solve : Solver) : Prop :=
  ∀ (w : World) (p : Path w.ctx),
    match solve w p with
    | none => ∀ g, Holds g w.pc → ¬Holds g p
    | some s => success w p s

/-- A source valuation satisfying the equations has a unique compatible target,
namely the projection. This recovers the pointwise test in both directions. -/
theorem success_iff (w : World) (p : Path w.ctx) (s : Solution w.ctx) :
    success w p s ↔ ∀ g, Holds g w.pc → (Holds g p ↔ s.holds g) := by
  constructor
  · intro ok g old
    obtain ⟨forced, residual⟩ := ok g old
    have test (e : s.tri.agrees g) : Holds g p ↔ Holds (s.tri.project g) s.residual :=
      residual _ ((solvedPath_iff _ _ _).mpr (e.symm ▸ old)) e.symm
    constructor
    · intro query
      have e := (equations_iff _ _).mp (forced query)
      exact ⟨e, (test e).mp query⟩
    · exact fun ⟨e, rest⟩ => (test e).mpr rest
  · intro ok g old
    refine ⟨fun query => (equations_iff _ _).mpr ((ok g old).mp query).1, ?_⟩
    rintro h _ rfl
    rw [ok _ old, Solution.holds, Tri.agrees, Tri.retract]
    exact and_iff_right rfl

/-- Normalizing the artifact-shaped contract yields precisely the practical
hypothesis of symbolic refinement, independently of the outer iff in Fig. 10. -/
theorem spec_iff (solve : Solver) : Spec solve ↔ Pointwise.Spec solve := by
  unfold Spec Pointwise.Spec
  apply forall_congr'
  intro w
  apply forall_congr'
  intro p
  cases solve w p with
  | none => rfl
  | some s => exact success_iff w p s

/-- This solver interface admits the identity solver. -/
theorem defer_ok : Spec Pointwise.defer := (spec_iff _).mpr Pointwise.defer_ok

/-- Lemma 5.1 with the two successful-result clauses as the solver hypothesis. -/
theorem vc_sound {solve : Solver} {L : Language} {A B : Type} (ok : Spec solve)
    (c : Contract L.chunk A B) (e : Exp L A B) (h : (VC solve c e).sat ()) : vc c e :=
  symbolic_sound ((spec_iff _).mp ok) c e h

end Papers.katamaran.Artifact
