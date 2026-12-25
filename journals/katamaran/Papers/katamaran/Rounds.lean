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

public import Papers.katamaran.BooleanSolver

/-! # Composing solvers and processing lists of constraints
An independent Lean implementation of the control flow of Katamaran v3,
theories/Symbolic/Solver.v, lines 582–592 and 778–829. The primitive
simplifier is the Boolean fragment of this port.
-/

public section

namespace Papers.katamaran.Rounds

open Artifact

variable {G : Type}

/-- Append a second round after solving the residual of the first. -/
@[expose] def chain (s : Solution G) (t : Solution s.ctx) : Solution G :=
  ⟨t.ctx, .comp s.tri t.tri, t.residual⟩

theorem chain_holds (s : Solution G) (t : Solution s.ctx) (g : G) :
    (chain s t).holds g ↔ s.tri.agrees g ∧ t.holds (s.tri.project g) := by
  simp only [chain, Solution.holds, ← equations_iff, equations, Tri.project,
    Function.comp_apply, and_assoc]

/-- Only the transported old path is known. The residual is the next query. -/
abbrev intermediate (w : World) (s : Solution w.ctx) : World :=
  ⟨s.ctx, solvedPath s.tri w.pc⟩

/-- Fail on either contradiction, otherwise compose the two eliminations. -/
@[expose] def compose (first second : Solver) : Solver := fun w p =>
  (first w p).bind fun s => (second (intermediate w s) s.residual).map (chain s)

theorem compose_correct {first second : Solver}
    (a : Pointwise.Spec first) (b : Pointwise.Spec second) :
    Pointwise.Spec (compose first second) := by
  intro w p
  specialize a w p
  unfold compose
  cases h : first w p with
  | none => rw [h] at a; exact a
  | some s =>
    rw [h] at a
    have old (g : w.ctx) (hg : Holds g w.pc) (e : s.tri.agrees g) :
        Holds (s.tri.project g) (solvedPath s.tri w.pc) :=
      (solvedPath_iff _ _ _).mpr (e.symm ▸ hg)
    simp only [Option.bind_some]
    change ∀ g, Holds g w.pc → (Holds g p ↔ s.holds g) at a
    specialize b (intermediate w s) s.residual
    cases k : second (intermediate w s) s.residual with
    | none =>
      rw [k] at b
      intro g hg query
      obtain ⟨e, r⟩ := (a g hg).mp query
      exact b _ (old g hg e) r
    | some t =>
      rw [k] at b
      intro g hg
      change Holds g p ↔ (chain s t).holds g
      rw [chain_holds, a g hg, Solution.holds]
      exact and_congr_right fun e => b _ (old g hg e)

/-- Two generic rounds on either side of a user solver. -/
@[expose] def generic (round user : Solver) : Solver :=
  let twice := compose round round
  compose twice (compose user twice)

theorem generic_spec {round user : Solver} (r : Artifact.Spec round) (u : Artifact.Spec user) :
    Artifact.Spec (generic round user) := by
  have ok := (spec_iff _).mp r
  have twice := compose_correct ok ok
  exact (spec_iff _).mpr (compose_correct twice (compose_correct ((spec_iff _).mp u) twice))

/-- When processing an additional atom, retain the earlier unsolved obligations
and transport them through the newly solved equations. -/
@[expose] def extend (s : Solution G) (t : Solution s.ctx) : Solution G :=
  ⟨t.ctx, .comp s.tri t.tri, t.residual ++ transport t.tri.build s.residual⟩

theorem extend_holds (s : Solution G) (t : Solution s.ctx) (g : G) :
    (extend s t).holds g ↔ s.holds g ∧ t.holds (s.tri.project g) := by
  simp only [extend, Solution.holds, ← equations_iff, equations, Tri.project, Function.comp_apply,
    holds_append, holds_transport]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    rw [(equations_iff _ _).mp b] at d
    exact ⟨⟨a, d⟩, b, c⟩
  · rintro ⟨⟨a, d⟩, b, c⟩
    refine ⟨⟨a, b⟩, c, ?_⟩
    rw [(equations_iff _ _).mp b]
    exact d

/-- Process the tail first, then inspect the head in the reduced context. -/
@[expose] def run : Path G → Option (Solution G)
  | [] => some (residualOnly [])
  | a :: p => (run p).bind fun s =>
    (BooleanSolver.run [a.sub s.tri.build]).map (extend s)

theorem correct (p : Path G) (g : G) :
    match run p with
    | none => ¬Holds g p
    | some s => Holds g p ↔ s.holds g := by
  induction p with
  | nil => exact (residualOnly_holds _ _).symm
  | cons a p ih =>
    have cut : Holds g (a :: p) ↔ Holds g p ∧ a.holds g := by
      exact (holds_append g [a] p).trans ((and_congr_left' (holds_one g a)).trans and_comm)
    rw [run]
    cases h : run p with
    | none =>
      rw [h] at ih
      exact fun hp => ih (cut.mp hp).1
    | some s =>
      rw [h] at ih
      simp only [Option.bind_some]
      change Holds g p ↔ s.holds g at ih
      have eq (hs : s.holds g) :
          Holds (s.tri.project g) [a.sub s.tri.build] ↔ a.holds g := by
        rw [holds_one, Atom.holds_sub, hs.1]
      have ha := BooleanSolver.correct [a.sub s.tri.build] (s.tri.project g)
      cases k : BooleanSolver.run [a.sub s.tri.build] with
      | none =>
        rw [k] at ha
        intro hp
        obtain ⟨r, e⟩ := cut.mp hp
        exact ha ((eq (ih.mp r)).mpr e)
      | some t =>
        rw [k] at ha
        change Holds g (a :: p) ↔ (extend s t).holds g
        rw [extend_holds, cut, ih]
        exact and_congr_right fun hs => (eq hs).symm.trans ha

/-- A solver round for arbitrary paths, including heterogeneous residuals. -/
abbrev round : Solver := fun _ p => run p

theorem round_spec : Artifact.Spec round := by
  apply (spec_iff _).mpr
  intro w p
  unfold round
  cases h : run p <;> intro g _ <;> simpa only [h] using correct p g

/-- Instantiate the v3 schedule with the Boolean pass and a deferring user solver. -/
abbrev solve : Solver := generic round Pointwise.defer

theorem verified : Artifact.Spec solve := generic_spec round_spec Artifact.defer_ok

/-- The later literal is consistent. The first conflicting literal still rejects
the whole query, for either Boolean value. -/
theorem rejects (w : World) (b : Bool) :
    solve w [.flag (.lit b) (!b), .flag (.lit b) b] = none := by
  cases b <;> rfl

/-- An opaque predicate must be retained when the latest variable disappears. -/
theorem retained (G : Type) (p : Bool → Prop) (b : Bool) :
    ∃ s : Solution (G × Bool),
      run [.pred p .last, .flag .last b] = some s ∧
      s.ctx = G ∧ s.residual.length = 1 ∧
      ∀ g, s.holds g ↔ p g.2 ∧ g.2 = b := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro g
  have h := correct [.pred p .last, .flag .last b] g
  exact Iff.trans (Iff.symm h) ((holds_append g [.pred p .last] [.flag .last b]).trans
    (and_congr (holds_one _ _) (holds_one _ _)))

/-- A two-constraint precondition. The postcondition still observes the input. -/
abbrev restricted : Contract Empty Bool Bool :=
  { BooleanSolver.copy with req := [.pred (fun b => b = true) .var, .flag .var true] }

/-- A constant implementation under the restricted contract. -/
abbrev constant (b : Bool) : Exp BooleanSolver.lang Bool Bool := .ret (.lit b)

/-- The input is removed before the body runs. The opaque constraint remains. -/
theorem generated (b : Bool) :
    ∃ s : Solution (Unit × Bool), ∃ t : Tree s.ctx,
      VC solve restricted (constant b) = .quant .demonic Bool (.guard .demonic s t) ∧
      s.ctx = Unit ∧ s.residual.length = 1 ∧ s.holds ((), true) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
  exact (holds_one _ _).mpr rfl

/-- End-to-end regression. The feasible input forces the returned value. -/
theorem valid_iff (b : Bool) : (VC round restricted (constant b)).sat () ↔ b = true := by
  constructor
  · intro h
    obtain ⟨_, hs, _⟩ := h true ⟨rfl, (holds_one _ _).mpr rfl⟩
    exact Eq.symm (hs.2 _ (List.Mem.head _))
  · rintro rfl
    intro _ _
    exact ⟨(), ⟨rfl, (holds_one _ _).mpr rfl⟩, trivial⟩

theorem shallow : vc restricted (constant true) :=
  Artifact.vc_sound round_spec _ _ ((valid_iff true).mpr rfl)

end Papers.katamaran.Rounds
