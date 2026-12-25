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

public import Papers.katamaran.SolverBridge

public section

namespace Papers.katamaran.BooleanSolver

/-- Two inspectable cases of v3 theories/Symbolic/Solver.v:98–107,493–498.
All other inputs, including opaque applications, retain the original query. -/
@[expose] def branch : {G : Type} → Term G Bool → Bool → Option (Solution G)
  | _, .lit x, b => if x = b then some (residualOnly []) else none
  | _, .last, b => some (Pointwise.eliminate (.lit b))
  | _, t, b => some (residualOnly [.flag t b])

/-- Inspect singleton Boolean queries and defer every other path unchanged. -/
@[expose] def run {G : Type} : Path G → Option (Solution G)
  | a :: c :: p => some (residualOnly (a :: c :: p))
  | [.flag t b] => branch t b
  | p => some (residualOnly p)

/-- A world-indexed solver whose answers are valid even without the old path. -/
@[expose] def solve : Solver := fun _ p => run p

theorem correct {G : Type} (p : Path G) (g : G) :
    (match run p with
    | none => ¬Holds g p
    | some s => Holds g p ↔ s.holds g) := by
  cases p with
  | nil => exact (residualOnly_holds _ _).symm
  | cons a p =>
    cases p with
    | cons => exact (residualOnly_holds _ _).symm
    | nil =>
      cases a with
      | pred | eq => exact (residualOnly_holds _ _).symm
      | flag t b =>
        simp only [run]
        fun_cases branch t b
        · simp_all [branch, Atom.holds, Term.eval]
        · simp_all [branch, Atom.holds, Term.eval]
        · rcases g with ⟨x, y⟩
          simp [branch, Atom.holds, Term.eval, Pointwise.eliminate, Solution.holds,
            Tri.agrees, Tri.build, Tri.project, eq_comm]
        · rw [branch] <;> first | exact (residualOnly_holds _ _).symm | assumption

theorem pointwise : Pointwise.Spec solve := by
  intro w p
  unfold solve
  cases h : run p <;> intro g _ <;> simpa only [h] using correct p g

theorem artifact : Artifact.Spec solve := (Artifact.spec_iff _).mpr pointwise

/-- Both polarities handle an inconsistent literal without evaluating the continuation. -/
theorem contradiction (w : World) (k : Box (Post One) w) :
    guard solve .demonic w [.flag (.lit true) false] k = .top ∧
    guard solve .angelic w [.flag (.lit true) false] k = .bot := ⟨rfl, rfl⟩

/-- Selecting a Boolean branch removes the fresh variable from the continuation. -/
theorem eliminates (w : World) (b : Bool) (m : Mode)
    (k : Box (Post One) (fresh w Bool)) :
    let s := Pointwise.eliminate (G := w.ctx) (.lit b)
    guard solve m (fresh w Bool) [.flag (newest w Bool) b] k =
      .guard m s (k (u := nextWorld (fresh w Bool) s) (advance (fresh w Bool) s) .unit) :=
  rfl

/-- A generated conditional with an infeasible branch, for arbitrary continuations. -/
theorem pruned {L : Language} {G A : Type} (w : World)
    (t f : Exp L G A) (k : Box (K L.chunk G A) w) (s : Sym G w) (h : Cells L.chunk w) :
    ∃ r, Exec solve (.ite (.lit false) t f) w k s h = .conj .top r :=
  ⟨_, rfl⟩

/-- The generator eliminates the newest Boolean on each arm. Both continuations
now have the original context, with the path condition transported into it. -/
theorem fork {L : Language} {A : Type} (w : World)
    (t f : Exp L Bool A) (k : Box (K L.chunk Bool A) (fresh w Bool))
    (h : Cells L.chunk (fresh w Bool)) :
    ∃ l r : Tree w.ctx,
      Exec solve (.ite .var t f) (fresh w Bool) k (newest w Bool) h =
        .conj (.guard .demonic (Pointwise.eliminate (.lit true)) l)
          (.guard .demonic (Pointwise.eliminate (.lit false)) r) :=
  ⟨_, _, rfl⟩

/-- A contract that observes which arm was taken. -/
abbrev copy : Contract Empty Bool Bool where
  scope := Bool
  pattern := .var
  pre := []
  req := []
  witness := Unit
  ens := [.pred (fun x : Bool × Bool × Unit => x.1 = x.2.1) .var]
  post := []

/-- A closed signature, with no callees or resources. -/
abbrev lang : Language :=
  ⟨Empty, Empty, fun _ => Bool, fun _ => Bool, fun f => nomatch f⟩

/-- The Boolean input is split and returned as the corresponding literal. -/
abbrev body : Exp lang Bool Bool :=
  .ite .var (.ret (.lit true)) (.ret (.lit false))

/-- The complete generator really selects both eliminating answers. In particular
the two postconditions live in Unit, after substitution of the input Boolean. -/
theorem generated :
    ∃ l r : Tree Unit, VC solve copy body =
      .quant .demonic Bool (.guard .demonic (residualOnly [])
        (.conj (.guard .demonic (Pointwise.eliminate (.lit true)) l)
          (.guard .demonic (Pointwise.eliminate (.lit false)) r))) :=
  ⟨_, _, rfl⟩

theorem generated_valid : (VC solve copy body).sat () := by
  intro b _
  constructor
  · intro h
    refine ⟨(), ?_, trivial⟩
    exact ⟨rfl, (holds_one _ _).mpr rfl⟩
  · intro h
    refine ⟨(), ?_, trivial⟩
    exact ⟨rfl, (holds_one _ _).mpr rfl⟩

end Papers.katamaran.BooleanSolver
