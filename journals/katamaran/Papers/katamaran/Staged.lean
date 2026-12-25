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
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Rounds

/-! # Boolean phases of the v3 generic solver
Independent implementation of theories/Symbolic/Solver.v:491–498, 582–592,
709–749 and 822–829. Preserve literals produced during unification until
the next simplification pass. Only literal tests and tests on one Boolean variable enter this pass.
-/

public section

namespace Papers.katamaran.Staged

open Artifact

variable {G : Type}

/-- Guards over one shared Boolean coordinate. Keep its identity until
unification, before erasing the context shape to a Lean type. -/
inductive Test where
  | last (b : Bool)
  | lit (x b : Bool)
  deriving DecidableEq

/-- Interpret a test as the existing Boolean flag constraint. -/
@[expose] def atom : Test → Atom (G × Bool)
  | .last b => .flag .last b
  | .lit x b => .flag (.lit x) b

/-- Erase the shared-coordinate syntax after fixing the prefix type. -/
abbrev path (G : Type) (p : List Test) : Path (G × Bool) := p.map atom

private theorem cons_iff (a : Atom G) (p : Path G) (g : G) :
    Holds g (a :: p) ↔ a.holds g ∧ Holds g p :=
  (holds_append g [a] p).trans (and_congr_left' (holds_one g a))

/-- A simplifying pass followed by exact assumption lookup. -/
@[expose] def prepare (pc : List Test) : List Test → Option (List Bool)
  | [] => some []
  | .lit x b :: p => if x = b then prepare pc p else none
  | .last b :: p =>
    if Test.last b ∈ pc then prepare pc p else (prepare pc p).map (b :: ·)

/-- Reconstruct the newest-variable tests left after simplification. -/
abbrev guards (G : Type) (bs : List Bool) := path G (bs.map Test.last)

theorem prepare_iff (pc p : List Test) (g : G × Bool) (hp : Holds g (path G pc)) :
    match prepare pc p with
    | none => ¬Holds g (path G p)
    | some q => Holds g (path G p) ↔ Holds g (guards G q) := by
  induction p with
  | nil => exact Iff.rfl
  | cons a p ih =>
    cases a with
    | lit x b =>
      by_cases h : x = b
      · cases e : prepare pc p <;>
          simp_all [prepare, path, List.map_cons, cons_iff, atom, Atom.holds,
            Term.eval, true_and]
      · simp [prepare, h, path, cons_iff, atom, Atom.holds, Term.eval]
    | last b =>
      by_cases h : Test.last b ∈ pc
      · have ha : (atom (.last b)).holds g := hp _ (List.mem_map_of_mem h)
        cases e : prepare pc p <;>
          simp_all [prepare, path, List.map_cons, cons_iff, true_and]
      · cases e : prepare pc p <;>
          simp_all [prepare, guards, path, cons_iff]

/-- The last test fixes the coordinate. Earlier tests become literal residuals. -/
@[expose] def collect : List Bool → Option (Bool × Path G)
  | [] => none
  | b :: p =>
    match collect p with
    | none => some (b, [])
    | some (x, r) => some (x, .flag (.lit x) b :: r)

/-- Turn the collected equation and residual into a triangular answer. -/
@[expose] def answer : Option (Bool × Path G) → Solution (G × Bool)
  | none => residualOnly []
  | some (x, r) => ⟨G, .drop (.lit x), r⟩

private theorem drop_iff (x : Bool) (r : Path G) (g : G × Bool) :
    (answer (some (x, r))).holds g ↔ g.2 = x ∧ Holds g.1 r := by
  rw [answer, Solution.holds, ← equations_iff]
  rfl

theorem collect_iff (p : List Bool) (g : G × Bool) :
    Holds g (guards G p) ↔ (answer (collect p)).holds g := by
  induction p with
  | nil => exact (residualOnly_holds _ _).symm
  | cons b p ih =>
    change Holds g (atom (.last b) :: guards G p) ↔ _
    rw [cons_iff, ih, collect]
    cases e : collect (G := G) p with
    | none =>
      cases g
      simp [answer, residualOnly, atom, Atom.holds, Term.eval, Solution.holds,
        Tri.agrees, Tri.build, Tri.project, eq_comm]
    | some z =>
      obtain ⟨x, r⟩ := z
      simp only [drop_iff, cons_iff, atom, Atom.holds, Term.eval]
      constructor
      · rintro ⟨a, h, t⟩
        exact ⟨h, h.symm.trans a, t⟩
      · rintro ⟨h, a, t⟩
        exact ⟨h.trans a, h, t⟩

/-- First round on the shared-coordinate syntax. -/
@[expose] def first (G : Type) (pc p : List Test) : Option (Solution (G × Bool)) :=
  (prepare pc p).map fun bs => answer (collect bs)

theorem verified (pc p : List Test) (g : G × Bool) (hp : Holds g (path G pc)) :
    match first G pc p with
    | none => ¬Holds g (path G p)
    | some s => Holds g (path G p) ↔ s.holds g := by
  have h := prepare_iff pc p g hp
  unfold first
  cases e : prepare pc p with
  | none => rw [e] at h; exact h
  | some bs =>
    rw [e] at h
    exact h.trans (collect_iff bs g)

/-- The remaining four calls take ordinary worlds, including the transported
old assumptions. The user solver sees the result of the second pass. -/
abbrev rest (user : Solver) : Solver :=
  Rounds.compose Rounds.round
    (Rounds.compose user (Rounds.compose Rounds.round Rounds.round))

/-- Add one Boolean coordinate and the supplied path to a context. -/
abbrev world (G : Type) (pc : List Test) : World := ⟨G × Bool, path G pc⟩

/-- Run the shared-coordinate pass and feed its output to the remaining stages. -/
@[expose] def solve (user : Solver) (G : Type) (pc p : List Test) :
    Option (Solution (G × Bool)) :=
  (first G pc p).bind fun s =>
    (rest user (Rounds.intermediate (world G pc) s) s.residual).map (Rounds.chain s)

theorem schedule {user : Solver} (ok : Artifact.Spec user)
    (pc p : List Test) (g : G × Bool) (hp : Holds g (path G pc)) :
    match solve user G pc p with
    | none => ¬Holds g (path G p)
    | some s => Holds g (path G p) ↔ s.holds g := by
  have h := verified pc p g hp
  unfold solve
  cases e : first G pc p with
  | none => rw [e] at h; exact h
  | some s =>
    rw [e] at h
    change Holds g (path G p) ↔ s.holds g at h
    have r := (spec_iff _).mp Rounds.round_spec
    have spec : Pointwise.Spec (rest user) :=
      Rounds.compose_correct r
        (Rounds.compose_correct ((spec_iff _).mp ok) (Rounds.compose_correct r r))
    let w := Rounds.intermediate (world G pc) s
    have old (a : s.tri.agrees g) : Holds (s.tri.project g) w.pc :=
      (solvedPath_iff _ _ _).mpr (a.symm ▸ hp)
    specialize spec w s.residual
    simp only [Option.bind_some]
    cases k : rest user w s.residual with
    | none =>
      rw [k] at spec
      intro query
      obtain ⟨a, t⟩ := h.mp query
      exact spec _ (old a) t
    | some t =>
      rw [k] at spec
      change Holds g (path G p) ↔ (Rounds.chain s t).holds g
      rw [Rounds.chain_holds, h, Solution.holds]
      exact and_congr_right fun a => spec _ (old a)

/-- Assumptions remove repeated tests before any variable is eliminated. -/
theorem assumed (G : Type) (b : Bool) :
    first G [.last b] [.last b] = some (residualOnly []) := by
  cases b <;> rfl

/-- The first round keeps a literal. The second rejects before any user call. -/
theorem opposing (user : Solver) (G : Type) (b : Bool) :
    first G [] [.last (!b), .last b] =
      some (answer (some (b, [.flag (.lit b) (!b)]))) ∧
    solve user G [] [.last (!b), .last b] = none := by
  cases b <;> exact ⟨rfl, rfl⟩

private theorem literals (bs : List Bool) (x : Bool) (r : Path G)
    (e : collect bs = some (x, r)) :
    ∀ a ∈ r, ∃ b, a = .flag (.lit x) b := by
  induction bs generalizing r with
  | nil => cases e
  | cons b bs ih =>
    rw [collect] at e
    cases k : collect (G := G) bs with
    | none => rw [k] at e; cases e; simp
    | some z =>
      obtain ⟨y, t⟩ := z
      rw [k] at e
      cases e
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact ⟨b, rfl⟩
      · exact ih t k a ht

private theorem checked (x : Bool) (r : Path G)
    (shape : ∀ a ∈ r, ∃ b, a = .flag (.lit x) b)
    (s : Solution G) (e : Rounds.run r = some s) (g : G) : Holds g r := by
  induction r generalizing s with
  | nil => exact holds_nil _
  | cons a p ih =>
    obtain ⟨b, rfl⟩ := shape a (List.Mem.head _)
    rw [Rounds.run] at e
    cases k : Rounds.run p with
    | none => rw [k] at e; cases e
    | some t =>
      rw [k] at e
      have h : x = b := by
        by_cases eq : x = b
        · exact eq
        · simp [Atom.sub, Term.sub, BooleanSolver.run, BooleanSolver.branch, eq] at e
      exact (cons_iff _ _ _).mpr ⟨h, ih (fun a ha => shape a (List.Mem.tail _ ha)) t k⟩

/-- On a fresh coordinate with no prior assumptions, the second pass detects
every inconsistent query. The witness uses the supplied prefix of the valuation. -/
theorem rejects_iff (u : G) (p : List Test) :
    solve Pointwise.defer G [] p = none ↔ ∀ b, ¬Holds (u, b) (path G p) := by
  constructor
  · intro e b
    have h := schedule Artifact.defer_ok [] p (u, b) (holds_nil _)
    rw [e] at h
    exact h
  · intro bad
    unfold solve first
    cases e : prepare [] p with
    | none => rfl
    | some bs =>
      have no (b : Bool) : ¬(answer (collect bs)).holds (u, b) := by
        have h := prepare_iff [] p (u, b) (holds_nil _)
        rw [e] at h
        exact fun t => bad b (h.mpr ((collect_iff bs _).mpr t))
      cases k : collect (G := G) bs with
      | none =>
        specialize no true
        rw [k] at no
        exact False.elim (no ((residualOnly_holds _ _).mpr (holds_nil _)))
      | some z =>
        obtain ⟨x, r⟩ := z
        specialize no x
        rw [k, drop_iff] at no
        cases j : Rounds.run r with
        | some s => exact False.elim (no ⟨rfl, checked x r (literals bs x r k) s j u⟩)
        | none =>
          simp only [Option.map_some, Option.bind_some, k, rest, Rounds.compose,
            Rounds.round, answer, j, Option.bind_none, Option.map_none]

/-- Both guard polarities use the same answer consumer as the executor. -/
theorem refine {user : Solver} (ok : Artifact.Spec user) (m : Mode)
    (pc p : List Test) (i : Val (world G pc)) (k : Box (Post One) (world G pc)) (q : Prop)
    (post : ∀ {u} (a : Arrow (world G pc) u) (j : Val u), a.pull j = i →
      satisfies j (k a .unit) q) :
    satisfies i (guardResult m (world G pc) (solve user G pc p) k)
      (m.guard (Holds i.val (path G p)) q) := by
  apply refine_guardResult m i (path G p) (solve user G pc p) _ k q post
  have h := schedule ok pc p i.val i.property
  cases e : solve user G pc p <;> rw [e] at h <;> exact h

end Papers.katamaran.Staged
