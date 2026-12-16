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

public import Papers.katamaran.World

public section

namespace Papers.katamaran

/-!
Figs. 9–10 and §3.6. The literal biconditionals in Fig. 10 and the artifact's
result-indexed contract are formalized separately. A unification stores both the
rebuilding substitution and the projection forgetting the eliminated variables.
-/

variable {G H J A : Type} {w u : World}

/-- A sequence of triangular eliminations. Reordering a context permits elimination
away from its rightmost position. -/
inductive Tri : Type → Type → Type 1 where
  | refl (G : Type) : Tri G G
  | drop {G A : Type} (t : Term G A) : Tri (G × A) G
  | rename {G H : Type} (f : G → H) (r : H → G)
      (left : ∀ x, r (f x) = x) (right : ∀ y, f (r y) = y) : Tri G H
  | comp {G H J : Type} (a : Tri G H) (b : Tri H J) : Tri G J

/-- The substitution used to transport earlier terms to the smaller context. -/
@[expose] def Tri.build {G H : Type} : Tri G H → Term H G
  | .refl _ => .var
  | .drop t => .pair .var t
  | .rename _ r _ _ => .app r .var
  | .comp a b => Term.sub b.build a.build

/-- Forget just the eliminated coordinates of a valuation. -/
@[expose] def Tri.project {G H : Type} : Tri G H → G → H
  | .refl _ => id
  | .drop _ => Prod.fst
  | .rename f _ _ _ => f
  | .comp a b => b.project ∘ a.project

/-- Projecting after rebuilding is always identity. -/
@[simp] theorem Tri.retract (t : Tri G H) (h : H) :
    t.project (t.build.eval h) = h := by
  induction t with
  | refl | drop => rfl
  | rename _ _ _ right => exact right h
  | comp a b ha hb => simp [Tri.project, Tri.build, ha, hb]

/-- Viewing a triangular substitution as a system of equations. -/
@[expose] def Tri.agrees (t : Tri G H) (g : G) : Prop :=
  t.build.eval (t.project g) = g

/-- A solver answer before imposing a correctness contract. -/
structure Solution (G : Type) where
  /-- Variables remaining after elimination. -/
  ctx : Type
  /-- Sequence of solved equations. -/
  tri : Tri G ctx
  /-- Unsolved constraints in the smaller context. -/
  residual : Path ctx

/-- The interpretation of the unifications and residual constraints. -/
@[expose] def Solution.holds (s : Solution G) (g : G) : Prop :=
  s.tri.agrees g ∧ Holds (s.tri.project g) s.residual

/-- Fig. 10 raw interface. -/
abbrev Solver := (w : World) → Path w.ctx → Option (Solution w.ctx)

/-- No simplification. -/
@[expose] def residualOnly (p : Path G) : Solution G := ⟨G, .refl G, p⟩

/-- In the identity case only the input constraints remain to be checked. -/
@[simp] theorem residualOnly_holds (p : Path G) (g : G) :
    (residualOnly p).holds g ↔ Holds g p := by
  exact and_iff_right rfl

namespace Printed

/-- Fig. 10 read literally with both outer biconditionals. -/
@[expose] def Spec (solve : Solver) : Prop :=
  ∀ (w : World) (p : Path w.ctx),
    (∀ s, solve w p = some s ↔
      ((∀ g, Holds g w.pc → Holds g p) ↔ (∀ g, Holds g w.pc → s.holds g))) ∧
    (solve w p = none ↔ (∀ g, Holds g w.pc → ¬Holds g p))

/-- Identity plus the original residual always satisfies the right side of the first
biconditional. An inconsistent input also forces the answer to be none. -/
theorem impossible (solve : Solver) : ¬Spec solve := by
  intro h
  let w : World := ⟨Unit, []⟩
  let p : Path w.ctx := [.eq (.lit true) (.lit false)]
  obtain ⟨hs, hn⟩ := h w p
  have a := (hs (residualOnly p)).mpr (by simp only [residualOnly_holds])
  have b := hn.mpr (by intro g _ hp; cases (holds_one _ _).mp hp)
  rw [a] at b
  contradiction

/-- Equivalence of two entailment judgments alone does not give the pointwise
equivalence needed by a guard. Both constraints here are non-tautologies. -/
theorem entailment_insufficient :
    ∃ p q : Path Bool, ((∀ g, Holds g p) ↔ (∀ g, Holds g q)) ∧
      ¬(∀ g, Holds g p ↔ Holds g q) := by
  refine ⟨[.eq .var (.lit true)], [.eq .var (.lit false)], ?_⟩
  simp [Atom.holds, Term.eval, Bool.forall_bool]

end Printed

namespace Pointwise

/-- Result-indexed specification from the v3 artifact. The old path is assumed at
each valuation. The solver need not discover every contradiction. -/
@[expose] def Spec (solve : Solver) : Prop :=
  ∀ (w : World) (p : Path w.ctx),
    match solve w p with
    | none => ∀ g, Holds g w.pc → ¬Holds g p
    | some s => ∀ g, Holds g w.pc → (Holds g p ↔ s.holds g)

/-- Defer all constraints to the final proof, as in the artifact's null solver. -/
@[expose] def defer : Solver := fun _ p => some (residualOnly p)

/-- An inhabitant of the practical interface. -/
theorem defer_ok : Spec defer := by
  intro w p
  exact fun g _ => (residualOnly_holds p g).symm

/-- A non-identity answer for the equation x = t in context (G,x). -/
@[expose] def eliminate (t : Term G A) : Solution (G × A) := ⟨G, .drop t, []⟩

/-- The answer actually removes x while preserving exactly the satisfying valuations. -/
theorem eliminate_ok (t : Term G A) (g : G × A) :
    Holds g [.eq (.app Prod.snd .var) (Term.sub (.app Prod.fst .var) t)] ↔
      (eliminate t).holds g := by
  rcases g with ⟨x,y⟩
  simp [Atom.holds, Term.eval, eliminate, Solution.holds, Tri.agrees, Tri.project,
    Tri.build, eq_comm]

end Pointwise

/-- A solver answer transports the old path and appends its residual. -/
@[expose] def nextWorld (w : World) (s : Solution w.ctx) : World :=
  ⟨s.ctx, transport s.tri.build w.pc ++ s.residual⟩

/-- This accessibility witness needs no assumption about the solver. -/
@[expose] def advance (w : World) (s : Solution w.ctx) : Arrow w (nextWorld w s) :=
  ⟨s.tri.build, fun _ h => (holds_transport _ _ _).mp ((holds_append _ _ _).mp h).1⟩

/-- A successful answer converts any compatible old valuation into a new one. -/
@[expose] def descend (i : Val w) (s : Solution w.ctx) (h : s.holds i.val) :
    Val (nextWorld w s) :=
  ⟨s.tri.project i.val, (holds_append _ _ _).mpr
    ⟨(holds_transport _ _ _).mpr (h.1.symm ▸ i.property), h.2⟩⟩

/-- Projected valuations agree with the old valuation on every old term. -/
theorem advance_descend (i : Val w) (s : Solution w.ctx) (h : s.holds i.val) :
    (advance w s).pull (descend i s h) = i := Subtype.ext h.1

/-- Polarity combines the two guard and quantifier variants. -/
inductive Mode where
  | angelic
  | demonic

/-- A positive obligation uses conjunction, a hypothesis uses implication. -/
@[expose] def Mode.guard : Mode → Prop → Prop → Prop
  | .angelic => And
  | .demonic => fun p q => p → q

/-- Arbitrary choice is existential or universal. -/
@[expose] def Mode.choose : Mode → (A → Prop) → Prop
  | .angelic => Exists
  | .demonic => fun p => ∀ a, p a

/-- Fig. 9 symbolic propositions. The continuation of a solved guard has fewer
variables in scope. Debug information can contain any persistent payload. -/
inductive Tree : Type → Type 1 where
  | top {G : Type} : Tree G
  | bot {G : Type} : Tree G
  | conj {G : Type} (p q : Tree G) : Tree G
  | disj {G : Type} (p q : Tree G) : Tree G
  | quant {G : Type} (m : Mode) (A : Type) (p : Tree (G × A)) : Tree G
  | guard {G : Type} (m : Mode) (s : Solution G) (p : Tree s.ctx) : Tree G
  | debug {G : Type} (D : Type) (payload : Term G D) (p : Tree G) : Tree G

/-- Semantics, including quantification over the fresh coordinate only. -/
@[expose] def Tree.sat {G : Type} (g : G) : Tree G → Prop
  | .top => True
  | .bot => False
  | .conj p q => p.sat g ∧ q.sat g
  | .disj p q => p.sat g ∨ q.sat g
  | .quant m _ p => m.choose (fun a => p.sat (g, a))
  | .guard m s p => m.guard (s.holds g) (p.sat (s.tri.project g))
  | .debug _ _ p => p.sat g

/-- §3.6. Eliminate a triangular unifier under universal quantifiers, pushing the
intervening assumptions through the substitution. -/
theorem forall_unify (t : Tri G H) (p : Path G) (q : Tree H) :
    (∀ g, Holds g p → t.agrees g → q.sat (t.project g)) ↔
      (∀ h, Holds h (transport t.build p) → q.sat h) := by
  constructor
  · intro f h hp
    have hf := f _ ((holds_transport _ _ _).mp hp)
      (show t.agrees (t.build.eval h) by simp [Tri.agrees])
    simpa using hf
  · intro f g hp hg
    exact f _ ((holds_transport _ _ _).mpr (hg.symm ▸ hp))

/-- Dual simplification for angelic choices and assertions. -/
theorem exists_unify (t : Tri G H) (p : Path G) (q : Tree H) :
    (∃ g, Holds g p ∧ t.agrees g ∧ q.sat (t.project g)) ↔
      (∃ h, Holds h (transport t.build p) ∧ q.sat h) := by
  constructor
  · rintro ⟨g, hp, hg, hq⟩
    exact ⟨_, (holds_transport _ _ _).mpr (hg.symm ▸ hp), hq⟩
  · rintro ⟨h, hp, hq⟩
    exact ⟨_, (holds_transport _ _ _).mp hp, by simp [Tri.agrees], by simpa using hq⟩

/-- §3.6 distribution heuristic for spatial search. -/
theorem exists_distribute (p : Path G) (q r : Tree G) :
    (∃ g, Holds g p ∧ (q.sat g ∨ r.sat g)) ↔
      (∃ g, Holds g p ∧ q.sat g) ∨ (∃ g, Holds g p ∧ r.sat g) := by
  simp only [and_or_left, exists_or]

/-- The existential simplification needs a nonempty type, as noted in §3.6. -/
theorem exists_top (A : Type) : (∃ _ : A, True) ↔ Nonempty A :=
  ⟨fun ⟨a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨a, trivial⟩⟩

end Papers.katamaran
