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

public section

namespace Papers.katamaran

/-!
§§2.3, 3.1–3.3. Contexts denote iterated products. An input stands for the simultaneous
tuple of variables. Projections, constructors and primitive operations are function symbols
with fixed interpretations. Substitution traverses syntax and never runs a solver.
-/

variable {G H J A B : Type}

/-- Fig. 5, typed terms. The two arguments of an infix operator are paired. -/
inductive Term : Type → Type → Type 1 where
  | last {G A : Type} : Term (G × A) A
  | var {G : Type} : Term G G
  | lit {G A : Type} (x : A) : Term G A
  | app {G A B : Type} (f : A → B) (x : Term G A) : Term G B
  | pair {G A B : Type} (x : Term G A) (y : Term G B) : Term G (A × B)

/-- Interpret a term in a valuation. -/
@[expose] def Term.eval {G : Type} (g : G) {A : Type} : Term G A → A
  | .last => g.2
  | .var => g
  | .lit a => a
  | .app f x => f (x.eval g)
  | .pair x y => (x.eval g, y.eval g)

/-- Keep the newest variable inspectable through identity substitutions. -/
@[expose] def Term.projectLast : {H : Type} → Term H (G × A) → Term H A
  | _, .var => .last
  | _, s => .app Prod.snd s

@[simp] theorem Term.eval_projectLast (s : Term H (G × A)) (h : H) :
    s.projectLast.eval h = (s.eval h).2 := by
  fun_cases Term.projectLast s
  · rfl
  · rw [Term.projectLast] <;> first | rfl | assumption

/-- A substitution from G into H is a G-shaped term in context H. -/
@[expose] def Term.sub {G : Type} (s : Term H G) {A : Type} : Term G A → Term H A
  | .last => s.projectLast
  | .var => s
  | .lit a => .lit a
  | .app f x => .app f (Term.sub s x)
  | .pair x y => .pair (Term.sub s x) (Term.sub s y)

/-- Substitution commutes with interpretation, including non-linear patterns. -/
@[simp] theorem Term.eval_sub (s : Term H G) (h : H) (x : Term G A) :
    (Term.sub s x).eval h = x.eval (s.eval h) := by
  induction x <;> simp_all [Term.sub, Term.eval]

/-- Fig. 9, atomic formulas. Each user predicate has an explicit interpretation. -/
inductive Atom (G : Type) : Type 1 where
  | flag (x : Term G Bool) (b : Bool)
  | pred {A : Type} (p : A → Prop) (x : Term G A)
  | eq {A : Type} (x y : Term G A)

/-- Interpret a single constraint. -/
@[expose] def Atom.holds (g : G) : Atom G → Prop
  | .flag x b => x.eval g = b
  | .pred p x => p (x.eval g)
  | .eq x y => x.eval g = y.eval g

/-- Act on both terms of an equation and on predicate arguments. -/
@[expose] def Atom.sub (s : Term H G) : Atom G → Atom H
  | .flag x b => .flag (Term.sub s x) b
  | .pred p x => .pred p (Term.sub s x)
  | .eq x y => .eq (Term.sub s x) (Term.sub s y)

/-- Formula satisfaction is stable under transport along a substitution. -/
@[simp] theorem Atom.holds_sub (s : Term H G) (h : H) (a : Atom G) :
    (a.sub s).holds h ↔ a.holds (s.eval h) := by
  cases a <;> simp [Atom.sub, Atom.holds]

/-- Conjunctions are lists, including the empty path constraint. -/
abbrev Path (G : Type) := List (Atom G)

/-- Satisfaction of every member of a path constraint. -/
@[expose] def Holds (g : G) (p : Path G) : Prop := ∀ a ∈ p, a.holds g

/-- Push a constraint sequence through a substitution. -/
@[expose] def transport (s : Term H G) (p : Path G) : Path H := p.map (Atom.sub s)

/-- Path transport agrees with pulling valuations back. -/
@[simp] theorem holds_transport (s : Term H G) (h : H) (p : Path G) :
    Holds h (transport s p) ↔ Holds (s.eval h) p := by
  simp [Holds, transport]

/-- The empty path is always feasible at a supplied valuation. -/
@[simp] theorem holds_nil (g : G) : Holds g [] := by simp [Holds]

/-- Combining the previous path with residual constraints. -/
@[simp] theorem holds_append (g : G) (p q : Path G) :
    Holds g (p ++ q) ↔ Holds g p ∧ Holds g q := by
  simp [Holds, or_imp, forall_and]

/-- A singleton path is a single assumption or assertion. -/
@[simp] theorem holds_one (g : G) (a : Atom G) : Holds g [a] ↔ a.holds g := by
  simp [Holds]

/-- Fig. 11. The context index makes the free-variable side condition structural. -/
structure World where
  /-- Logical variables in scope. -/
  ctx : Type
  /-- Current conjunction of path constraints. -/
  pc : Path ctx

/-- §5 world valuations. -/
abbrev Val (w : World) := {g : w.ctx // Holds g w.pc}

/-- Proof-relevant accessibility. The target path entails the substituted source path. -/
structure Arrow (w u : World) where
  /-- Substitution witnessing accessibility. -/
  «sub» : Term u.ctx w.ctx
  /-- The new path implies the substituted old one. -/
  valid : ∀ x, Holds x u.pc → Holds («sub».eval x) w.pc

variable {w u v : World}

/-- Accessibility by the identity substitution. -/
@[expose] def Arrow.id (w : World) : Arrow w w := ⟨.var, fun _ h => h⟩

/-- Compose substitutions and use transitivity of entailment. -/
@[expose] def Arrow.then (a : Arrow w u) (b : Arrow u v) : Arrow w v where
  sub := Term.sub b.sub a.sub
  valid x h := by rw [Term.eval_sub]; exact a.valid _ (b.valid x h)

/-- Pull back valuations across a change of world. -/
@[expose] def Arrow.pull (a : Arrow w u) (j : Val u) : Val w :=
  ⟨a.sub.eval j.val, a.valid _ j.property⟩

/-- Compatibility of valuations composes. -/
theorem Arrow.compat (a : Arrow w u) (b : Arrow u v) {i : Val w} {j : Val u} {k : Val v}
    (h₁ : a.pull j = i) (h₂ : b.pull k = j) : (a.then b).pull k = i := by
  subst i j
  apply Subtype.ext
  exact Term.eval_sub b.sub k.val a.sub

/-- Fig. 11 modal families. -/
abbrev Family := World → Type 1

/-- A value available at every accessible world. -/
abbrev Box (X : Family) (w : World) := ∀ {u}, Arrow w u → X u

variable {X Y : Family}

/-- The T combinator specializes to the current world. -/
@[expose] def unbox (x : Box X w) : X w := x (Arrow.id w)

/-- The 4 combinator persists a box along an accessibility witness. -/
@[expose] def four (x : Box X w) (a : Arrow w u) : Box X u :=
  fun b => x (a.then b)

/-- The K combinator applies a boxed function inside a box. -/
@[expose] def boxApp (f : Box (fun v => X v → Y v) w) (x : Box X w) : Box Y w :=
  fun a => f a (x a)

/-- Symbolic values of type A. -/
abbrev Sym (A : Type) (w : World) := Term w.ctx A

/-- Persistence for terms. -/
@[expose] def persist (x : Sym A w) (a : Arrow w u) : Sym A u := Term.sub a.sub x

/-- First-order values agree at compatible valuations (Fig. 19). -/
theorem eval_persist {i : Val w} (a : Arrow w u) (j : Val u)
    (e : a.pull j = i) (x : Sym A w) : (persist x a).eval j.val = x.eval i.val := by
  subst i
  exact Term.eval_sub a.sub _ x

/-- Extend a world by a fresh typed variable. -/
@[expose] def fresh (w : World) (A : Type) : World :=
  ⟨w.ctx × A, transport (.app Prod.fst .var) w.pc⟩

/-- Weakening drops the newly introduced coordinate. -/
@[expose] def weaken (w : World) (A : Type) : Arrow w (fresh w A) :=
  ⟨.app Prod.fst .var, fun _ h => (holds_transport _ _ _).mp h⟩

/-- Fresh term, at the innermost end of the telescope. -/
@[expose] def newest (w : World) (A : Type) : Sym A (fresh w A) := .last

/-- Extend any admissible valuation with any value. -/
@[expose] def extend (i : Val w) (x : A) : Val (fresh w A) :=
  ⟨(i.val, x), (holds_transport _ _ _).mpr i.property⟩

end Papers.katamaran
