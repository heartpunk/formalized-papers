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

public import Papers.katamaran.SolverBridge

/-! # The user solver in the linked-list example
v3 test/LinkedList.v:370–372,614–699. Retain precisely the outer constructors
inspected by one pass. Opaque terms can include variables or arbitrary applications.
-/

public section

namespace Papers.katamaran.ListSolver

variable {G : Type}

/-- A list argument before erasing its visible outer constructor to a function. -/
inductive Spine (G : Type) where
  | nil
  | cons (x : Term G Int) (xs : Term G (List Int))
  | other (xs : Term G (List Int))

/-- The integer patterns in the length rule. -/
inductive Count (G : Type) where
  | zero
  | succ (i : Term G Int)
  | other (i : Term G Int)

/-- Compile a list argument to ordinary Fig. 5 syntax. -/
@[expose] def Spine.term : Spine G → Term G (List Int)
  | .nil => .lit []
  | .cons x xs => .app (fun p => p.1 :: p.2) (.pair x xs)
  | .other xs => xs

/-- Compile an integer argument, keeping the order of addition. -/
@[expose] def Count.term : Count G → Term G Int
  | .zero => .lit 0
  | .succ i => .app (1 + ·) i
  | .other i => i

/-- The three pure predicate symbols with their typed arguments. -/
inductive Query (G : Type) where
  | length (xs : Spine G) (i : Count G)
  | reverse (xs : Spine G) (ys : Term G (List Int))
  | loop (xs ys : Spine G) (zs : Term G (List Int))

/-- Interpret the predicates in the same constraint language as the executor. -/
@[expose] def atom : Query G → Atom G
  | .length xs i => .pred (fun p : List Int × Int => (p.1.length : Int) = p.2)
      (.pair xs.term i.term)
  | .reverse xs ys => .pred (fun p : List Int × List Int => p.2 = p.1.reverse)
      (.pair xs.term ys)
  | .loop xs ys zs => .pred (fun p : List Int × List Int × List Int =>
      p.2.2 = p.1.reverseAux p.2.1) (.pair xs.term (.pair ys.term zs))

/-- A single pass. The empty accumulator rule precedes the cons rule. -/
@[expose] def reduce : Query G → Path G
  | .length (.cons _ xs) (.succ i) => [atom (.length (.other xs) (.other i))]
  | .length .nil .zero => []
  | .loop .nil ys zs => [.eq ys.term zs]
  | .loop xs .nil zs => [atom (.reverse xs zs)]
  | .loop (.cons x xs) ys zs => [atom (.loop (.other xs) (.cons x ys.term) zs)]
  | q => [atom q]

theorem correct (q : Query G) (g : G) : (atom q).holds g ↔ Holds g (reduce q) := by
  cases q with
  | length xs i =>
    cases xs <;> cases i
    · exact iff_of_true rfl (holds_nil _)
    · exact (holds_one _ _).symm
    · exact (holds_one _ _).symm
    · exact (holds_one _ _).symm
    · rename_i x xs n
      refine Iff.trans ?_ (holds_one g (atom (.length (.other xs) (.other n)))).symm
      change (((x.eval g :: xs.eval g).length : Nat) : Int) = 1 + n.eval g ↔
        ((xs.eval g).length : Int) = n.eval g
      rw [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_comm _ 1]
      exact ⟨Int.add_left_cancel, fun e => congrArg (1 + ·) e⟩
    all_goals exact (holds_one _ _).symm
  | reverse => exact (holds_one _ _).symm
  | loop xs ys zs =>
    cases xs with
    | nil => exact eq_comm.trans (holds_one g (.eq ys.term zs)).symm
    | cons x xs =>
      cases ys with
      | nil => exact (holds_one g (atom (.reverse (.cons x xs) zs))).symm
      | cons a b =>
        exact (holds_one g (atom (.loop (.other xs) (.cons x (Spine.cons a b).term) zs))).symm
      | other ys => exact (holds_one g (atom (.loop (.other xs) (.cons x ys) zs))).symm
    | other xs =>
      cases ys with
      | nil => exact (holds_one g (atom (.reverse (.other xs) zs))).symm
      | _ => exact (holds_one _ _).symm

/-- Feed a list of pure calls to the user stage without reordering residuals. -/
@[expose] def residual (qs : List (Query G)) : Solution G :=
  residualOnly (qs.flatMap reduce)

theorem residual_iff (qs : List (Query G)) (g : G) :
    (residual qs).holds g ↔ Holds g (qs.map atom) := by
  unfold residual
  rw [residualOnly_holds]
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, holds_append, ih, ← correct, List.map_cons]
    exact ((holds_append g [atom q] (qs.map atom)).trans
      (and_congr_left' (holds_one g (atom q)))).symm

theorem length_step (x : Int) (xs : List Int) (i : Int) (a : (xs.length : Int) = i) :
    ((x :: xs).length : Int) = 1 + i :=
  (correct (.length (.cons (.lit x) (.lit xs)) (.succ (.lit i))) ()).mpr
    ((holds_one _ _).mpr a)

theorem loop_step (x : Int) (xs ys zs : List Int)
    (a : zs = xs.reverse ++ x :: ys) : zs = (x :: xs).reverse ++ ys := by
  have h : zs = xs.reverseAux (x :: ys) := by simpa [List.reverseAux_eq] using a
  have out := (correct (.loop (.cons (.lit x) (.lit xs)) (.other (.lit ys)) (.lit zs)) ()).mpr
    ((holds_one _ _).mpr h)
  change zs = (x :: xs).reverseAux ys at out
  rwa [List.reverseAux_eq] at out

end Papers.katamaran.ListSolver
