module

public import Papers.jones_optimal_partial_evaluation.Syntax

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

theorem lift_lift (a : A) {i j : Nat} (h : i ≤ j) :
    lift (j+1) (lift i a) = lift i (lift j a) := by
  induction a generalizing i j with
  | var =>
    simp only [lift]
    congr 1
    repeat' first | rfl | omega | simp only [lift, plug] | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [lift, ih h, jh h]
  | lam _ _ ih => simp only [lift, ih (Nat.succ_le_succ h)]

theorem cancel (a x : A) (i : Nat) : plug i x (lift i a) = a := by
  induction a generalizing i x with
  | var =>
    simp only [lift, plug]
    repeat' first | rfl | omega | simp only [lift, plug] | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [lift, plug, ih, jh]
  | lam _ _ ih => simp only [lift, plug, ih]

theorem lift_plug (a x : A) {i j : Nat} (h : i ≤ j) :
    lift j (plug i x a) = plug i (lift j x) (lift (j+1) a) := by
  induction a generalizing i j x with
  | var =>
    simp only [lift, plug]
    repeat' first | rfl | omega | simp only [lift] | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [lift, plug, ih _ h, jh _ h]
  | lam _ _ ih => simp only [lift, plug, ih _ (Nat.succ_le_succ h), lift_lift x (Nat.zero_le j)]

theorem plug_lift (a x : A) {i j : Nat} (h : i ≤ j) :
    plug (j+1) (lift i x) (lift i a) = lift i (plug j x a) := by
  induction a generalizing i j x with
  | var =>
    simp only [lift, plug]
    repeat' first | rfl | omega | simp only [lift] | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [lift, plug, ih _ h, jh _ h]
  | lam _ _ ih =>
    simp only [lift, plug, ← lift_lift x (Nat.zero_le i), ih _ (Nat.succ_le_succ h)]

theorem plug_plug (a x y : A) {i j : Nat} (h : i ≤ j) :
    plug j x (plug i y a) = plug i (plug j x y) (plug (j+1) (lift i x) a) := by
  induction a generalizing i j x y with
  | var =>
    simp only [plug]
    repeat' first | rfl | omega | simp only [plug, cancel] | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [plug, ih _ _ h, jh _ _ h]
  | lam _ _ ih =>
    simp only [plug, ih _ _ (Nat.succ_le_succ h), plug_lift y x (Nat.zero_le j),
      lift_lift x (Nat.zero_le i)]


open A Mode

variable {a b x y : A} {g : Env}

theorem Par.lifted (h : Par a b) (k : Nat) : Par (lift k a) (lift k b) := by
  induction h generalizing k with
  | refl => exact .refl _
  | under _ ih => exact .under (ih _)
  | both _ _ ih jh => exact .both (ih k) (jh k)
  | value _ _ ih jh =>
    rw [lift_plug _ _ (Nat.zero_le k)]
    exact .value (ih _) (jh k)
  | variableArg _ _ ih =>
    rw [lift_plug _ _ (Nat.zero_le k)]
    exact .variableArg _ (ih _)
  | affine _ _ ih jh =>
    rw [lift_plug _ _ (Nat.zero_le k)]
    exact .affine (ih _) (jh _)

/-- Literal A.6 retains the same outer tree on both sides. -/
theorem Par.replace (h : Par x y) (a : A) (k : Nat) :
    Par (plug k x a) (plug k y a) := by
  induction a generalizing k x y with
  | var =>
    simp only [plug]
    split <;> try split
    all_goals first | exact .refl _ | exact h
  | lam _ _ ih => exact .under (ih (h.lifted 0) _)
  | app _ _ ih jh => exact .both (ih h k) (jh h k)

/-- Arguments admitted by the three root contraction rules. -/
inductive Arg : Mode → A → Prop where
  | affine (t) : Arg one t
  | ordinary (i) : Arg many (var many i)
  | value (m t) : Arg many (lam m t)

theorem Arg.weaken {m} (h : Arg m x) : Arg m (lift 0 x) := by
  cases h with
  | affine => exact .affine _
  | ordinary => exact .ordinary _
  | value => exact .value _ _

theorem Par.root {m} (h : Par a b) (r : Par x y) (ok : Arg m x) :
    Par (app (lam m a) x) (plug 0 y b) := by
  cases ok with
  | affine => exact .affine h r
  | ordinary => cases r; exact .variableArg _ h
  | value => exact .value h r

/-- A.4, A.5 and the primed right side used in the proof of A.6. -/
theorem Par.subst (h : Par a b) (r : Par x y) (k : Nat)
    (ha : Agrees g a) (ok : Arg (g k) x) : Par (plug k x a) (plug k y b) := by
  induction h generalizing g k x y with
  | refl => exact r.replace _ _
  | under _ ih =>
    cases ha with
    | lam e => exact .under (ih (r.lifted 0) (k+1) e ok.weaken)
  | both _ _ ih jh =>
    cases ha with
    | app f z => exact .both (ih r k f ok) (jh r k z ok)
  | value _ _ ih jh =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    cases ha with
    | app f z => cases f with
      | lam e => exact .value (ih (r.lifted 0) (k+1) e ok.weaken) (jh r k z ok)
  | affine _ _ ih jh =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    cases ha with
    | app f z => cases f with
      | lam e => exact .affine (ih (r.lifted 0) (k+1) e ok.weaken) (jh r k z ok)
  | variableArg i _ ih =>
    rw [plug_plug _ _ _ (Nat.zero_le k)]
    cases ha with
    | app f z => cases f with
      | lam e =>
        apply Par.root (ih (r.lifted 0) (k+1) e ok.weaken) (r.replace _ k)
        cases z with
        | var eq =>
          simp only [plug]
          split
          · exact .ordinary _
          · split
            · subst i; rw [eq] at ok; exact ok
            · exact .ordinary _

end Affine

end Papers.jones_optimal_partial_evaluation
