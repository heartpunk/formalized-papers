module

public import Papers.jones_optimal_partial_evaluation.Parallel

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

/-- Modes for all indices, including free variables. -/
abbrev Env := Nat → Mode

/-- Extend the mode environment by a single binder. -/
@[expose] def push (m : Mode) (g : Env) : Env
  | 0 => m
  | i+1 => g i

/-- Scope correctness alone allows contraction and weakening for both kinds of binder. -/
inductive Agrees : Env → A → Prop where
  | var {g : Env} {m i} : g i = m → Agrees g (.var m i)
  | lam {g m b} : Agrees (push m g) b → Agrees g (.lam m b)
  | app {g f x} : Agrees g f → Agrees g x → Agrees g (.app f x)

/-- Figure 6 syntax. An occurrence cannot choose a mode different from its binder. -/
structure Expr (g : Env) where
  /-- Underlying annotated tree. -/
  raw : A
  valid : Agrees g raw

variable {g d : Env} {a b x : A} {m : Mode}

theorem Agrees.weaken (h : Agrees g a) (k : Nat)
    (env : ∀ i, d (if i < k then i else i+1) = g i) : Agrees d (lift k a) := by
  induction h generalizing d k with
  | var e => exact .var ((env _).trans e)
  | app _ _ ih jh => exact .app (ih k env) (jh k env)
  | lam _ ih =>
    refine .lam (ih (k+1) ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      specialize env i
      split at env <;> simp [push, *, Nat.succ_lt_succ_iff]

theorem Agrees.substitute (h : Agrees g a) (hx : Agrees d x) (k : Nat)
    (env : ∀ i, i ≠ k → d (if i < k then i else i-1) = g i) :
    Agrees d (plug k x a) := by
  induction h generalizing d x k with
  | @var g m i e =>
    simp only [plug]
    split
    · rename_i lt
      exact .var ((by simpa [lt] using env i (Nat.ne_of_lt lt) : d i = g i).trans e)
    · rename_i ge
      split
      · exact hx
      · rename_i ne
        exact .var ((by simpa [ge] using env i ne : d (i-1) = g i).trans e)
  | app _ _ ih jh => exact .app (ih hx k env) (jh hx k env)
  | lam _ ih =>
    refine .lam (ih (hx.weaken 0 (fun _ => rfl)) (k+1) ?_)
    intro i ne
    cases i with
    | zero => rfl
    | succ i =>
      have e := env i (by omega)
      cases i with
      | zero => simp [push, show 0 < k by omega] at e ⊢; exact e
      | succ i => split at e <;> simp [push, *, Nat.succ_lt_succ_iff] <;> exact e

theorem Agrees.beta (h : Agrees g (A.app (A.lam m a) x)) : Agrees g (plug 0 x a) := by
  cases h with
  | app f hx => cases f with
    | lam ha =>
      apply ha.substitute hx
      intro i ne
      cases i with
      | zero => contradiction
      | succ => rfl

theorem SSR.agrees (s : SSR a b) (h : Agrees g a) : Agrees g b := by
  induction s generalizing g with
  | value | affine | variableArg => exact h.beta
  | left _ ih => cases h with
    | app f x => exact .app (ih f) x
  | right _ ih => cases h with
    | app f x => exact .app f (ih x)
  | under _ ih => cases h with
    | lam e => exact .lam (ih e)

theorem Red.agrees (s : Red a b) (h : Agrees g a) : Agrees g b := by
  induction s with
  | refl => exact h
  | cons s _ ih => exact ih (s.agrees h)

/-- Contract a redex without asking for scope evidence about the result. -/
@[expose] def Expr.contract (body : Expr (push m g)) (arg : Expr g) : Expr g :=
  ⟨plug 0 arg.raw body.raw, Agrees.beta (.app (.lam body.valid) arg.valid)⟩

/-- The endpoint of any raw parallel step from a scoped term is scoped. -/
def Expr.parallel (e : Expr g) (h : Par e.raw b) : Expr g :=
  ⟨b, h.serial.agrees e.valid⟩

end Affine

end Papers.jones_optimal_partial_evaluation
