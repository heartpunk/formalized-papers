module

public import Papers.jones_optimal_partial_evaluation.TypedSyntax
public import Papers.jones_optimal_partial_evaluation.Numerals
public import Papers.jones_optimal_partial_evaluation.Church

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

namespace Experiment
open Term

/-- Run exactly n normal-order contractions and require normality at the endpoint. -/
def normalAt (e : Term) : Nat → Option {t // NF Beta e t}
  | 0 => match Numerals.search e with
    | .stop h => some ⟨e, .refl _, h⟩
    | .more _ _ => none
  | n+1 => match Numerals.search e with
    | .stop _ => none
    | .more t h => (normalAt t n).map fun y => ⟨y.val, .cons h y.property.1, y.property.2⟩

/-- Definition 7.1. -/
def timeNO (e : Typed.Tm) (n : Nat) := (normalAt (Typed.te e) n).isSome = true

/-- Environments refer to stable heap addresses. -/
abbrev Addresses := List Nat

/-- Only a value, never the normal form of a closure, is saved. Even numbers are levels.
Odd numbers denote free variables. -/
inductive Val where
  | closure : Addresses → Term → Val
  | neutral : Nat → Term → Val

/-- A delayed argument or a shared result. -/
inductive Cell where
  | pending : Addresses → Term → Cell
  | ready : Val → Cell

/-- Increasing addresses, with cells updated in place on first demand. -/
abbrev Heap := List Cell

/-- Convert levels back to de Bruijn indices after readback. -/
@[expose] def indices (depth : Nat) : Term → Term
  | .var i => .var (if i % 2 = 0 then depth - (i/2+1) else depth + i/2)
  | .lam b => .lam (indices (depth+1) b)
  | .app f x => .app (indices depth f) (indices depth x)

/-- Reindex binders internal to cached neutral arguments when sharing across depths.
Outer variables retain their levels. Free variables keep their odd labels. -/
@[expose] def rebase (src dst : Nat) : Term → Term
  | .var i => .var (if i % 2 = 0 ∧ src ≤ i/2 then 2*(dst + (i/2-src)) else i)
  | .lam t => .lam (rebase src dst t)
  | .app f x => .app (rebase src dst f) (rebase src dst x)

mutual
/-- Evaluate to a value. The recursion index bounds the derivation height only. -/
def evaluate : Nat → Nat → Addresses → Term → Heap → Option (Val × Heap × Nat)
  | 0, _, _, _, _ => none
  | k+1, depth, env, .var i, h => do
    match env[i]? with
    | none => return (.neutral depth (.var (2*(i - env.length)+1)), h, 0)
    | some j =>
      match ← h[j]? with
      | .ready (.neutral d t) => return (.neutral depth (rebase d depth t), h, 0)
      | .ready v => return (v, h, 0)
      | .pending saved t =>
        let (v, h', c) ← evaluate k depth saved t h
        return (v, h'.set j (.ready v), c)
  | _+1, _, env, .lam b, h => some (.closure env b, h, 0)
  | k+1, depth, env, .app f x, h => do
    let (v, h₁, c) ← evaluate k depth env f h
    match v with
    | .closure saved b =>
      let (w, h₂, d) ← evaluate k depth (h₁.length :: saved) b (h₁ ++ [.pending env x])
      return (w, h₂, c+1+d)
    | .neutral _ t =>
      let (w, h₂, d) ← evaluate k depth env x h₁
      let (a, h₃, r) ← reify k depth w h₂
      return (.neutral depth (.app t a), h₃, c+d+r)

/-- Normalize a value by reducing beneath lambdas, without caching that normal form. -/
def reify : Nat → Nat → Val → Heap → Option (Term × Heap × Nat)
  | 0, _, _, _ => none
  | _+1, d, .neutral n t, h => some (rebase n d t, h, 0)
  | k+1, d, .closure env b, h => do
    let h' := h ++ [.ready (.neutral (d+1) (.var (2*d)))]
    let (w, h₁, c) ← evaluate k (d+1) (h.length :: env) b h'
    let (a, h₂, r) ← reify k (d+1) w h₁
    return (.lam a, h₂, c+r)
end

/-- Count beta steps through evaluation and readback of an erased term. -/
def memoRun (k : Nat) (e : Term) : Option (Term × Nat) := do
  let (v, h, c) ← evaluate k 0 [] e []
  let (t, _, r) ← reify k 0 v h
  return (indices 0 t, c+r)

/-- Definition 7.2 quantifies over all finite runs. -/
def timeMNO (e : Typed.Tm) (n : Nat) :=
  ∃ k t, memoRun k (Typed.te e) = some (t, n)

/-- When the same suspended identity is demanded twice its evaluation is shared. -/
@[expose] def shared := app (.lam (.app (.var 0) (.var 0))) (.app Church.ident Church.ident)

theorem shared_memo : (memoRun 16 shared).map Prod.snd = some 3 := by
  decide +kernel

theorem shared_normal : (normalAt shared 4).isSome = true := by
  decide +kernel

end Experiment

end Papers.jones_optimal_partial_evaluation
