module

/- Jaffar, Maghareh, Godboley and Ha, arXiv:2012.00556v1, §5.1, Fig. 7.
Independent formalization of the persistent accumulator reading.
Original Lean code MIT OR Apache-2.0. -/
public import Papers.tracerx_fase_2020.Report.Abduction

@[expose] public section
namespace Papers.tracerx_fase_2020.Report.Printed

variable {A : Type}

/-- Figure 7 initializes neither conjunction inside the loop. Here both
begin at true and survive successive passes. -/
structure Acc (A : Type) where
  /-- Variables encountered so far, with idempotent insertion. -/
  seen : List Nat
  /-- Conjuncts touching seen variables at their scan position. -/
  near : List A
  /-- Conjuncts disjoint at their scan position. -/
  far : List A
  deriving DecidableEq

/-- A single left-to-right pass updates variables immediately. -/
def pass (L : Logic A) (p : List A) (acc : Acc A) : Acc A :=
  p.foldl (fun z a =>
    let vs := L.vars a
    if vs.any (z.seen.contains ·) then
      { z with seen := vs.foldl (fun xs v => if xs.contains v then xs else v :: xs) z.seen
               near := z.near ++ [a] }
    else { z with far := z.far ++ [a] }) acc

/-- A successful run must see the printed fixpoint test succeed.
Exhaustion returns no partition, never an approximate answer. -/
def loop (L : Logic A) (p : List A) (acc : Acc A) : Nat → Option (Acc A)
  | 0 => none
  | n+1 =>
    let next := pass L p acc
    if next.seen == acc.seen then some next else loop L p next n

/-- Run the two separation calls with the persistent accumulators. -/
def abduce (L : Logic A) (p e post : List A) (fuel : Nat) : Option (List A) := do
  let pre ← loop L (core L (p ++ e) post) ⟨e.flatMap L.vars, [], []⟩ fuel
  let out ← loop L post ⟨(pre.near ++ e).flatMap L.vars, [], []⟩ fuel
  return if L.entails [] out.near then out.far else pre.near ++ out.far

open Counterexample Counterexample.Atom

/-- The y constraint moves to the near side on pass two but stays in
the far accumulator as well. The prose partition discards that stale copy. -/
theorem stale_far :
    loop logic [y, eq] ⟨[0], [], []⟩ 2 = some ⟨[1, 0], [eq, y, eq], [y]⟩ ∧
    separate logic [y, eq] [0] = ([y, eq], []) := by decide

/-- Even with persistent accumulators and both loops reaching a fixpoint,
the output and guard together fail to entail the postcondition. -/
theorem printed54_fails :
    Implies (holds eval [y, x]) (holds eval [eq]) ∧
    holds eval [y, x] (true, true) ∧
    abduce logic [y] [x] [eq] 2 = some [x] ∧
    holds eval [x, x] (true, false) ∧ ¬ holds eval [eq] (true, false) := by
  exact ⟨theorem54_fails.1, theorem54_fails.2.1, by decide,
    by simp [holds, eval], by simp [holds, eval]⟩

end Papers.tracerx_fase_2020.Report.Printed
