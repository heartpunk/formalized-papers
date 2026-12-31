module

/- Jaffar, Maghareh, Godboley and Ha, TracerX: Dynamic Symbolic Execution
with Interpolation, arXiv:2012.00556v1, §§4–5. Independent mathematical
formalization. Original Lean code MIT OR Apache-2.0. -/

public import Papers.tracerx_fase_2020.Report.Abduction

@[expose] public section
namespace Papers.tracerx_fase_2020.Report

variable {A : Type}

/-- Figure 6. An assignment carries its substitution on atoms.
An assumption carries both polarities to keep negation in the atom language. -/
inductive Edge (A : Type)
  | skip
  | assign (subst : A → A)
  | assume (guard opposite : A)

/-- The infeasibility result is distinct from a successful formula and an error. -/
inductive Answer (A : Type)
  | infeasible
  | error
  | summary (q : List A)
  deriving DecidableEq

/-- Figure 6 in isolation, including rule 3b (not reached from Figure 5).
The assignment and skip cases preserve false. -/
def backProp (L : Logic A) (ctx : List A) (edge : Edge A) (out : Answer A) : Answer A :=
  match edge, out with
  | .assign f, .summary q => .summary (q.map f)
  | .assume _ neg, .infeasible => .summary [neg]
  | .assume e _, .summary q =>
    .summary (if L.entails ctx [e] then q ++ [e] else abduce L ctx [e] q)
  | _, result => result

/-- Finite ordered symbolic execution tree. Inputs already contain their
symbolic stores and program points. Leaf safety is the target in that store. -/
inductive SET (A : Type)
  | leaf (pc : Nat) (ctx target : List A)
  | step (pc : Nat) (ctx : List A) (edge : Edge A) (child : SET A)
  | fork (pc : Nat) (ctx : List A) (l : Edge A) (left : SET A) (r : Edge A) (right : SET A)

/-- Completed summaries indexed by program point, newest first. -/
abbrev Table (A : Type) := List (Nat × List A)

/-- Cache successful summaries in DFS completion order. -/
def visit (L : Logic A) (unsat : List A → Bool) (pc : Nat) (ctx : List A)
    (tab : Table A) (work : Unit → Answer A × Table A) : Answer A × Table A :=
  if unsat ctx then (.infeasible, tab)
  else match tab.find? (fun item => item.1 == pc && L.entails ctx item.2) with
    | some (_, q) => (.summary q, tab)
    | none =>
      match work () with
      | (.summary q, next) => (.summary q, (pc,q) :: next)
      | other => other

/-- Figure 5 as printed. Both false and error short-circuit the parent. -/
def dsei (L : Logic A) (unsat : List A → Bool) : SET A → Table A → Answer A × Table A
  | .leaf pc ctx target, tab => visit L unsat pc ctx tab fun _ =>
    (if L.entails ctx target then .summary target else .error, tab)
  | .step pc ctx edge child, tab => visit L unsat pc ctx tab fun _ =>
    match dsei L unsat child tab with
    | (.summary q, next) => (backProp L ctx edge (.summary q), next)
    | other => other
  | .fork pc ctx l left r right, tab => visit L unsat pc ctx tab fun _ =>
    match dsei L unsat left tab with
    | (.summary q, next) =>
      match dsei L unsat right next with
      | (.summary w, last) =>
        match backProp L ctx l (.summary q), backProp L ctx r (.summary w) with
        | .summary a, .summary b => (.summary (a ++ b), last)
        | _, _ => (.error, last)
      | other => other
    | other => other

namespace Counterexample


/-- Positive and negative tests of one Boolean variable. -/
inductive Guard where | pos | neg deriving DecidableEq

/-- Executable guard semantics. -/
def accepts (a : Guard) (s : Bool) : Bool := match a with
  | .pos => s
  | .neg => !s

/-- A valuation satisfies all assumptions on the branch. -/
def feasible (p : List Guard) (s : Bool) := p.all (fun a => accepts a s)

/-- Exact unsatisfiability check by enumeration. -/
def impossible (p : List Guard) := !([true,false].any (feasible p))

/-- Guard logic with a single variable and all its valuations. -/
def guards : Logic Guard where
  vars _ := [0]
  entails p q := [true,false].all (fun s => !feasible p s || feasible q s)

open Guard

/-- At the root x is false. The first child assumes x and is impossible.
The second assumes ¬x and fails the assertion x. -/
theorem false_masks_error :
    let left : SET Guard := .leaf 1 [neg,pos] [pos]
    let right : SET Guard := .leaf 1 [neg,neg] [pos]
    feasible [neg,neg] false = true ∧ accepts pos false = false ∧
    (dsei guards impossible right []).1 = .error ∧
    backProp guards [neg] (.assume pos neg) .infeasible = .summary [neg] ∧
    (dsei guards impossible
      (.fork 0 [neg] (.assume pos neg) left (.assume neg pos) right) []).1 = .infeasible := by
  decide

end Counterexample
end Papers.tracerx_fase_2020.Report
