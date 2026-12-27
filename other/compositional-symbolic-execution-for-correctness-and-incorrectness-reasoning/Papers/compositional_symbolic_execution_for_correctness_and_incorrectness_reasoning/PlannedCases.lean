module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Planner

@[expose] public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Planner

open PlanSearch

/-- Source-level list equalities are expanded before planning. -/
inductive Clause where
  | single (a : Atom)
  | lists (lhs rhs : List Expr)

/-- MP.hs splits top-level list equalities, rejecting mismatched lengths. -/
def expand : Clause → Except Error (List Atom)
  | .single a => .ok [a]
  | .lists l r =>
    if l.length = r.length then
      .ok (l.zipWith (fun a b => .test (.equal a b)) r)
    else .error .unequalLengths

/-- Preprocess all clauses without interchanging separate conjuncts. -/
def preprocess (src : List Clause) : Except Error (List Atom) :=
  (src.mapM expand).map List.flatten

/-- Preprocessing errors, unschedulable inputs, conflicting bindings, and
run-time rejection retain distinct results. -/
def consume (r : Rules) (m : Mode) (c : Cursor) (src : List Clause) :=
  (preprocess src).bind (execute r m c)

/-- Specification planning uses the logical parameters initially. Post plans
also have all precondition names available. -/
def planSpec (r : Rules) (args : List Nat) (pre : List Clause) (posts : List (List Clause)) :
    Except Error (List Instr × List (List Instr)) := do
  let xs ← preprocess pre
  let p ← compile r args xs
  let qs ← posts.mapM preprocess
  let ps ← prepare r (args ++ xs.flatMap (fun a => a.simple.vars)) qs
  return (p, ps)

/-- Preplan every disjunct with exactly the extended knowledge base. -/
theorem spec_plans {r : Rules} {args : List Nat} {pre : List Clause}
    {posts : List (List Clause)} {p : List Instr} {ps : List (List Instr)}
    (h : planSpec r args pre posts = .ok (p, ps)) :
    ∃ xs qs, preprocess pre = .ok xs ∧ posts.mapM preprocess = .ok qs ∧
      planned args p ∧ (xs.map Atom.simple).Perm (targets p) ∧
      qs.map (compile r (args ++ xs.flatMap (fun a => a.simple.vars))) = ps.map Except.ok := by
  unfold planSpec at h
  cases e : preprocess pre with
  | error => rw [e] at h; contradiction
  | ok xs =>
    rw [e] at h
    simp only [bind, Except.bind] at h
    cases a : compile r args xs with
    | error => rw [a] at h; contradiction
    | ok q =>
      rw [a] at h
      cases b : posts.mapM preprocess with
      | error => rw [b] at h; contradiction
      | ok qs =>
        simp only [b] at h
        cases c : prepare r (args ++ xs.flatMap (fun x => x.simple.vars)) qs with
        | error => rw [c] at h; contradiction
        | ok plans =>
          rw [c] at h
          cases h
          exact ⟨xs, qs, rfl, rfl, (compiled a).2.1, (compiled a).2.2, prepared c⟩

namespace Demo

open PlanSearch.Cases

/-- Example 4, including the literal subtraction. -/
def ex4 : List Atom :=
  [.test (.le (.var 0) (.lit (.nat 10))), .cell (.var 0) (.var 1),
    .test (.equal (.var 1) (.minus (.var 2) (.lit (.nat 10))))]

/-- Glorious cannot invert subtraction. The extra rule finds both orders
shown in the paper and a third with the bound tested last. -/
theorem example4 :
    compile .glorious [0] ex4 = .error .blocked ∧
    (plans .example4 [0] ex4).map (List.map Instr.names) =
      [[[], [1], [2]], [[1], [], [2]], [[1], [2], []]] ∧
    (execute .example4 .ox (Diagram.start [Diagram.atPair 1 17]) ex4).map
      (fun b => b.map (List.map (fun y => y.sub.val (Diagram.atPair 1 17) 2))) =
        .ok (some [some (.nat 27)]) :=
  ⟨rfl, rfl, rfl⟩

/-- When the first equality is initially blocked, splitting and reordering let
the second bind x and the first invert x = y + 1. -/
theorem lists :
    let input := [Clause.lists [.var 0, .var 0] [.plus (.var 1) (.lit (.nat 1)), .lit (.nat 5)]]
    (consume .glorious .ox twoTags input).map
      (fun b => b.map (List.map (fun y => (y.sub.val [] 0, y.sub.val [] 1)))) =
      .ok (some [(some (.nat 5), some (.nat 4))]) ∧
    consume .glorious .ux twoTags [.lists [] [.var 0]] = .error .unequalLengths :=
  ⟨rfl, rfl⟩

/-- Distinct Oᵢ slots may name the same as-yet-unknown logical variable.
The prototype would hit the repeated insertion in MaC.hs:addOut if reached. -/
theorem duplicate :
    let req := [Atom.pred "pair" [] [.var 0, .var 0]]
    (plans .glorious [] req).map (List.map Instr.names) = [[[0, 0]]] ∧
    compile .glorious [] req = .error .conflictingOutputs :=
  ⟨rfl, rfl⟩

/-- A cell can bind the repeated output before a predicate is matched.
With no such cell, the only schedule fails. The empty input succeeds. -/
theorem retry_cell :
    let pair := Atom.pred "pair" [] [.var 0, .var 0]
    let load := Atom.cell (.lit (.nat 8)) (.var 0)
    compile .glorious [] [pair, load] = .error .conflictingOutputs ∧
    firstFresh .glorious [] [pair, load] =
      some [instruction .glorious [] load, instruction .glorious [0] pair] ∧
    firstFresh .glorious [] [pair] = none ∧
    firstFresh .glorious [] [] = some [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both cases are built from syntax. The initial guard cannot be inverted,
so the planner must learn the numeric output before testing it. -/
def alternatives : List (List Atom) :=
  [[.test (.le (.lit (.nat 1)) (.var 0)), .pred "tag" [] [.var 0]], [.pred "tag" [] [.var 0]]]

/-- Select the retry result, export the learned name, and retain the frame. -/
def packed (m : Mode) : Except Error (Option (List (List (Option Piece)))) :=
  (fold .glorious m twoTags alternatives
    (fun θ z => (θ.val z 0).map (fun v => .pred "packed" [] [v]))).map
      (fun b => b.map (List.map (fun t => t.res.map (fun x => x []))))

/-- OX rolls back and retries on both occurrences. UX keeps just the first. -/
theorem replay :
    let one := [some (Piece.pred "packed" [] [.nat 1]), some (.pred "tag" [] [.nat 0])]
    let zero := [some (Piece.pred "packed" [] [.nat 0]), some (.pred "tag" [] [.nat 1])]
    packed .ox = .ok (some [one, zero]) ∧ packed .ux = .ok (some [one]) :=
  ⟨rfl, rfl⟩

/-- The post can use a precondition output as an input address. The reversed
dependency in the precondition cannot be bootstrapped by a postcondition. -/
theorem postKB :
    let read := Clause.single (.cell (.var 0) (.var 1))
    let dispose := Clause.single (.freed (.var 1))
    (planSpec .glorious [0] [read] [[dispose]]).map
      (fun pair => (pair.1.map Instr.names, pair.2.map (List.map Instr.names))) =
      .ok ([[1]], [[[]]]) ∧
    planSpec .glorious [0] [dispose] [[read]] = .error .blocked :=
  ⟨rfl, rfl⟩

end Demo
end Planner
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
