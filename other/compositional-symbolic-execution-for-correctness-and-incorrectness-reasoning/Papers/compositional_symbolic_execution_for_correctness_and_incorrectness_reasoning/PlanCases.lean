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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Examples
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.PlanSearch
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.FoldWitness

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace PlanSearch

/-- Execute the fold after the input substitution has been prepared. The
packed token is constructed from each returned cursor, including learned outs. -/
@[expose] def foldCases (D : Definition) (m : Mode) (c : Cursor) (ps : List (List Instr)) :
    Option (List Sym) :=
  (selectPlan m c ps).map fun result => result.2.map fun y => pack y.state (D.packed y.sub)

/-- Any actual output follows the existing fold rule, using the selected plan. -/
theorem fold_sound {D : Definition} {m : Mode} {c : Cursor} {ps : List (List Instr)}
    {ys : List Sym} {y : Sym}
    (plans : ∀ p ∈ ps, planned c.sub.dom p ∧ ∃ q ∈ D.branches, q.Perm (targets p))
    (out : foldCases D m c ps = some ys) (mem : y ∈ ys) :
    Fold D FoldExample.cons m c.sub c.state y := by
  unfold foldCases at out
  cases eq : selectPlan m c ps with
  | none => simp [eq] at out
  | some pair =>
    obtain ⟨p, xs⟩ := pair
    obtain ⟨front, back, parts, _, success⟩ := selected.mp eq
    obtain ⟨pl, q, hq, order⟩ := plans p (parts ▸ List.mem_append_right _ List.mem_cons_self)
    rw [eq] at out
    cases out
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact .step hq ⟨p, order, pl, sound success hw⟩

namespace Cases

open FoldExample

/-- The two relevant input valuations of the existing q/p witness. -/
@[expose] def both : Cursor :=
  ⟨arg, before.sto, before.res, [[.nat 0], [.nat 1]]⟩

/-- Pure disjunct x = 1 has no spatial inputs or learned names. -/
@[expose] def one : Instr := ⟨oneBody, fun _ => some .pure, []⟩

/-- First match of q(x), with the occurrence removed from the frame. -/
@[expose] def matchedQ : Cursor := advance instr both (token "q" arg, [])

/-- UX selects the first case, despite the possibility of consuming the second. -/
theorem selects_q : selectPlan .ux both [[instr], [one]] = some ([instr], [matchedQ]) := by
  rfl

/-- The finite execution of the UX fold exhibits the same loss of a preimage.
The input has a model at zero. At one only the packed post-state has a model. -/
theorem fold_gap :
    (∃ σ, both.state.holds meaningQP [.nat 0] σ) ∧
    ∃ t σ, foldCases defP .ux both [[instr], [one]] = some [t] ∧
      Fold defP cons .ux (actual both.state) both.state t ∧ t.holds meaningQP [.nat 1] σ ∧
      ¬∃ σ', both.state.holds meaningQP [.nat 1] σ' := by
  constructor
  · refine ⟨⟨store [.nat 0], empty⟩, List.mem_cons_self, rfl, ?_⟩
    rw [show both.state.res = [token "q" arg] from rfl, models_one]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · let t := pack matchedQ.state (defP.packed matchedQ.sub)
    have out : foldCases defP .ux both [[instr], [one]] = some [t] := by
      rw [foldCases, selects_q]; rfl
    refine ⟨t, ⟨store [.nat 1], empty⟩, out, ?_, ?_, ?_⟩
    · apply fold_sound _ out List.mem_cons_self
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by simp [planned, both, instr, Instr.names, arg, qBody], [qBody],
          List.mem_cons_self, List.Perm.refl _⟩
      · exact ⟨by simp [planned, both, one, Instr.names, arg, oneBody], [oneBody],
          List.mem_cons_of_mem _ List.mem_cons_self, List.Perm.refl _⟩
    · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, rfl, empty, empty,
        left_unit _, ?_, rfl⟩
      exact ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · rintro ⟨σ, _, _, hm⟩
      rw [show both.state.res = [token "q" arg] from rfl, models_one] at hm
      change meaningQP "q" [.nat 1] [] σ.heap at hm
      simp [meaningQP] at hm

/-- A UX cut commits an empty batch, even when the next case would succeed.
On the same input OX retries from the original cursor and reaches q. -/
theorem cut_or_retry :
    let c := { both with worlds := [[.nat 0]] }
    let y := advance instr c (token "q" arg, [])
    selectPlan .ux c [[one], [instr]] = some ([one], []) ∧
    run .ux [instr] c = some [y] ∧
    selectPlan .ox c [[one], [instr]] = some ([instr], [y]) := by
  exact ⟨rfl, rfl, rfl⟩

/-- An abstract token with no ins and one numeric out. -/
@[expose] def tag (n : Nat) : Chunk := fun _ => some (.pred "tag" [] [.nat n])

/-- Two matching occurrences, initially no bindings. -/
@[expose] def twoTags : Cursor :=
  ⟨⟨[], fun _ _ => none⟩, fun _ => some (fun _ => none), [tag 1, tag 0], [[]]⟩

/-- Learn logical variable zero from the first output of the selected occurrence. -/
@[expose] def readTag : Instr :=
  ⟨⟨[0], fun σ => (σ 0).map fun v => .pred "tag" [] [v]⟩,
    fun _ => some (.pred "tag" []), [(0, fun _ vs => vs.head?)]⟩

/-- Learn one and leave zero in the frame. -/
@[expose] def firstTag := advance readTag twoTags (tag 1, [tag 0])

/-- Learn zero and leave one in the frame. -/
@[expose] def secondTag := advance readTag twoTags (tag 0, [tag 1])

/-- The first candidate passes x = 1. The second fails only after binding x.
OX rolls back both the consumed token and the binding, then retries.
UX returns only the successful branch. -/
theorem mixed :
    let y := advance one firstTag (fun _ => some .pure, [tag 0])
    planned twoTags.sub.dom [readTag, one] ∧
    Consume .ox [readTag, one] twoTags.sub twoTags.state y.sub y.state ∧
    Abort [readTag, one] twoTags.sub twoTags.state ∧
    selectPlan .ox twoTags [[readTag, one], [readTag]] =
      some ([readTag], [firstTag, secondTag]) ∧
    run .ux [readTag, one] twoTags = some [y] ∧
    y.sub.val [] 0 = some (.nat 1) ∧ y.res = [tag 0] := by
  intro y
  have start : step .ox readTag twoTags = some [firstTag, secondTag] := rfl
  have pass : step .ox one firstTag = some [y] := rfl
  refine ⟨?_, .next (step_sound start List.mem_cons_self)
    (.next (step_sound pass List.mem_cons_self) .done), abort_iff.mp rfl, rfl, rfl, rfl, rfl⟩
  simp [planned, twoTags, readTag, one, oneBody, Instr.names]

/-- One successful return followed by an exception. Sequence rejects the pair. -/
theorem mixed_outcomes :
    let y := advance one firstTag (fun _ => some .pure, [tag 0])
    outcomes .ox [readTag, one] twoTags = [some y, none] ∧
    collect [some y, none] = none := by
  exact ⟨rfl, rfl⟩

namespace Diagram

/-- Pure second instruction of the consume example on pp. 25:6–7. -/
@[expose] def threshold : Instr where
  target := pureA ⟨[1], fun θ => do
    let .nat y ← θ 1 | none
    return decide (10 ≤ y)⟩
  ins := fun _ => some .pure
  outputs := []

/-- The first cell depends on the second symbol, the others are constant. -/
@[expose] def heap : Res :=
  [fun e => (e[1]?).map (fun v => .cell 1 (.live v)),
    fun _ => some (.cell 2 (.live (.nat 10))),
    fun _ => some (.cell 3 (.live (.nat 100)))]

/-- A valuation of the address and unknown value. -/
@[expose] def atPair (x v : Nat) : Env := [.nat x, .nat v]

/-- The concrete list defines a finite restriction of the diagram's path. -/
@[expose] def start (worlds : List Env) : Cursor :=
  ⟨arg, fun _ => some (fun _ => none), heap, worlds⟩

/-- Observe the candidate path and the learned value at each surviving valuation. -/
@[expose] def observed (m : Mode) (worlds : List Env) :
    Option (List (List (Env × Option Val))) :=
  (run m [Examples.readCell, threshold] (start worlds)).map fun ys =>
    ys.map fun y => y.worlds.map fun z => (z, y.sub.val z 1)

/-- Separate the failed post-match test (0) from the absent address (4).
UX cuts both. On the remaining three valuations OX and UX agree on 1–3. -/
theorem diagram :
    let good := [atPair 1 10, atPair 2 6, atPair 3 6]
    let result := [[(atPair 1 10, some (Val.nat 10))], [(atPair 2 6, some (.nat 10))],
      [(atPair 3 6, some (.nat 100))]]
    planned [0] [Examples.readCell, threshold] ∧
    observed .ox (atPair 1 6 :: good) = none ∧
    observed .ox (atPair 4 6 :: good) = none ∧
    observed .ux (atPair 1 6 :: atPair 4 6 :: good) = some result ∧
    observed .ox good = some result := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [planned, Examples.readCell, Examples.variableAt, pointsTo, threshold, pureA, Instr.names]

end Diagram
end Cases
end PlanSearch
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
