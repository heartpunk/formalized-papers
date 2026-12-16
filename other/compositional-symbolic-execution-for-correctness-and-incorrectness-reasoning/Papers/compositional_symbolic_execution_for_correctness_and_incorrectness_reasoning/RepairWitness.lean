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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Biabduction
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Lookup

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace RepairExample

open Core

/-- A single lookup v := [0] with no folded predicates. All branches of Figure 3
are available. The state may have any explicit heap and store. -/
@[expose] def read : Action Unit := fun _ s o t =>
  ∃ x y, extendState x [] = s ∧ extendState y [] = t ∧
    Lookup x "v" (.lit (.nat 0)) o y

/-- The empty initial symbolic state. -/
@[expose] def start : SState := ⟨fun _ => none, [], top⟩

/-- Address zero and a fresh symbol for the missing cell value. -/
@[expose] def binding : SVal × Option SVal :=
  (fun _ => some (.nat 0), some (fun e => e[0]?))

/-- A single-cell anti-frame. -/
@[expose] def anti : Res := [heapChunk binding]

/-- A possible additional condition on a fix, if §7 permits nontrivial constraints. -/
@[expose] def constraint : PC := fun e => e[0]? = some (.nat 0)

/-- The state recording MissingCell. -/
@[expose] noncomputable def missing : SState :=
  ReadCase.absent.post start "v" (.lit (.nat 0))

/-- This fix is defined only on the relevant missing-cell diagnosis. -/
@[expose] noncomputable def repair (p : PC) : Repair := fun k =>
  open Classical in if k = extendState missing [] then some (anti, p) else none

/-- Retry the lookup with the cell added. -/
@[expose] def fixed (p : PC) : SState :=
  ⟨start.sto, [binding], ((extendState start []).add anti p).pc⟩

/-- The hit branch binds v to the fresh variable. -/
@[expose] noncomputable def result (p : PC) : SState :=
  (ReadCase.hit binding.1 (fun e => e[0]?)).post (fixed p) "v" (.lit (.nat 0))

/-- The initial lookup actually follows the missing branch. -/
theorem misses : read () (extendState start []) .miss (extendState missing []) :=
  ⟨start, missing, rfl, rfl, .absent, trivial, rfl, rfl,
    [], trivial, 0, rfl, fun _ _ h => by contradiction⟩

/-- A successful retry exists for both the article's true fix and the constrained fix. -/
theorem retry_ok {p : PC} (hp : p [.nat 0]) :
    read () ((extendState start []).add anti p) .ok (extendState (result p) []) := by
  refine ⟨fixed p, result p, rfl, rfl, .hit binding.1 (fun e => e[0]?),
    List.mem_cons_self, rfl, rfl, [.nat 0], ⟨trivial, hp, ?_⟩, 0, rfl, rfl⟩
  refine ⟨single 0 (.live (.nat 0)), ?_⟩
  change models opaquePreds [.nat 0] [heapChunk binding] _
  rw [models_one]
  rfl

/-- The derivation is an instance of Biab-Miss followed by Biab. -/
theorem retries {p : PC} (hp : p [.nat 0]) (names : Names) :
    Biab read (repair p) names (.leaf ()) (extendState start []) .ok
      (extendState (result p) []) anti := by
  have h : repair p (extendState missing []) = some (anti, p) := by simp [repair]
  exact .retry misses (.inl rfl) h (.base (retry_ok hp) (.inl rfl))

/-- The plain fix illustrated on page 21 does permit exact symbolic replay. -/
theorem plain_replay :
    UX read (.leaf ()) (frame (extendState start []) anti) .ok (extendState (result top) []) :=
  .base (retry_ok trivial)

/-- The anti-frame alone admits the value 1. On the unique successful address branch,
nothing in lookup removes this path. -/
theorem replay_one {u : Sym}
    (h : UX read (.leaf ()) (frame (extendState start []) anti) .ok u) : u.pc [.nat 1] := by
  cases h with
  | base h =>
    obtain ⟨x, _, hx, rfl, b, mem, ho, rfl, _⟩ := h
    cases b with
    | hit a v =>
      have key : heapChunk (a, some v) = heapChunk binding := by
        have eq := congrArg Snapshot.res hx
        change x.heap.map heapChunk ++ [] = [] ++ anti at eq
        have hin : heapChunk (a, some v) ∈ x.heap.map heapChunk :=
          List.mem_map_of_mem mem
        rw [List.append_nil, List.nil_append] at eq
        rw [eq] at hin
        exact List.mem_singleton.mp hin
      have addr : a [.nat 1] = some (.nat 0) := by
        have eq := congrFun key [.nat 1]
        change heapChunk (a, some v) [.nat 1] = some (.cell 0 (.live (.nat 1))) at eq
        cases ha : a [.nat 1] with
        | none => simp [heapChunk, ha] at eq
        | some w =>
          cases w with
          | nat n =>
            cases hv : v [.nat 1] <;> simp [heapChunk, cellAt, ha, hv] at eq
            rw [eq.1]
          | _ => simp [heapChunk, ha] at eq
      refine ⟨?_, 0, rfl, addr⟩
      change (extendState x []).pc [.nat 1]
      rw [hx]
      refine ⟨trivial, trivial, single 0 (.live (.nat 1)), ?_⟩
      change models opaquePreds [.nat 1] [heapChunk binding] _
      rw [models_one]
      rfl
    | _ => contradiction

/-- Theorem 7 cannot allow arbitrary additional fix constraints while erasing them
from the replay input and requiring exactly the same symbolic state as output. -/
theorem theorem7_constrained_fix (names : Names) :
    Biab read (repair constraint) names (.leaf ()) (extendState start []) .ok
      (extendState (result constraint) []) anti ∧
    ¬ UX read (.leaf ()) (frame (extendState start []) anti) .ok
      (extendState (result constraint) []) := by
  refine ⟨retries (p := constraint) rfl names, fun h => ?_⟩
  have bad : constraint [.nat 1] := (replay_one h).1.2.1
  simp [constraint] at bad

end RepairExample

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
