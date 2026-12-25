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


public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning

/-- Dynamically typed values, with null kept separate from an unbound variable. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | str (s : String)
  | null
  | list (vs : List Val)

/-- A freed cell remains in the footprint. -/
inductive Cell where
  | live (value : Val)
  | freed

/-- Partial variable stores, at the level of lookup. -/
abbrev Store := String → Option Val

/-- A missing location maps to none. A negative cell maps to some .freed. -/
abbrev Heap := Nat → Option Cell

/-- A concrete configuration. -/
structure State where
  /-- Bindings of program variables. -/
  sto : Store
  /-- Bindings of allocated and negative cells. -/
  heap : Heap

/-- Abort belongs only to the extended symbolic engine. -/
inductive Outcome where
  | ok
  | err
  | miss
  | abort
  deriving DecidableEq

/-- A finite valuation, naming variables by indices. -/
abbrev Env := List Val

/-- Denotation of a symbolic expression. Failure is distinct from null. -/
abbrev SVal := Env → Option Val

/-- The truth set of a path condition. -/
abbrev PC := Env → Prop

/-- Symbolic store. -/
abbrev SStore := String → Option SVal

/-- Symbolic heap, enumerated in any order, using none for the negative cell. -/
abbrev SHeap := List (SVal × Option SVal)

/-- Common shape of the core and predicate-extended symbolic states. -/
structure Snapshot (S R G : Type) where
  /-- Store, either expression-valued or interpreted as a whole. -/
  sto : S
  /-- Spatial resource, possibly including folded predicates. -/
  res : R
  /-- Path constraint. -/
  pc : G

/-- Core symbolic state (§4.1). -/
abbrev SState := Snapshot SStore SHeap PC

/-- In the core engine the whole spatial resource is an explicit heap. -/
abbrev SState.heap (s : SState) : SHeap := s.res

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning
