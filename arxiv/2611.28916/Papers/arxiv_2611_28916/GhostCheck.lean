module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.State

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- Appendix C.7 adds two commands, each of which preserves the symbolic state. -/
inductive Command where
  | pc
  | state
  deriving DecidableEq

variable {H M P : Type} {D : Decl} {θ : Env} {check : Checker}
  {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M} {s u : State H P}
  {b : List (String × V) × M}

/-- Both SAT and UNKNOWN have a successful successor. UNSAT prunes the branch. -/
inductive Step (check : Checker) (m : Memory H M) (mode : Mode) :
    Command → State H P → State H P → Prop where
  | pc {s : State H P} : check s.types s.pc ≠ .unsat → Step check m mode .pc s s
  | state {s : State H P} : stateSat check m mode s ≠ .unsat → Step check m mode .state s s

/-- Theorem 6.8 OX. The state test can ignore predicates because it is used for pruning. -/
theorem ghost_ox (sound : Reliable D check) (support : SupportsOX D m)
    (c : Command) (h : RepresentsState D m own join s θ b) :
    ∃ u, Step check m .ox c s u ∧ RepresentsState D m own join u θ b := by
  refine ⟨s, ?_, h⟩
  cases c with
  | pc => exact .pc ((sound _ _).ox ⟨θ, h.1, h.2.1, h.2.2.1⟩)
  | state => exact .state (state_ox sound support ⟨θ, b, h⟩)

/-- Theorem 6.8 UX. Any concrete result is already a model of the input,
including when a solver's unknown answer kept the path. -/
theorem ghost_ux {c : Command} (run : Step check m .ux c s u)
    (h : RepresentsState D m own join u θ b) : RepresentsState D m own join s θ b := by
  cases run <;> exact h

/-- UX cannot extract a state witness from the raw solver answer while hidden
predicates remain. This is independent of the path condition and raw memory. -/
theorem folded_unknown (check : Checker) (m : Memory H M) (s : State H P)
    (h : s.preds ≠ []) : stateSat check m .ux s = .unknown := by
  unfold stateSat
  cases e : s.preds with
  | nil => contradiction
  | cons => rfl

/-- The path-only test may retain a state for which full satisfiability is unknown. -/
theorem pc_unknown (s : State H P) (m : Memory H M) (mode : Mode) :
    Step (fun _ _ => .unknown) m mode .pc s s :=
  .pc (by decide)

/-- An optional materialization of a frontend path as a finite symbolic state.
A path without such a view is conservatively kept. -/
abbrev View (M H P : Type) :=
  Front.Path Env (List (String × V) × M) → Option (State H P)

/-- Only coverage of the path by the representation is required for OX checking. -/
@[expose] def Covers (D : Decl) (m : Memory H M) (own : MemoryRel P M)
    (join : Front.Join M) (view : View M H P) : Prop :=
  ∀ p s, view p = some s → Front.Entails p (RepresentsState D m own join s)

/-- Supply either verified solver command to the general frontend guard.
A feasible path must be retained even when its finite materialization is approximate. -/
@[expose] def asGuard {view : View M H P} (sound : Reliable D check)
    (support : SupportsOX D m) (cover : Covers D m own join view) (c : Command) :
    Front.Guard Env (List (String × V) × M) where
  keep p := ∀ s, view p = some s → ∃ u, Step check m .ox c s u
  sound := by
    intro p θ b h s hs
    obtain ⟨u, step, _⟩ := ghost_ox sound support c (cover p s hs θ b h)
    exact ⟨u, step⟩

/-- On an exact view a frontend guard is equivalent to the concrete query step. -/
theorem guard_iff {view : View M H P} (sound : Reliable D check)
    (support : SupportsOX D m) (cover : Covers D m own join view) (c : Command)
    (h : view (RepresentsState D m own join s) = some s) :
    (asGuard sound support cover c).keep (RepresentsState D m own join s) ↔
      Step check m .ox c s s := by
  constructor
  · intro k
    obtain ⟨_, step⟩ := k s h
    cases step with
    | pc a => exact .pc a
    | state a => exact .state a
  · intro step t ht
    rw [h] at ht
    cases ht
    exact ⟨_, step⟩

end Papers.arxiv_2611_28916.Check
