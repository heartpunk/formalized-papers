module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/



public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Assertions, symbolic paths and checks

A valuation `W` records the logical bindings in scope, including ghost parameters.
The extensional state `Path W S` is the set of pairs modelling a symbolic state.
Internal names introduced by a step are existentially hidden in its denotation.
All preservation results below keep the same valuation on the original scope.
-/

/-- Concrete outcomes and the symbolic analysis failure. -/
inductive Outcome where
  | ok | err | miss | abort
  deriving DecidableEq

/-- State interpretations of a symbolic path or assertion. -/
@[expose] def Path (W S : Type) := W → S → Prop

/-- Frame composition on states, with the program store shared at both sides. -/
@[expose] def Join (S : Type) := S → S → S → Prop

/-- Empty resource test. -/
@[expose] def EmptyTest (S : Type) := S → Prop

/-- Only the two empty-frame laws are needed by the verification procedures. -/
structure Resources (S : Type) where
  /-- Split a state into the matched resource and the residual frame. -/
  join : Join S
  /-- No memory or predicate resources remain. -/
  empty : EmptyTest S
  intro : ∀ s, ∃ f, empty f ∧ join s f s
  elim : ∀ {x f s}, join x f s → empty f → x = s

variable {W S : Type}

/-- §3.4, existential satisfiability. -/
@[expose] def Sat (p : Path W S) : Prop := ∃ θ s, p θ s

/-- §3.4, validity with respect to all models of the current state. -/
@[expose] def Entails (p q : Path W S) : Prop := ∀ θ s, p θ s → q θ s

/-- OX queries may conservatively keep infeasible paths. -/
@[expose] def Keep (W S : Type) := Path W S → Prop

/-- §6.8. The OX interface to a path or full-state satisfiability test. -/
structure Guard (W S : Type) where
  /-- The result was either SAT or UNKNOWN. -/
  keep : Keep W S
  sound : ∀ {p θ s}, p θ s → keep p

/-- The exact semantic instance, without an external decision procedure. -/
@[expose] def exactGuard (W S : Type) : Guard W S :=
  ⟨Sat, fun {_ θ s} h => ⟨θ, s, h⟩⟩

/-- Appendix C.7 keeps both the store and the resources unchanged. -/
inductive Check (g : Guard W S) (p : Path W S) : Path W S → Prop where
  | step : g.keep p → Check g p p

/-- Every concrete start survives an OX query. -/
theorem guard_ox (g : Guard W S) {p : Path W S} {θ : W} {s : S} (h : p θ s) :
    ∃ u, Check g p u ∧ u θ s :=
  ⟨p, .step (g.sound h), h⟩

/-- Any surviving branch is a no-op, regardless of the answer that retained it. -/
theorem guard_ux {g : Guard W S} {p u : Path W S} {θ : W} {s : S}
    (run : Check g p u) (h : u θ s) : p θ s := by
  cases run
  exact h

/-- Appendix A.2, production at a given instantiation. -/
@[expose] def produce (d : Resources S) (p a : Path W S) : Path W S :=
  fun θ s => ∃ x f, d.join x f s ∧ a θ x ∧ p θ f

/-- Every state represented by the input admits some match of the requested assertion. -/
@[expose] def Available (d : Resources S) (p a : Path W S) : Prop :=
  ∀ θ s, p θ s → ∃ x f, d.join x f s ∧ a θ x

/-- Successful consumption, projected to the residual frame. -/
@[expose] def consume (d : Resources S) (p a : Path W S) : Path W S :=
  fun θ f => ∃ s x, p θ s ∧ d.join x f s ∧ a θ x

/-- Production from the empty symbolic memory introduces precisely the specified states. -/
theorem initial {d : Resources S} {p : Path W S} {θ : W} {s : S} :
    produce d (fun _ f => d.empty f) p θ s ↔ p θ s := by
  constructor
  · rintro ⟨x, f, j, hp, e⟩
    rwa [← d.elim j e]
  · intro hp
    obtain ⟨f, e, j⟩ := d.intro s
    exact ⟨s, f, j, hp, e⟩

/-- A.3 and B.2 require successful consumption and a leak check on retained results. -/
@[expose] def Discharged (d : Resources S) (g : Guard W S) (p a : Path W S) : Prop :=
  Available d p a ∧ (g.keep (consume d p a) → ∀ θ f, consume d p a θ f → d.empty f)

/-- The leak check upgrades a match on a subheap to a match on the entire heap. -/
theorem Discharged.entails {d : Resources S} {g : Guard W S} {p a : Path W S}
    (check : Discharged d g p a) : Entails p a := by
  intro θ s h
  obtain ⟨x, f, j, ax⟩ := check.1 θ s h
  have c : consume d p a θ f := ⟨s, x, h, j, ax⟩
  rw [← d.elim j (check.2 (g.sound c) θ f c)]
  exact ax

/-- An error or a non-natural measure is represented by none. -/
abbrev Measure (W : Type) := W → Option Nat

/-- §4.3 assigns zero to failed or ill-typed measures. -/
@[expose] def numify (m : Option Nat) : Nat := m.getD 0

/-- The SMT entailment of strict decrease requires two defined natural operands. -/
@[expose] def Decrease (a b : Option Nat) : Prop :=
  ∃ i j : Nat, a = some i ∧ b = some j ∧ i < j

/-- The numeric induction used in the proof only needs this consequence of the check. -/
theorem Decrease.lt {a b : Option Nat} (h : Decrease a b) : numify a < numify b := by
  obtain ⟨i, j, rfl, rfl, lt⟩ := h
  exact lt

end Papers.arxiv_2611_28916.Front
