module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Allocation
public import Papers.symbolic_execution_formally_explained.Assignment
public import Papers.symbolic_execution_formally_explained.Delta
public import Papers.symbolic_execution_formally_explained.Expressions

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- Definition 4.2, as a graph. The trace grows to the right and substitution works
backwards from the suffix. Allocation uses precisely the domain of `NewSub`. -/
inductive Path (m : Policy) : List Action → Term → Prop where
  | done : Path m [] (.bool true)
  | test {ρ p} (b : Term) (tail : Path m ρ p) :
      Path m (.test b :: ρ) (.conj p b)
  | assign {ρ p} (h : Location) (e : Term) (tail : Path m ρ p) :
      Path m (.assign h e :: ρ) (.conj (p.subst h e) (.conj h.term.delta e.delta))
  | alloc {ρ p x r} (c : Nat) (tail : Path m ρ p) (d : NewSub m x p r) :
      Path m (.alloc x c :: ρ) r

/-- The concrete action rules on p. 631. Every unused identity in the class is allowed. -/
inductive Act (s : State) : Action → State → Prop where
  | test {b} (ok : Holds s b) : Act s (.test b) s
  | assign {h e s'} (step : Assign s h e s') : Act s (.assign h e) s'
  | alloc (x c n : Nat) (unused : (c, n) ∉ s.live) : Act s (.alloc x c) (s.alloc x (c, n))

/-- Each concrete step consumes the leftmost action of the trace. -/
inductive Step : State × List Action → State × List Action → Prop where
  | take {s a s' ρ} (h : Act s a s') : Step (s, a :: ρ) (s', ρ)

/-- Finite concrete execution to an empty trace, by decomposition at the first step. -/
inductive Finishes : State → List Action → Prop where
  | done (s : State) : Finishes s []
  | cons {s a s' ρ} (step : Act s a s') (tail : Finishes s' ρ) : Finishes s (a :: ρ)

variable {s : State} {ρ : List Action} {p : Term} {m : Policy}

private theorem prepend {α : Type} {R : α → α → Prop} {x y z : α} (h : R x y)
    (r : Star R y z) : Star R x z := by
  induction r with
  | refl => exact .tail (.refl _) h
  | tail _ step ih => exact .tail ih step

/-- The paper's existential reflexive transitive closure and the first-step form agree. -/
theorem finishes_iff :
    Finishes s ρ ↔ ∃ s', Star Step (s, ρ) (s', []) := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨_, .refl _⟩
    | cons step _ ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t, prepend (.take step) ht⟩
  · rintro ⟨s', h⟩
    suffices ∀ a b, Star Step a b → Finishes b.1 b.2 → Finishes a.1 a.2 from
      this _ _ h (.done s')
    intro a b r
    induction r with
    | refl => exact id
    | tail _ step ih =>
      cases step with
      | take act => exact fun rest => ih (.cons act rest)

/-- The part of well-typedness used below. At every reachable prefix, field receivers
are references or nil when defined. A nil receiver is allowed and will fail on dereference. -/
@[expose] def Sorted (s : State) : List Action → Prop
  | [] => True
  | a :: rest =>
    (match a with
      | .test b => Receivers s b
      | .assign h e => Receivers s h.term ∧ Receivers s e
      | .alloc _ _ => True) ∧ ∀ s', Act s a s' → Sorted s' rest

/-- The forward implication in Theorem 4.5 holds even with the printed simplification.
Given an unrearranged Path derivation, execution implies its condition. Existence
of that derivation is separate (see FieldAllocation.no_path). -/
theorem path_of_execution (d : Path m ρ p) (hs : Consistent s) (run : Finishes s ρ) :
    Holds s p := by
  induction d generalizing s with
  | done => rfl
  | test b _ ih =>
    cases run with
    | cons act rest =>
      cases act with
      | test h => exact (holds_conj _ _ _).mpr ⟨ih hs rest, h⟩
  | assign h e _ ih =>
    cases run with
    | cons act rest =>
      cases act with
      | assign step =>
        obtain ⟨hh, he⟩ := (assign_iff s h e).mp ⟨_, step⟩
        refine (holds_conj _ _ _).mpr ⟨?_, (holds_conj _ _ _).mpr
          ⟨delta_of_defined _ _ hh, delta_of_defined _ _ he⟩⟩
        unfold Holds
        rw [eval_subst step]
        exact ih (assign_consistent step hs) rest
  | @alloc ρ p x r c tail sub ih =>
    cases run with
    | cons act rest =>
      cases act with
      | alloc _ _ n ho =>
        have ht := ih (alloc_consistent hs x (c, n)) rest
        unfold Holds at ht ⊢
        rw [eval_new hs ho sub (.inl (by rw [ht]; simp))]
        exact ht

/-- Definedness premise used by Lemma 4.4 when working backwards through allocation.
At each reachable allocation, the suffix condition after the step may be true or false
but must have a value. No such premise is needed by the checked policy. -/
@[expose] def DefinedAfterNew (m : Policy) (s : State) (ρ : List Action) : Prop :=
  ∀ {u v x c rest q}, Star Step (s, ρ) (u, .alloc x c :: rest) →
    Act u (.alloc x c) v → Path m rest q → q.eval v ≠ none

private theorem advance {u : State} {a : Action}
    (safe : DefinedAfterNew m s (a :: ρ) ∨ m = .checked) (step : Act s a u) :
    DefinedAfterNew m u ρ ∨ m = .checked := by
  apply safe.imp_left
  intro h _ _ _ _ _ _ run
  exact h (prepend (.take step) run)

/-- Use the allocation part of Lemma 4.4 either with its definedness premise or
with a substitution that retains failures. -/
private theorem execute (d : Path m ρ p) (hs : Consistent s)
    (typing : Sorted s ρ) (ok : Holds s p) (safe : DefinedAfterNew m s ρ ∨ m = .checked) :
    Finishes s ρ := by
  induction d generalizing s with
  | done => exact .done s
  | test b _ ih =>
    obtain ⟨ht, hb⟩ := (holds_conj _ _ _).mp ok
    exact .cons (.test hb) (ih hs (typing.2 s (.test hb)) ht (advance safe (.test hb)))
  | assign h e _ ih =>
    obtain ⟨ht, hd⟩ := (holds_conj _ _ _).mp ok
    obtain ⟨hh, he⟩ := (holds_conj _ _ _).mp hd
    obtain ⟨s', step⟩ := (assign_iff s h e).mpr
      ⟨(delta_iff _ _ typing.1.1).mp hh, (delta_iff _ _ typing.1.2).mp he⟩
    unfold Holds at ht
    rw [eval_subst step] at ht
    exact .cons (.assign step) (ih (assign_consistent step hs) (typing.2 _ (.assign step))
      ht (advance safe (.assign step)))
  | @alloc ρ p x r c tail sub ih =>
    obtain ⟨n, ho⟩ := fresh s c
    have step := Act.alloc (s := s) x c n ho
    unfold Holds at ok
    rw [eval_new hs ho sub (safe.imp_left fun h => h (.refl _) step tail)] at ok
    exact .cons step (ih (alloc_consistent hs x (c, n)) (typing.2 _ step) ok (advance safe step))

/-- The printed equivalence follows if the definedness premise of Lemma 4.4 is
available at each allocation. This sufficient condition is additional to typing. -/
theorem printed_of_defined (d : Path .printed ρ p) (hs : Consistent s)
    (typing : Sorted s ρ) (safe : DefinedAfterNew .printed s ρ) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s p :=
  finishes_iff.symm.trans ⟨path_of_execution d hs, fun h => execute d hs typing h (.inl safe)⟩

/-- Keeping the evaluation of the discarded operand restores the reverse implication. -/
theorem execution_of_path (d : Path .checked ρ p) (hs : Consistent s)
    (typing : Sorted s ρ) (ok : Holds s p) : Finishes s ρ :=
  execute d hs typing ok (.inr rfl)

/-- Theorem 4.5 with strict evaluation retained in the two mixed equality clauses.
As on p. 630, the allocation substitutions must be in their syntactic domain. -/
theorem checked_iff (d : Path .checked ρ p) (hs : Consistent s) (typing : Sorted s ρ) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s p :=
  finishes_iff.symm.trans ⟨path_of_execution d hs, execution_of_path d hs typing⟩

/-- Without allocation the formula is defined for every trace, for either policy. -/
theorem path_without_alloc (m : Policy) (ρ : List Action) (h : ∀ x c, Action.alloc x c ∉ ρ) :
    ∃ p, Path m ρ p := by
  induction ρ with
  | nil => exact ⟨_, .done⟩
  | cons a ρ ih =>
    obtain ⟨p, d⟩ := ih fun x c bad => h x c (List.mem_cons_of_mem _ bad)
    cases a with
    | assign l e => exact ⟨_, .assign l e d⟩
    | test b => exact ⟨_, .test b d⟩
    | alloc x c => exact (h x c List.mem_cons_self).elim

/-- On traces without allocation, the two constructions coincide. -/
theorem without_alloc (d : Path .printed ρ p)
    (h : ∀ x c, Action.alloc x c ∉ ρ) : Path .checked ρ p := by
  induction d with
  | done => exact .done
  | test b _ ih => exact .test b (ih fun x c hc => h x c (List.mem_cons_of_mem _ hc))
  | assign l e _ ih => exact .assign l e (ih fun x c hc => h x c (List.mem_cons_of_mem _ hc))
  | alloc => exact (h _ _ List.mem_cons_self).elim

/-- The stated equivalence on the allocation-free fragment uses the printed condition. -/
theorem printed_iff (d : Path .printed ρ p) (hs : Consistent s) (typing : Sorted s ρ)
    (h : ∀ x c, Action.alloc x c ∉ ρ) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s p :=
  checked_iff (without_alloc d h) hs typing

end Papers.symbolic_execution_formally_explained.Heap
