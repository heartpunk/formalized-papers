module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Finite

public section

namespace Papers.next_700_memory_models

/-- §6.3. A partial block may own some cells without owning the size, or conversely. -/
structure Block (K V : Type) where
  /-- Owned cells, indexed by offset. -/
  cells : FMap K V
  /-- Size token when owned. -/
  bound : Option K

/-- A deallocated block is recorded by a binding to none. -/
abbrev BlockHeap (K V : Type) := FMap K (Option (Block K V))

variable {V : Type}

/-- Every stored offset respects a bound when one is known. -/
@[expose] def Block.Within (cells : FMap Nat V) (limit : Option Nat) : Prop :=
  ∀ k n, cells.get k ≠ none → limit = some n → k < n

/-- Empty unbounded blocks would break framing. -/
@[expose] def Block.WF (b : Block Nat V) : Prop :=
  Block.Within b.cells b.bound ∧ (b.cells ≠ .empty ∨ b.bound ≠ none)

/-- The two swapped bound checks of Appendix D.2.1 implement §6.3's cross-block
compatibility test. Bound tokens are themselves exclusive. -/
@[expose] def Block.Join (a b c : Block Nat V) : Prop :=
  a.cells.Union b.cells c.cells ∧ FMap.Split a.bound b.bound c.bound ∧
    Block.Within a.cells b.bound ∧ Block.Within b.cells a.bound

/-- Whole-memory well-formedness places constraints only on live blocks. -/
@[expose] def BlockHeap.WF (h : BlockHeap Nat V) : Prop :=
  ∀ k b, h.get k = some (some b) → b.WF

/-- At a shared identifier both components must be live and compatible. -/
@[expose] def BlockHeap.Join (a b c : BlockHeap Nat V) : Prop :=
  ∀ k, FMap.Split (a.get k) (b.get k) (c.get k) ∨
    ∃ x y z, a.get k = some (some x) ∧ b.get k = some (some y) ∧
      c.get k = some (some z) ∧ x.Join y z

/-- Well-formed components compose to a well-formed block. -/
theorem Block.join_wf {a b c : Block Nat V}
    (ha : a.WF) (hb : b.WF) (j : a.Join b c) : c.WF := by
  obtain ⟨cells, bounds, ab, ba⟩ := j
  constructor
  · intro k n hk hn
    rcases cells k with ⟨_, eq⟩ | ⟨_, eq⟩
    · rw [eq] at hk
      rcases bounds with ⟨_, e⟩ | ⟨_, e⟩
      · exact hb.1 k n hk (e.symm.trans hn)
      · exact ba k n hk (e.symm.trans hn)
    · rw [eq] at hk
      rcases bounds with ⟨_, e⟩ | ⟨_, e⟩
      · exact ab k n hk (e.symm.trans hn)
      · exact ha.1 k n hk (e.symm.trans hn)
  · by_cases he : c.cells = .empty
    · have ea : a.cells = .empty := by
        apply FMap.ext
        intro k
        rcases cells k with ⟨eq, _⟩ | ⟨_, eq⟩
        · exact eq
        · exact eq.symm.trans (congrArg (fun m => m.get k) he)
      right
      intro bound
      apply ha.2.resolve_left (not_not_intro ea)
      rcases bounds with ⟨eq, _⟩ | ⟨_, eq⟩
      · exact eq
      · exact eq.symm.trans bound
    · exact Or.inl he

/-- Empty memory and all well-formed compositions meet IDef. 1. -/
theorem BlockHeap.join_wf {a b c : BlockHeap Nat V}
    (ha : a.WF) (hb : b.WF) (j : a.Join b c) : c.WF := by
  intro k z h
  rcases j k with (⟨_, eq⟩ | ⟨_, eq⟩) | ⟨x, y, w, hx, hy, hw, p⟩
  · exact hb k z (eq.symm.trans h)
  · exact ha k z (eq.symm.trans h)
  · have eq := Option.some.inj (Option.some.inj (hw.symm.trans h))
    subst z
    exact Block.join_wf (ha k x hx) (hb k y hy) p

/-- The empty heap contains no live blocks. -/
theorem BlockHeap.empty_wf : BlockHeap.WF (V := V) .empty := by
  intro k b h
  cases h

end Papers.next_700_memory_models
