/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Syntax

/-! Existence of a King program for every structured source. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

def width : Code → Nat
  | .assign .. => 1
  | .seq a b => width a + width b
  | .branch _ a b => 1 + width a + width b
  | .loop _ a => 1 + width a

/-- Lay out consecutive labels. Sequencing takes no instruction. -/
def emit (p : King1976.Program) (n k : Nat) : Code → King1976.Program
  | .assign x e => write p n (some (.assign x e k))
  | .seq a b => emit (emit p n (n + width a) a) (n + width a) k b
  | .branch g a b =>
    let next := n + 1 + width a
    let q := write p n (some (.branch g (n + 1) next))
    emit (emit q (n + 1) k a) next k b
  | .loop g a => emit (write p n (some (.branch g (n + 1) k))) (n + 1) n a

private theorem earlier {n j : Nat} (a : Code) (k : Nat) (p : King1976.Program)
    (lt : j < n) : emit p n k a j = p j := by
  induction a generalizing n k p with
  | assign => simp [emit, write, Nat.ne_of_lt lt]
  | seq a b x y => erw [emit, y (n := n + width a) _ _ (by omega), x _ _ lt]
  | branch g a b x y =>
    simp only [emit]
    erw [y (n := n + 1 + width a) _ _ (by omega), x (n := n + 1) _ _ (by omega)]
    simp [write, Nat.ne_of_lt lt]
  | loop g a x =>
    erw [emit, x (n := n + 1) _ _ (by omega)]
    simp [write, Nat.ne_of_lt lt]

private theorem block (a : Code) (n k : Nat) (p r : King1976.Program)
    (agree : ∀ j, n ≤ j → j < n + width a → r j = emit p n k a j) : Layout r a n k := by
  induction a generalizing n k p with
  | assign =>
    apply Layout.assign
    erw [agree n (by omega) (by simp [width])]
    simp [emit, write]
  | seq a b x y =>
    simp only [width, emit] at agree
    refine .seq (x n (n + width a) p ?_) (y _ k (emit p n (n + width a) a) ?_)
    · intro j lo hi
      erw [agree j lo (by omega), earlier b _ _ hi]
    · exact fun j lo hi => agree j (by omega) (by omega)
  | branch g a b x y =>
    simp only [width, emit] at agree
    let q := write p n (some (.branch g (n + 1) (n + 1 + width a)))
    refine .branch ?_ (x (n + 1) k q ?_) (y (n + 1 + width a) k (emit q (n + 1) k a) ?_)
    · erw [agree n (by omega) (by omega),
        earlier (n := n + 1 + width a) (j := n) b _ _ (by omega),
        earlier (n := n + 1) (j := n) a _ _ (by omega)]
      simp [write]
    · intro j lo hi
      erw [agree j (by omega) (by omega), earlier b _ _ hi]
    · exact fun j lo hi => agree j (by omega) (by omega)
  | loop g a x =>
    simp only [width, emit] at agree
    refine .loop ?_ (x (n + 1) n (write p n (some (.branch g (n + 1) k))) ?_)
    · erw [agree n (by omega) (by omega), earlier (n := n + 1) (j := n) a _ _ (by omega)]
      simp [write]
    · exact fun j lo hi => agree j (by omega) (by omega)

/-- Use label zero for halt and enter at one. All other unused labels are missing. -/
def compile (a : Code) : King1976.Program :=
  emit (write (fun _ => none) 0 (some .halt)) 1 0 a

theorem compiled (a : Code) : Layout (compile a) a 1 0 ∧ compile a 0 = some .halt := by
  refine ⟨block a 1 0 (write (fun _ => none) 0 (some .halt)) _ (fun _ _ _ => rfl), ?_⟩
  unfold compile
  erw [earlier (n := 1) (j := 0) a _ _ (by decide)]
  rfl

end Comparison
