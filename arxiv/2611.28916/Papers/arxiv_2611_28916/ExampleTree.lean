module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution: From Expressive
Specifications to SMT (Extended Version)”, arXiv:2611.28916v1 (21 November 2026).
https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
worked examples. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/


public section

namespace Papers.arxiv_2611_28916.Examples

namespace Trees

/-- Appendix D.2 uses integers, D.3 uses naturals. Both examples use only
irreflexivity and trichotomy in the verification of the displayed lemmas. -/
structure OrderFacts (K : Type) [LT K] : Prop where
  /-- No element is strictly less than itself. -/
  strict : ∀ a : K, ¬ a < a
  /-- The third alternative when a search does not take the left or equal branch. -/
  flip : ∀ a b : K, ¬ a < b → a ≠ b → b < a

/-- Interpretation for the mathematical integers of Appendix D.2. -/
theorem integer_order : OrderFacts Int := ⟨by omega, by omega⟩

/-- Interpretation used by Appendix D.3. -/
theorem natural_order : OrderFacts Nat := ⟨by omega, by omega⟩

/-- The binary-tree ADT, without pointers or heap ownership. -/
inductive Tree (K : Type) where
  | empty
  | node (a : K) (left right : Tree K)

variable {K : Type}

namespace Tree

/-- The test for the empty constructor. -/
@[expose] def isEmpty : Tree K → Bool
  | .empty => true
  | .node .. => false

/-- The decrease measure of all three recursive lemmas of D.3. -/
@[expose] def size : Tree K → Nat
  | .empty => 0
  | .node _ l r => 1 + l.size + r.size

/-- Both direct recursive calls decrease the printed measure. -/
theorem smaller (a : K) (l r : Tree K) :
    l.size < (node a l r).size ∧ r.size < (node a l r).size := by
  simp only [size]
  omega

variable [LT K] [DecidableLT K] [DecidableEq K]

/-- The paper's search, with short-circuiting equality. -/
@[expose] def tContains : Tree K → K → Bool
  | .empty, _ => false
  | .node a l r, x => decide (a = x) || (if x < a then l.tContains x else r.tContains x)

/-- The functional update leaves an existing entry in place. -/
@[expose] def treeAdd : Tree K → K → Tree K
  | .empty, x => .node x .empty .empty
  | .node a l r, x =>
    if x < a then .node a (l.treeAdd x) r
    else if x = a then .node a l r else .node a l (r.treeAdd x)

/-- Every insertion produces a nonempty tree. -/
theorem nonempty (b : Tree K) (x : K) : (b.treeAdd x).isEmpty = false := by
  cases b with
  | empty => rfl
  | node a l r =>
    simp only [treeAdd]
    split
    · rfl
    · split <;> rfl

variable [OfNat K 0]

/-- The rightmost value, or zero for the empty tree. -/
@[expose] def high : Tree K → K
  | .empty => 0
  | .node a _ r => if r.isEmpty then a else r.high

/-- The leftmost value, or zero for the empty tree. -/
@[expose] def low : Tree K → K
  | .empty => 0
  | .node a l _ => if l.isEmpty then a else l.low

/-- Sortedness via the maxima and minima of nonempty subtrees. -/
@[expose] def inorder : Tree K → Bool
  | .empty => true
  | .node a l r =>
    (l.isEmpty || decide (l.high < a)) && (r.isEmpty || decide (a < r.low)) &&
      l.inorder && r.inorder

omit [DecidableEq K] in
/-- Expose the four components of the sortedness predicate. -/
theorem node_order (a : K) (l r : Tree K) :
    (node a l r).inorder = true ↔
      (l.high < a ∨ l = .empty) ∧ (a < r.low ∨ r = .empty) ∧
      l.inorder = true ∧ r.inorder = true := by
  have eq (b : Tree K) : b.isEmpty = true ↔ b = .empty := by
    cases b <;> simp [isEmpty]
  rw [inorder]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eq, and_assoc, or_comm]

/-- Appendix D.3, max_conj_add. The conjunct returned is the original inorder fact. -/
theorem max_conj_add (l : Tree K) (v x : K) (lt : x < v)
    (bd : l.high < v ∨ l = .empty) (ord : l.inorder = true) :
    (l.treeAdd x).high < v ∧ l.inorder = true := by
  refine ⟨?_, ord⟩
  induction l with
  | empty => exact lt
  | node a l r _ ih =>
    have bound := bd.resolve_right (by simp)
    rw [treeAdd]
    split
    · exact bound
    split
    · exact bound
    rw [high, nonempty, ite_eq_right (by decide : false ≠ true)]
    apply ih _ ((node_order _ _ _).mp ord).2.2.2
    cases r with
    | empty => exact .inr rfl
    | node => exact .inl bound

/-- Appendix D.3, min_conj_add. The empty right subtree needs no comparison to zero. -/
theorem min_conj_add (r : Tree K) (v x : K) (gt : v < x)
    (bd : v < r.low ∨ r = .empty) (ord : r.inorder = true) :
    v < (r.treeAdd x).low ∧ r.inorder = true := by
  refine ⟨?_, ord⟩
  induction r with
  | empty => exact gt
  | node a l r ih _ =>
    have bound := bd.resolve_right (by simp)
    rw [treeAdd]
    split
    · rw [low, nonempty, ite_eq_right (by decide : false ≠ true)]
      apply ih _ ((node_order _ _ _).mp ord).2.2.1
      cases l with
      | empty => exact .inr rfl
      | node => exact .inl bound
    split <;> exact bound

/-- Appendix D.3, tree_add_inorder, including the search postcondition. -/
theorem tree_add_inorder (law : OrderFacts K) (b : Tree K) (x : K)
    (ord : b.inorder = true) (new : b.tContains x = false) :
    (b.treeAdd x).inorder = true ∧ (b.treeAdd x).tContains x = true := by
  induction b with
  | empty => simp [treeAdd, inorder, isEmpty, tContains]
  | node a l r ihl ihr =>
    obtain ⟨bl, br, ol, orr⟩ := (node_order _ _ _).mp ord
    simp only [tContains, Bool.or_eq_false_iff, decide_eq_false_iff_not] at new
    have ne : x ≠ a := Ne.symm new.1
    by_cases lt : x < a
    · obtain ⟨o, c⟩ := ihl ol (by simpa [lt] using new.2)
      have bound := (max_conj_add l a x lt bl ol).1
      rw [treeAdd, ite_eq_left lt]
      exact ⟨(node_order _ _ _).mpr ⟨.inl bound, br, o, orr⟩, by simp [tContains, lt, c]⟩
    · obtain ⟨o, c⟩ := ihr orr (by simpa [lt] using new.2)
      have bound := (min_conj_add r a x (law.flip x a lt ne) br orr).1
      rw [treeAdd, ite_eq_right lt, ite_eq_right ne]
      exact ⟨(node_order _ _ _).mpr ⟨bl, .inl bound, ol, o⟩, by simp [tContains, lt, c]⟩

end Tree

end Trees

end Papers.arxiv_2611_28916.Examples
