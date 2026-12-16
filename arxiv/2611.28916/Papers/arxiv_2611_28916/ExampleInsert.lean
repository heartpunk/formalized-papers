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

public import Papers.arxiv_2611_28916.ExampleHeap
public import Papers.arxiv_2611_28916.ExampleTree

public section

namespace Papers.arxiv_2611_28916.Examples

namespace Trees

/-- Appendix D.3, a tree annotated with an address at every nonempty node. -/
inductive Located (K : Type) where
  | nil
  | node (base : Nat) (value : K) (left right : Located K)

variable {K : Type}

namespace Located

/-- A node pointer is null exactly in the empty case. -/
@[expose] def root : Located K → Ptr
  | .nil => none
  | .node p _ _ _ => some p

/-- Unfold the heap predicate, exposing the logical tree. -/
@[expose] def shape : Located K → Tree K
  | .nil => .empty
  | .node _ a l r => .node a l.shape r.shape

/-- The three fields at offsets 0, 1, and 2. -/
@[expose] def block (p : Nat) (a : K) (l r : Ptr) : Heap K :=
  [(p, .data a), (p+1, .link l), (p+2, .link r)]

/-- The concrete footprint includes both children. -/
@[expose] def cells : Located K → Heap K
  | .nil => []
  | .node p a l r => block p a l.root r.root ++ (l.cells ++ r.cells)

/-- The helper initializes the two link fields to null. -/
@[expose] def initTree (p : Nat) (x : K) : Located K := .node p x .nil .nil

/-- The new block can be separated from the old heap, with no alias at any offset. -/
theorem init_sep {h : Heap K} {p : Nat} (x : K)
    (fresh : Fresh p h) (nd : (dom h).Nodup) :
    Sep ((initTree p x).cells ++ h) (initTree p x).cells h := by
  refine sep_perm (.refl _) (fresh_union fresh nd ?_ ?_)
  · change [p, p+1, p+2].Nodup
    simp
  · intro i hi
    change i ∈ [p, p+1, p+2] at hi
    simp at hi
    omega

/-- Insertion changes precisely one null link and adds a freshly initialized leaf.
The rest of the heap, including all payloads, is preserved. -/
@[expose] def Rewired (p : Nat) (x : K) (h h' : Heap K) : Prop :=
  ∃ i f, h.Perm ((i, .link none) :: f) ∧
    h'.Perm ((initTree p x).cells ++ (i, .link (some p)) :: f)

variable {h h' : Heap K} {p : Nat} {x : K}

/-- Extending by a frame on the right preserves the single update. -/
theorem Rewired.right (u : Rewired p x h h') (f : Heap K) :
    Rewired p x (h ++ f) (h' ++ f) := by
  obtain ⟨i, g, a, b⟩ := u
  refine ⟨i, g ++ f, a.append_right f, ?_⟩
  simpa only [List.append_assoc, List.cons_append] using b.append_right f

/-- Extending by a frame on the left also preserves the update. -/
theorem Rewired.left (u : Rewired p x h h') (f : Heap K) :
    Rewired p x (f ++ h) (f ++ h') := by
  obtain ⟨i, g, a, b⟩ := u.right f
  exact ⟨i, g, List.perm_append_comm.trans a, List.perm_append_comm.trans b⟩

/-- Expose the null link to be assigned, with the new leaf after the old parent. -/
theorem attach (p : Nat) (x : K) (i : Nat) (v w : Heap K) :
    Rewired p x ((i, .link none) :: (v ++ w))
      ((i, .link (some p)) :: (v ++ ((initTree p x).cells ++ w))) := by
  refine ⟨i, v ++ w, .refl _, ?_⟩
  let f := (i, Cell.link (A := K) (some p)) :: v
  have eq := (List.perm_append_comm (l₁ := f)
    (l₂ := (initTree p x).cells)).append_right w
  simpa only [f, List.append_assoc, List.cons_append] using eq

/-- Single-link replacement preserves all old addresses while adjoining the leaf. -/
theorem Rewired.domain (u : Rewired p x h h') :
    (dom h').Perm (dom ((initTree p x).cells ++ h)) := by
  obtain ⟨i, f, a, b⟩ := u
  rw [dom_append]
  have hb := b.map Prod.fst
  rw [List.map_append] at hb
  exact hb.trans ((a.map Prod.fst).symm.append_left _)

variable [LT K] [DecidableLT K] [DecidableEq K]

/-- The branches of add, with its call to initTree at a null child.
The allocation parameter is the base of the new block. -/
@[expose] def insert (p : Nat) (x : K) : Located K → Located K
  | .nil => initTree p x
  | .node q a l r =>
    if x < a then .node q a (l.insert p x) r
    else if a < x then .node q a l (r.insert p x) else .node q a l r

omit [DecidableEq K] in
/-- In-place update preserves the root of every nonempty tree. -/
theorem same_root {t : Located K} (nonempty : t.shape ≠ .empty) (p : Nat) (x : K) :
    (t.insert p x).root = t.root := by
  cases t with
  | nil => exact (nonempty rfl).elim
  | node q a l r =>
    rw [insert]
    split
    · rfl
    · split <;> rfl

/-- A search that fails to find x reaches one null child of a nonempty input. -/
theorem rewires (law : OrderFacts K) (t : Located K) (p : Nat) (x : K)
    (nonempty : t.shape ≠ .empty) (new : t.shape.tContains x = false) :
    Rewired p x t.cells (t.insert p x).cells := by
  induction t with
  | nil => exact (nonempty rfl).elim
  | node q a l r ihl ihr =>
    simp only [shape, Tree.tContains, Bool.or_eq_false_iff, decide_eq_false_iff_not] at new
    by_cases lt : x < a
    · rw [insert, ite_eq_left lt]
      cases l with
      | nil =>
        exact (attach p x (q+1) [(q+2, .link r.root)] r.cells).left [(q, .data a)]
      | node s b y z =>
        have ne : (node s b y z).shape ≠ .empty := by simp [shape]
        have recStep := ihl ne (by simpa [lt] using new.2)
        simp only [cells, same_root ne]
        exact (recStep.right _).left _
    · have gt := law.flip x a lt (Ne.symm new.1)
      rw [insert, ite_eq_right lt, ite_eq_left gt]
      cases r with
      | nil =>
        exact (attach p x (q+2) l.cells []).left [(q, .data a), (q+1, .link l.root)]
      | node s b y z =>
        have ne : (node s b y z).shape ≠ .empty := by simp [shape]
        have recStep := ihr ne (by simpa [lt] using new.2)
        simp only [cells, same_root ne]
        exact (recStep.left _).left _

/-- The two strict branches in add implement the comparison and equality
branches of the logical update. -/
theorem shape_insert (law : OrderFacts K) (t : Located K) (p : Nat) (x : K) :
    (t.insert p x).shape = t.shape.treeAdd x := by
  induction t with
  | nil => rfl
  | node q a l r ihl ihr =>
    rw [insert, shape, Tree.treeAdd]
    by_cases lt : x < a
    · simp only [ite_eq_left lt, shape, ihl]
    · by_cases eq : x = a
      · subst x
        simp [law.strict a, shape]
      · simp only [ite_eq_right lt, ite_eq_right eq, ite_eq_left (law.flip _ _ lt eq), shape, ihr]

variable [OfNat K 0]

/-- The tree predicate of Appendix D.3. Its final conjunct checks ordering at each node. -/
@[expose] def Represents (h : Heap K) (t : Ptr) (b : Tree K) : Prop :=
  ∃ a : Located K, t = a.root ∧ b = a.shape ∧ h.Perm a.cells ∧
    (dom h).Nodup ∧ b.inorder = true

omit [DecidableEq K] in
/-- Specification for the helper allocation of a singleton tree. -/
theorem init_spec (p : Nat) (x : K) :
    Represents (initTree p x).cells (some p) (.node x .empty .empty) := by
  refine ⟨initTree p x, rfl, rfl, .refl _, ?_, rfl⟩
  change [p, p+1, p+2].Nodup
  simp

/-- The return value of add is null. Its mutation is given by insert. -/
@[expose] def add (t : Located K) (p : Nat) (x : K) : Located K × Ptr :=
  (t.insert p x, none)

/-- The spatial and logical postconditions of add, in an arbitrary frame. -/
theorem add_spec (law : OrderFacts K) (t : Located K) (f : Heap K) (p : Nat) (x : K)
    (nd : (dom (t.cells ++ f)).Nodup) (fresh : Fresh p (t.cells ++ f))
    (nonempty : t.shape ≠ .empty) (new : t.shape.tContains x = false)
    (sorted : t.shape.inorder = true) :
    let b := t.shape.treeAdd x
    let a := t.add p x
    Represents a.1.cells t.root b ∧ b.inorder = true ∧ a.2 = none ∧
      Sep (a.1.cells ++ f) a.1.cells f ∧
      Rewired p x (t.cells ++ f) (a.1.cells ++ f) := by
  have u := (rewires law t p x nonempty new).right f
  have nd' := u.domain.nodup_iff.mpr (init_sep x fresh nd).2
  have ord := (Tree.tree_add_inorder law _ _ sorted new).1
  refine ⟨⟨t.insert p x, (same_root nonempty _ _).symm, (shape_insert law t p x).symm,
    .refl _, ?_, ord⟩, ord, rfl, ⟨.refl _, nd'⟩, u⟩
  rw [dom_append] at nd'
  exact (List.nodup_append.mp nd').1

end Located

end Trees

end Papers.arxiv_2611_28916.Examples
