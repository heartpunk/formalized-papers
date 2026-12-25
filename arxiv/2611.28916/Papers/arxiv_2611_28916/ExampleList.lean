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

public section

namespace Papers.arxiv_2611_28916.Examples

namespace Lists

variable {A : Type}

/-- Figure 2c. Concatenation by pattern matching on the first list. -/
@[expose] def concat : List A → List A → List A
  | [], ys => ys
  | a :: xs, ys => a :: concat xs ys

/-- Figure 2c. Logical reversal by concatenation on the right. -/
@[expose] def dagger : List A → List A
  | [] => []
  | a :: xs => concat (dagger xs) [a]

/-- Figure 2e, proved with its specified decreasing measure. -/
theorem concatr (xs : List A) (a : A) (ys : List A) :
    concat xs (a :: ys) = concat (concat xs [a]) ys := by
  cases xs with
  | nil => rfl
  | cons b xs => exact congrArg (List.cons b) (concatr xs a ys)
termination_by xs.length

/-- Appendix D.1, auxiliary fact needed for the outer wrapper. -/
theorem concat_nil (xs : List A) : concat xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

/-- An addressed list. Its graph carries the two adjacent cells of each node. -/
inductive Chain (A : Type) where
  | nil
  | node (p : Nat) (value : A) (tail : Chain A)

/-- The head pointer of a concrete chain. -/
@[expose] def Chain.head : Chain A → Ptr
  | .nil => none
  | .node p _ _ => some p

/-- Abstract contents of a concrete chain. -/
@[expose] def Chain.contents : Chain A → List A
  | .nil => []
  | .node _ a xs => a :: xs.contents

/-- Interpretation of a points-to pair. -/
@[expose] def block (p : Nat) (a : A) (y : Ptr) : Heap A :=
  [(p, .data a), (p+1, .link y)]

/-- Fold the nodes into their concrete graph. -/
@[expose] def Chain.cells : Chain A → Heap A
  | .nil => []
  | .node p a xs => block p a xs.head ++ xs.cells

/-- Figure 2d. The empty list uses no cells. In the recursive case domain
uniqueness separates the first two cells from the entire remaining list. -/
@[expose] def Represents (h : Heap A) (x : Ptr) (xs : List A) : Prop :=
  ∃ l : Chain A, x = l.head ∧ xs = l.contents ∧ h.Perm l.cells ∧ (dom h).Nodup

/-- The recursive branch of the list predicate as a heap split. -/
theorem unfold_node {p : Nat} {a : A} {xs : Chain A}
    (nd : (dom (Chain.node p a xs).cells).Nodup) :
    Sep (Chain.node p a xs).cells (block p a xs.head) xs.cells ∧
      Represents xs.cells xs.head xs.contents := by
  rw [Chain.cells, dom_append] at nd
  exact ⟨sep_perm (.refl _) nd, xs, rfl, rfl, .refl _, (List.nodup_append.mp nd).2.1⟩

/-- Figure 2f. A successful allocation satisfies the prepend specification. -/
theorem prepend {h : Heap A} {y : Ptr} {ys : List A} {p : Nat} (a : A)
    (hy : Represents h y ys) (fresh : Fresh p h) :
    Represents (block p a y ++ h) (some p) (a :: ys) := by
  obtain ⟨l, rfl, rfl, perm, nd⟩ := hy
  refine ⟨.node p a l, rfl, rfl, perm.append_left _, ?_⟩
  rw [dom_append]
  exact fresh_union fresh nd (by simp [dom, block])
    (by intro i hi; simp [block, dom] at hi; omega)

/-- Successful executions of reverse' on the concrete graph. The step reads two
cells and allocates a fresh pair. No logical contents appear in these rules. -/
inductive Reverse : Heap A → Ptr → Ptr → Ptr → Heap A → Prop where
  | stop {h y} : Reverse h none y y h
  | step {h x y r t p a h'} : (x, .data a) ∈ h → (x+1, .link t) ∈ h →
      Fresh p h → Reverse (block p a y ++ h) t (some p) r h' → Reverse h (some x) y r h'

/-- Execution preserves all existing cells and adds disjoint pairs. -/
theorem Reverse.preserves {h h' : Heap A} {x y r : Ptr}
    (run : Reverse h x y r h') (nd : (dom h).Nodup) :
    (dom h').Nodup ∧ h.Sublist h' := by
  induction run with
  | stop => exact ⟨nd, .refl _⟩
  | step _ _ fresh _ ih =>
    obtain ⟨ha, hb⟩ := ih (by
      rw [dom_append]
      exact fresh_union fresh nd (by simp [dom, block])
        (by intro i hi; simp [block, dom] at hi; omega))
    exact ⟨ha, (List.sublist_append_right _ _).trans hb⟩

/-- Concrete result of the recursion, choosing two successive fresh addresses per step. -/
@[expose] def copy : Chain A → Chain A → Nat → Chain A
  | .nil, ys, _ => ys
  | .node _ a xs, ys, p => copy xs (.node p a ys) (p + 2)

/-- The ghost lemma application at the return of the recursive call. -/
theorem copy_contents (xs ys : Chain A) (p : Nat) :
    (copy xs ys p).contents = concat (dagger xs.contents) ys.contents := by
  induction xs generalizing ys p with
  | nil => rfl
  | node _ a xs ih =>
    rw [copy, ih, Chain.contents, Chain.contents, dagger, concatr]

/-- Realize the structural recursion with actual reads, retaining an arbitrary
remainder. It includes all of the source, even nodes visited earlier. -/
theorem copy_run (xs ys : Chain A) (p : Nat) (f h : Heap A) (fresh : Fresh p h)
    (reads : ∀ k ∈ xs.cells, k ∈ h) (perm : h.Perm (ys.cells ++ f)) :
    ∃ h', Reverse h xs.head ys.head (copy xs ys p).head h' ∧
      h'.Perm ((copy xs ys p).cells ++ f) := by
  induction xs generalizing ys p h with
  | nil => exact ⟨_, .stop, perm⟩
  | node x a xs ih =>
    let g := block p a ys.head ++ h
    have hg : Fresh (p + 2) g := by
      intro i hi
      unfold g at hi
      rw [dom_append] at hi
      rcases List.mem_append.mp hi with hp | hh
      · simp [dom, block] at hp
        omega
      · have := fresh i hh
        omega
    have sub : ∀ k ∈ xs.cells, k ∈ g :=
      fun k hk => List.mem_append_right _ (reads k (List.mem_append_right _ hk))
    have step : g.Perm ((Chain.node p a ys).cells ++ f) := by
      rw [Chain.cells, List.append_assoc]
      exact perm.append_left _
    obtain ⟨h', ex, cells⟩ := ih (.node p a ys) (p + 2) g hg sub step
    exact ⟨h', .step (reads _ (by simp [Chain.cells, block]))
      (reads _ (by simp [Chain.cells, block])) fresh ex, cells⟩

/-- Figure 2a. The source list survives, disjoint from the result. The result
reuses the old destination as its suffix. All cells in the frame survive. -/
theorem reverse_into {h f : Heap A} (xs ys : Chain A)
    (pre : Sep h (ys.cells ++ xs.cells) f) :
    ∃ r h', ∃ z : Chain A, Reverse h xs.head ys.head r h' ∧
      Sep h' (z.cells ++ xs.cells) f ∧ Represents z.cells r
        (concat (dagger xs.contents) ys.contents) := by
  obtain ⟨p, hp⟩ := fresh_exists h
  obtain ⟨perm, nd⟩ := pre
  rw [List.append_assoc] at perm
  have sub : ∀ k ∈ xs.cells, k ∈ h := fun k hk =>
    perm.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hk))
  obtain ⟨h', run, e⟩ := copy_run xs ys p _ _ hp sub perm
  have nd' := (run.preserves nd).1
  have whole := (e.map Prod.fst).nodup_iff.mp nd'
  rw [← List.append_assoc] at e
  refine ⟨_, _, copy xs ys p, run, ⟨e, nd'⟩, copy xs ys p, rfl,
    (copy_contents xs ys p).symm, .refl _, ?_⟩
  rw [List.map_append] at whole
  exact (List.nodup_append.mp whole).1

/-- Appendix D.1. The top-level wrapper starts with the null destination. -/
theorem reverse {h f : Heap A} (xs : Chain A) (pre : Sep h xs.cells f) :
    ∃ r h', ∃ z : Chain A, Reverse h xs.head none r h' ∧
      Sep h' (z.cells ++ xs.cells) f ∧ Represents z.cells r (dagger xs.contents) := by
  obtain ⟨r, h', z, run, sep, post⟩ := reverse_into xs .nil pre
  rw [Chain.contents, concat_nil] at post
  exact ⟨r, h', z, run, sep, post⟩

/-- Every successful run has the specified contents, independently of allocation choices. -/
theorem every_run {h h' : Heap A} {r : Ptr} (xs ys : Chain A) (f : Heap A)
    (nd : (dom h).Nodup) (reads : ∀ k ∈ xs.cells, k ∈ h) (perm : h.Perm (ys.cells ++ f))
    (run : Reverse h xs.head ys.head r h') :
    ∃ z : Chain A, r = z.head ∧ z.contents = concat (dagger xs.contents) ys.contents ∧
      h'.Perm (z.cells ++ f) := by
  induction xs generalizing ys h with
  | nil =>
    rw [Chain.head] at run
    cases run
    exact ⟨ys, rfl, rfl, perm⟩
  | node x a xs ih =>
    rw [Chain.head] at run
    cases run with
    | @step _ _ _ _ t p v _ getA getT fresh recRun =>
      have ea : Cell.data v = Cell.data a :=
        read_unique nd getA (reads _ (by simp [Chain.cells, block]))
      have et : Cell.link (A := A) t = Cell.link xs.head :=
        read_unique nd getT (reads _ (by simp [Chain.cells, block]))
      cases ea
      cases et
      have nd' : (dom (block p a ys.head ++ h)).Nodup := by
        rw [dom_append]
        exact fresh_union fresh nd (by simp [dom, block])
          (by intro i hi; simp [block, dom] at hi; omega)
      obtain ⟨z, hz, contents, layout⟩ := ih (.node p a ys) nd'
        (fun k hk => List.mem_append_right _ (reads k (List.mem_append_right _ hk)))
        (by rw [Chain.cells, List.append_assoc]; exact perm.append_left _) recRun
      refine ⟨z, hz, ?_, layout⟩
      rw [contents, Chain.contents, Chain.contents, dagger, concatr]

/-- Partial correctness of Figure 2a in an arbitrary disjoint frame. -/
theorem reverse_spec {h f h' : Heap A} {r : Ptr} (xs ys : Chain A)
    (pre : Sep h (ys.cells ++ xs.cells) f) (run : Reverse h xs.head ys.head r h') :
    ∃ z : Chain A, Sep h' (z.cells ++ xs.cells) f ∧
      Represents z.cells r (concat (dagger xs.contents) ys.contents) := by
  obtain ⟨perm, nd⟩ := pre
  rw [List.append_assoc] at perm
  have sub : ∀ k ∈ xs.cells, k ∈ h := fun k hk =>
    perm.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hk))
  obtain ⟨z, hz, c, e⟩ := every_run xs ys _ nd sub perm run
  have nd' := (run.preserves nd).1
  have whole := (e.map Prod.fst).nodup_iff.mp nd'
  rw [List.map_append] at whole
  rw [← List.append_assoc] at e
  exact ⟨z, ⟨e, nd'⟩, z, hz, c.symm, .refl _, (List.nodup_append.mp whole).1⟩

end Lists

end Papers.arxiv_2611_28916.Examples
