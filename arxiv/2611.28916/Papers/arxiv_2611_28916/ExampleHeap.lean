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

/-- Null is distinct from every address, including address zero (Section 3.2). -/
abbrev Ptr := Option Nat

/-- One slot in the concrete heap of the worked examples. -/
inductive Cell (A : Type) where
  | data (a : A)
  | link (p : Ptr)

/-- Finite maps presented by their graph, up to permutation of bindings. -/
abbrev Heap (A : Type) := List (Nat × Cell A)

variable {A : Type}

/-- Domain of a heap presentation. -/
@[expose] def dom (h : Heap A) : List Nat := h.map Prod.fst

/-- A separating conjunction requires an actual split and disjoint address domains. -/
@[expose] def Sep (h a b : Heap A) : Prop := h.Perm (a ++ b) ∧ (dom h).Nodup

/-- Domain of two juxtaposed heap graphs. -/
theorem dom_append (a b : Heap A) : dom (a ++ b) = dom a ++ dom b := by
  simp [dom]

/-- The post-state owns an abstract heap and an arbitrary frame, up to permutation. -/
theorem sep_perm {h a b : Heap A} (e : h.Perm (a ++ b))
    (nd : (dom a ++ dom b).Nodup) : Sep h a b := by
  refine ⟨e, (e.map Prod.fst).nodup_iff.mpr ?_⟩
  rw [← dom_append] at nd
  exact nd

/-- All old addresses, including any frame, lie below the fresh block base. -/
@[expose] def Fresh (p : Nat) (h : Heap A) : Prop :=
  ∀ i ∈ dom h, i < p

/-- A fresh address always exists for finite heaps. -/
theorem fresh_exists (h : Heap A) : ∃ p, Fresh p h := by
  unfold Fresh
  induction dom h with
  | nil => exact ⟨0, by simp⟩
  | cons a tl ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p + a + 1, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | ht
    · omega
    · have := hp i ht
      omega

/-- Disjointness of a newly allocated interval from an old heap. -/
theorem fresh_union {p : Nat} {h : Heap A} {ks : List Nat}
    (fresh : Fresh p h) (nd : (dom h).Nodup) (dis : ks.Nodup)
    (lower : ∀ i ∈ ks, p ≤ i) : (ks ++ dom h).Nodup :=
  List.nodup_append.mpr ⟨dis, nd, fun i hi j hj => by
    have := lower i hi
    have := fresh j hj
    omega⟩

/-- Two reads of an owned address agree. -/
theorem read_unique {h : Heap A} {k : Nat} {u v : Cell A} (nd : (dom h).Nodup)
    (hu : (k, u) ∈ h) (hv : (k, v) ∈ h) : u = v := by
  induction h with
  | nil => cases hu
  | cons h t ih =>
    obtain ⟨p, w⟩ := h
    have d : p ∉ dom t ∧ (dom t).Nodup := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hu with e | m
    · cases e
      rcases List.mem_cons.mp hv with e | n
      · cases e
        rfl
      · exact (d.1 (List.mem_map_of_mem (f := Prod.fst) n)).elim
    · rcases List.mem_cons.mp hv with e | n
      · cases e
        exact (d.1 (List.mem_map_of_mem (f := Prod.fst) m)).elim
      · exact ih d.2 m n

end Papers.arxiv_2611_28916.Examples
