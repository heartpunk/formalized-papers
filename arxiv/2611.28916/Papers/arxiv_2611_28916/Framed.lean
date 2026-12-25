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

public import Papers.arxiv_2611_28916.Paths
public import Papers.arxiv_2611_28916.Limits
public import Papers.arxiv_2611_28916.ExampleList

public section

namespace Papers.arxiv_2611_28916.Examples.Framed

open Enc Front Front.Linear Front.Data Limits

variable {D : Decl}

/-- Allocate two adjacent cells and execute the head and successor writes. -/
@[expose] def push (m : Mem D) (p : Nat) (a y : Val D) :=
  ((m.alloc p 2).set p (some a)).set (p+1) (some y)

/-- Extension preserving every previously allocated cell. -/
@[expose] def Preserves (m h : Mem D) :=
  ∀ i v, m.get i = some v → h.get i = some v

/-- Figure 2d interpreted on top of a fixed, untouched frame.
Each node is a disjoint two-cell extension and nil adds nothing. -/
inductive On (f : Mem D) : Val D → List (Val D) → Mem D → Prop where
  | nil : On f nullV [] f
  | node {m p a y ys} : On f y ys m → Linear.Fresh m p 2 →
      On f (natV p) (a :: ys) (push m p a y)

variable {m f h : Mem D} {p : Nat} {a y : Val D} {ys : List (Val D)}

theorem outside (i : Nat) (x : i ≠ p) (z : i ≠ p+1) :
    (push m p a y).get i = m.get i := by
  simp [push, Mem.set, Mem.alloc, x, z, show ¬(p ≤ i ∧ i < p+2) by omega]

theorem head : (push m p a y).get p = some a := by simp [push, Mem.set]

theorem link : (push m p a y).get (p+1) = some y := by simp [push, Mem.set]

theorem fresh_other {i v} (fr : Linear.Fresh m p 2) (hv : m.get i = some v) :
    i ≠ p ∧ i ≠ p+1 := by
  constructor <;> intro e <;> rw [fr i (by omega) (by omega)] at hv <;> contradiction

theorem On.frame (r : On f y ys m) : Preserves f m := by
  induction r with
  | nil => exact fun _ _ e => e
  | node _ fr ih =>
    intro i v hv
    have eq := ih i v hv
    obtain ⟨x, z⟩ := fresh_other fr eq
    exact (outside i x z).trans eq

/-- Right cancellation for two realizations nested in the same heap. -/
theorem On.precise (r : On f y ys m) (s : On f y ys h) (sub : Preserves m h) : m = h := by
  induction r generalizing h with
  | nil => cases s; rfl
  | @node m p a y ys _ fr ih =>
    cases s with
    | @node b _ _ z _ tail _ =>
      have eq : y = z := Option.some.inj ((sub _ _ link).symm.trans link)
      subst z
      have e : m = b := by
        apply ih tail
        intro i v hv
        obtain ⟨x, z⟩ := fresh_other fr hv
        rw [← outside (m := b) (a := a) (y := y) i x z]
        exact sub i v ((outside i x z).trans hv)
      rw [e]

/-- Discharge the no-leak obligation against any successful split of the post. -/
theorem full {b : Mem D} (r : On f y ys m) (s : On f y ys h) (j : Union h b m) :
    b = emptyMem D := by
  have eq := s.precise r (by
    intro i v hv
    rcases j i with ⟨e, _⟩ | ⟨_, e⟩
    · rw [e] at hv; contradiction
    · exact e.trans hv)
  subst h
  apply Mem.ext
  intro i
  rcases j i with ⟨a, z⟩ | ⟨b, _⟩
  · exact z.symm.trans a
  · exact b

/-- The input list remains readable in the retained caller frame.
The frame can also contain unrelated resources. -/
inductive Reads (m : Mem D) : Val D → List (Val D) → Prop where
  | nil : Reads m nullV []
  | node {p a t xs} : m.get p = some a → m.get (p+1) = some t →
      Reads m t xs → Reads m (natV p) (a :: xs)

theorem Reads.more (r : Reads m y ys) (sub : Preserves m h) : Reads h y ys := by
  induction r with
  | nil => exact .nil
  | node x z _ ih => exact .node (sub _ _ x) (sub _ _ z) ih

theorem On.reads (r : On f y ys m) : Reads m y ys := by
  induction r with
  | nil => exact .nil
  | node _ fr ih =>
    refine .node head link (ih.more ?_)
    intro i v e
    obtain ⟨x, z⟩ := fresh_other fr e
    exact (outside i x z).trans e

/-- Logical call environment. The frame records actual memory, independently of the list. -/
structure Args (D : Decl) where
  /-- Retained caller heap, including the read-only first list. -/
  frame : Mem D
  /-- First argument, either a value or the source pointer. -/
  x : Val D
  /-- Abstract input sequence of reverse'. -/
  xs : List (Val D)
  /-- Accumulator pointer. -/
  y : Val D
  /-- Abstract accumulator. -/
  ys : List (Val D)

/-- Read a known binding. The postconditions below require an actual binding for r. -/
@[expose] def get (s : Store D) (x : String) := (s.lookup x).getD nullV

/-- Successful output with exact heap and a defined return. -/
@[expose] def result (w : Args D) (zs : List (Val D)) (k : Outcome) (s : State D) :=
  k = .ok ∧ ∃ r, s.1.lookup "r" = some r ∧ On w.frame r zs s.2

/-- Figure 2f, lifted to every frame, including the empty frame. -/
@[expose] def prep (D : Decl) : Spec (Args D) (State D) where
  name := "prepend"
  pre w s := s.1 = entry ["a", "x"] ["r"] [w.x, w.y] ∧ On w.frame w.y w.ys s.2
  post k w := result w (w.x :: w.ys) k
  total := false
  measured := false

/-- Figure 2a with the complete x heap and any additional frame preserved. -/
@[expose] def rev (D : Decl) : Spec (Args D) (State D) where
  name := "reverse'"
  pre w s := s.1 = entry ["x", "y"] ["h","t","r"] [w.x, w.y] ∧
    Reads w.frame w.x w.xs ∧ On w.frame w.y w.ys s.2
  post k w := result w (Lists.concat (Lists.dagger w.xs) w.ys) k
  total := false
  measured := false

theorem no_leak {w : Args D} {zs} {s t b : State D}
    (hs : result w zs .ok s) (j : (resources D).join t b s)
    (ht : result w zs .ok t) : (resources D).empty b := by
  obtain ⟨_, r, hr, rs⟩ := hs
  obtain ⟨_, v, hv, rt⟩ := ht
  rw [j.1, hr] at hv
  cases hv
  exact full rs rt j.2.2

/-- Only the two example specifications are in scope. -/
@[expose] def engine (D : Decl) : Engine (Args D) (State D) :=
  ⟨resources D, insertSpec (fun f => f = prep D) (rev D),
    fun _ => False, fun _ => none, .ox⟩

/-- Two-cell implementation of the local contract. -/
@[expose] def prepend (D : Decl) : Cmd (Args D) (State D) :=
  .seq (.prim (allocate "r" (.lit (natV 2))))
    (.seq (.prim (atom (mutate (.var "r") (.var "a"))))
      (.prim (atom (mutate (.un succV (.var "r")) (.var "x")))))

theorem write_at {s : State D} {e rhs : PExp D} {i v old}
    (addr : e.eval s.1 = some (natV i)) (val : rhs.eval s.1 = some v)
    (cell : s.2.get i = some old) :
    mutate e rhs s = .ok (s.1, s.2.set i (some v)) := by
  simp [mutate, location, addr, val, natV, cell]

/-- Prepend is checked before the recursive function is introduced. -/
@[expose] def prepEngine (D : Decl) : Engine (Args D) (State D) :=
  {engine D with specs := insertSpec (fun _ => False) (prep D)}

theorem prep_verified :
    Verified (prepEngine D) (exactGuard _ _) (prep D) (prepend D) (fun s => s.1.lookup "r") := by
  apply wp_verified _ (fun _ _ _ _ => no_leak)
  rintro w ⟨s, m⟩ ⟨rfl, tail⟩
  rw [prepend, wp, wp]
  refine ⟨id, ?_⟩
  rintro k t ⟨p, step, fresh⟩
  let st := ("r", natV (D := D) p) :: entry ["a", "x"] ["r"] [w.x, w.y]
  change k = .ok ∧ t = (st, m.alloc p 2) at step
  obtain ⟨rfl, rfl⟩ := step
  refine ⟨rfl, ?_⟩
  rw [wp]
  apply wp_atom (t := (st, (m.alloc p 2).set p (some w.x)))
  · apply write_at (i := p) (old := nullV) rfl rfl
    simp [Mem.alloc, nullV]
  apply wp_atom (t := (st, push m p w.x w.y))
  · apply write_at (i := p+1) (old := nullV) (v := w.y) rfl rfl
    simp [Mem.set, Mem.alloc, nullV]
  exact ⟨rfl, rfl, natV p, rfl, .node tail (fresh 2 rfl)⟩

end Papers.arxiv_2611_28916.Examples.Framed
