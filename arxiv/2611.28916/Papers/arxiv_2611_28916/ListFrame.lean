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

public import Papers.arxiv_2611_28916.Recursive

public section

namespace Papers.arxiv_2611_28916.Examples.Framed

open Enc Front Front.Linear Front.Data Limits

variable {D : Decl} {f h m : Mem D} {p : Nat} {a y : Val D} {ys : List (Val D)}

private theorem separated (u : Union f h m) (fr : Linear.Fresh m p 2) :
    Linear.Fresh h p 2 := by
  intro i hi hi'
  rcases u i with ⟨_, e⟩ | ⟨e, _⟩
  · exact e.symm.trans (fr i hi hi')
  · exact e

private theorem add (u : Union f h m) (fr : Linear.Fresh m p 2) :
    Union f (push h p a y) (push m p a y) := by
  intro i
  have blank : ∀ j, p ≤ j → j < p+2 → f.get j = none := by
    intro j l r
    rcases u j with ⟨e, _⟩ | ⟨_, e⟩
    · exact e
    · exact e.symm.trans (fr j l r)
  by_cases x : i = p
  · subst i; exact .inl ⟨blank _ (by omega) (by omega), head.trans head.symm⟩
  by_cases z : i = p+1
  · subst i; exact .inl ⟨blank _ (by omega) (by omega), link.trans link.symm⟩
  rw [outside i x z, outside i x z]
  exact u i

private theorem remove {b : Mem D} (u : Union f (push h p a y) b)
    (fr : Linear.Fresh h p 2) :
    ∃ m, Union f h m ∧ Linear.Fresh m p 2 ∧ b = push m p a y := by
  let m := (b.set p none).set (p+1) none
  have left : f.get p = none ∧ b.get p = some a := by
    rcases u p with ⟨e, eq⟩ | ⟨e, _⟩
    · exact ⟨e, eq.trans head⟩
    · rw [head] at e; contradiction
  have right : f.get (p+1) = none ∧ b.get (p+1) = some y := by
    rcases u (p+1) with ⟨e, eq⟩ | ⟨e, _⟩
    · exact ⟨e, eq.trans link⟩
    · rw [link] at e; contradiction
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    by_cases x : i = p
    · subst i
      exact .inl ⟨left.1, by simp [m, Mem.set, fr p (by omega) (by omega)]⟩
    by_cases z : i = p+1
    · subst i
      exact .inl ⟨right.1, by simp [m, Mem.set, fr (p+1) (by omega) (by omega)]⟩
    have step := u i
    rw [outside i x z] at step
    simpa [m, Mem.set, x, z] using step
  · intro i l r
    rcases (show i = p ∨ i = p+1 by omega) with rfl | rfl <;> simp [m, Mem.set]
  · apply Mem.ext
    intro i
    by_cases x : i = p
    · subst i; exact left.2.trans head.symm
    by_cases z : i = p+1
    · subst i; exact right.2.trans link.symm
    rw [outside i x z]
    simp [m, Mem.set, x, z]

/-- Framing is exactly separating conjunction with a local Figure 2d list.
The frame is recovered unchanged, including in the empty list case. -/
theorem split_iff :
    On f y ys m ↔ ∃ h, On (emptyMem D) y ys h ∧ Union f h m := by
  constructor
  · intro r
    induction r with
    | nil => exact ⟨_, .nil, fun _ => .inr ⟨rfl, rfl⟩⟩
    | node _ fr ih =>
      obtain ⟨_, tail, u⟩ := ih
      exact ⟨_, .node tail (separated u fr), add u fr⟩
  · rintro ⟨h, localList, u⟩
    induction localList generalizing m with
    | nil =>
      have e : m = f := by
        apply Mem.ext
        intro i
        rcases u i with ⟨e, eq⟩ | ⟨_, eq⟩
        · exact eq.trans e.symm
        · exact eq
      subst m
      exact .nil
    | node _ fr ih =>
      obtain ⟨_, j, fresh, rfl⟩ := remove u fr
      exact .node (ih j) fresh

/-- Figure 2a from the two *local* predicates. The same x heap can be
split off the return, and there is at least one successful execution. -/
theorem local_reverse {x xs} (left : On (emptyMem D) x xs f)
    (right : On (emptyMem D) y ys h) (j : Union f h m) :
    let s := (entry ["x","y"] ["h","t","r"] [x,y], m)
    (∃ b, Run (program D) none s (reverse D) .ok b) ∧
    ∀ k b, Run (program D) none s (reverse D) k b →
      k = .ok ∧ ∃ r t, b.1.lookup "r" = some r ∧ Union f t b.2 ∧
        On (emptyMem D) r (Lists.concat (Lists.dagger xs) ys) t := by
  obtain ⟨existsRun, all⟩ := reversal left.reads (split_iff.mpr ⟨_, right, j⟩)
  refine ⟨existsRun, ?_⟩
  intro k b run
  obtain ⟨ok, r, hr, cells⟩ := all k b run
  obtain ⟨t, out, join⟩ := split_iff.mp cells
  exact ⟨ok, r, t, hr, join, out⟩

/-- The exact one-node input of the failed whole-state verification now returns. -/
theorem one_node (a : Val D) : ∃ b, Run (program D) none (oneNode a) (reverse D) .ok b := by
  have r : Reads (oneNode a).2 (natV 5) [a] := .node (t := nullV) rfl rfl .nil
  exact runs r .nil

end Papers.arxiv_2611_28916.Examples.Framed
