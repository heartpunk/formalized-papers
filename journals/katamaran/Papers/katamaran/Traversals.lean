module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Foreign

/-! # Remaining linked-list operations in Table 1
The successful concrete call graphs follow v3 test/LinkedList.v:187–240.
No ghost list, footprint or bound is an input to any of the graphs.
The contracts at lines 449–489 are proved directly on finite heaps.
-/

public section

namespace Papers.katamaran.LinkedLists

open Foreign

variable {h t : Memory} {p q r : Link} {xs ys : List Int} {ps qs : List Ptr}

/-- Length reads the link before recursion and adds one on return. -/
inductive Length (h : Memory) : Link → Int → Prop where
  | nil : Length h (.inr ()) 0
  | cons {a : Ptr} {n : Link} {i : Int} (read : run h (.snd a) = some (n, h))
      (tail : Length h n i) : Length h (.inl a) (1 + i)

/-- Copy allocates on the way back from the recursive call. -/
inductive Copy (h : Memory) : Link → Memory → Link → Prop where
  | nil : Copy h (.inr ()) h (.inr ())
  | cons {a b : Ptr} {x : Int} {n z : Link} {m t : Memory}
      (head : run h (.fst a) = some (x, h)) (next : run h (.snd a) = some (n, h))
      (tail : Copy h n m z) (alloc : run m (.mkcons (x, z)) = some (b, t)) :
      Copy h (.inl a) t (.inl b)

/-- Reverse updates the current cell before recursing on its original link. -/
inductive ReverseLoop : Memory → Link → Link → Memory → Link → Prop where
  | nil (h : Memory) (q : Link) : ReverseLoop h (.inr ()) q h q
  | cons {h m t : Memory} {a : Ptr} {n q r : Link}
      (read : run h (.snd a) = some (n, h))
      (write : run h (.setsnd a q) = some ((), m))
      (tail : ReverseLoop m n (.inl a) t r) : ReverseLoop h (.inl a) q t r

/-- The outer call starts with an empty accumulator. -/
abbrev Reverse (h : Memory) (p : Link) := ReverseLoop h p (.inr ())

theorem length_contract (l : ListAt h p xs ps) : Length h p xs.length := by
  induction l with
  | nil => exact .nil
  | cons a _ _ ih =>
    rw [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_comm]
    exact .cons (by simp [run, (snd_contract a).1]) ih

theorem Length.unique {i j : Int} (a : Length h p i) (b : Length h p j) : i = j := by
  induction a generalizing j with
  | nil => cases b; rfl
  | cons e _ ih =>
    cases b with
    | cons f u =>
      rw [e] at f
      cases f
      rw [ih u]

private theorem occupied (l : ListAt h p xs ps) (a : Ptr) (mem : a ∈ ps) :
    h.get a ≠ none := by
  induction l with
  | nil => cases mem
  | cons head _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [show _ = some _ from head]; simp
    · exact ih rest

/-- Freshly allocated cells were all free on entry. Framing therefore preserves
the original list and every allocated cell, including unreachable garbage. -/
theorem copy_build (l : ListAt h p xs ps) :
    ∃ t r qs, Copy h p t r ∧ ListAt t r xs qs ∧ Outside h t qs ∧
      ∀ a ∈ qs, h.get a = none := by
  induction l with
  | nil => exact ⟨_, _, [], .nil, .nil, fun _ _ => rfl, by simp⟩
  | @cons a x n xs ps head _ _ ih =>
    obtain ⟨m, z, bs, call, tail, frame, fresh⟩ := ih
    have hole := (allocates m (x, z)).1
    have sep : free m ∉ bs := fun mem => occupied tail _ mem hole
    have keep := put_frame m (free m) (x, z)
    have rest := tail.frame (qs := [free m]) (by
      intro i hi
      simp only [List.mem_singleton]
      exact fun e => sep (e ▸ hi)) keep
    refine ⟨_, _, free m :: bs, .cons (x := x) (by simp [run, (fst_contract head).1])
      (by simp [run, (snd_contract head).1]) call rfl,
      .cons (put_pair ..) sep rest, ?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons, not_or] at hi
      exact (keep i (by simpa using hi.1)).trans (frame i hi.2)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact (frame _ sep).symm.trans hole
      · exact fresh _ mem

theorem copy_contract (l : ListAt h p xs ps) :
    ∃ t r qs, Copy h p t r ∧ ListAt t p xs ps ∧ ListAt t r xs qs ∧ Apart ps qs := by
  obtain ⟨m, z, bs, call, tail, frame, fresh⟩ := copy_build l
  have sep : Apart ps bs := fun a mem other => occupied l a mem (fresh a other)
  exact ⟨_, _, _, call, l.frame sep frame, tail, sep⟩

/-- The pointer order reverses as well as the data. Only the first footprint
can change. The second list is the accumulator. -/
theorem loop_contract (l : ListAt h p xs ps) (a : ListAt h q ys qs) (sep : Apart ps qs) :
    ∃ t r, ReverseLoop h p q t r ∧ ListAt t r (xs.reverse ++ ys) (ps.reverse ++ qs) ∧
      Outside h t ps := by
  induction xs generalizing h p ps q ys qs with
  | nil => cases l; exact ⟨_, _, .nil _ _, a, fun _ _ => rfl⟩
  | cons x xs ih =>
    cases l with
    | @cons b _ n _ ps head fresh tail =>
      have keep := put_frame h b (x, q)
      have dis := sep b List.mem_cons_self
      have acc := a.frame (qs := [b]) (by
        intro i hi
        simp only [List.mem_singleton]
        exact fun e => dis (e ▸ hi)) keep
      have left := tail.frame (qs := [b]) (by
        intro i hi
        simp only [List.mem_singleton]
        exact fun e => fresh (e ▸ hi)) keep
      have apart : Apart ps (b :: qs) := by
        intro i hi mem
        rcases List.mem_cons.mp mem with rfl | ht
        · exact fresh hi
        · exact sep i (List.mem_cons_of_mem b hi) ht
      obtain ⟨t, r, call, result, frame⟩ :=
        ih left (.cons (put_pair ..) dis acc) apart
      refine ⟨t, r, .cons (by simp [run, (snd_contract head).1])
        (by simp [run, setsnd, show _ = some _ from head]) call, by simpa using result, ?_⟩
      intro i hi
      simp only [List.mem_cons, not_or] at hi
      exact (frame i hi.2).trans (keep i (by simpa using hi.1))

theorem reverse_contract (l : ListAt h p xs ps) :
    ∃ t r, Reverse h p t r ∧ ListAt t r xs.reverse ps.reverse ∧ Outside h t ps := by
  obtain ⟨m, z, call, post, frame⟩ := loop_contract l .nil (by simp [Apart])
  exact ⟨_, _, call, by simpa using post, frame⟩

theorem Copy.unique {m : Memory} {z : Link}
    (a : Copy h p t r) (b : Copy h p m z) : t = m ∧ r = z := by
  induction a generalizing m z with
  | nil => cases b; exact ⟨rfl, rfl⟩
  | cons head next _ alloc ih =>
    cases b with
    | cons f g u v =>
      rw [head] at f
      cases f
      rw [next] at g
      cases g
      obtain ⟨rfl, rfl⟩ := ih u
      rw [alloc] at v
      cases v
      exact ⟨rfl, rfl⟩

theorem ReverseLoop.unique {m : Memory} {z : Link}
    (a : ReverseLoop h p q t r) (b : ReverseLoop h p q m z) : t = m ∧ r = z := by
  induction a generalizing m z with
  | nil => cases b; exact ⟨rfl, rfl⟩
  | cons read write _ ih =>
    cases b with
    | cons f g u =>
      rw [read] at f
      cases f
      rw [write] at g
      cases g
      exact ih u

end Papers.katamaran.LinkedLists
