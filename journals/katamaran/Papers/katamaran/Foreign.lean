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

public import Papers.katamaran.ListModel

/-! # Linked-list foreign calls with explicit errors
Independent translation of v3 test/LinkedList.v:255–309. Choose the first
free nonnegative integer as an implementation of fresh allocation. The
artifact does not require unchanged memory on error.
-/

public section

namespace Papers.katamaran.LinkedLists.Foreign

/-- A candidate in a fixed finite memory. -/
structure Cursor (h : Memory) where
  /-- Next address to inspect. -/
  index : Nat

variable {h : Memory}

theorem stops (h : Memory) :
    WellFounded (fun y x : Cursor h =>
      y.index = x.index + 1 ∧ h.get x.index ≠ none) := by
  obtain ⟨n, bound⟩ := h.finite
  have aux (k : Nat) (x : Cursor h) (le : n ≤ x.index + k) :
      Acc (fun y x : Cursor h => y.index = x.index + 1 ∧ h.get x.index ≠ none) x := by
    induction k generalizing x with
    | zero =>
      constructor
      intro y e
      exact False.elim (e.2 (bound x.index (by simpa using le)))
    | succ k ih =>
      constructor
      rintro y ⟨eq, _⟩
      exact ih y (by omega)
  exact ⟨fun x => aux n x (by omega)⟩

/-- An occupied address permits a step to its successor. -/
local instance : WellFoundedRelation (Cursor h) :=
  ⟨_, stops h⟩

/-- Search until the first hole. The finite-support proof justifies termination
without asking the caller to provide a bound. -/
@[expose] def seek (c : Cursor h) :
    {n : Nat // h.get n = none ∧ c.index ≤ n ∧
      ∀ i : Nat, c.index ≤ i → i < n → h.get i ≠ none} :=
  if e : h.get c.index = none then
    ⟨c.index, e, Nat.le_refl _, fun _ a b => False.elim (by omega)⟩
  else
    let r := seek ⟨c.index + 1⟩
    ⟨r.val, r.property.1, Nat.le_trans (Nat.le_succ _) r.property.2.1, by
      intro i lo hi
      by_cases eq : i = c.index
      · exact eq.symm ▸ e
      · exact r.property.2.2 i (show c.index + 1 ≤ i by omega) hi⟩
termination_by c
decreasing_by exact ⟨trivial, e⟩

/-- A deterministic fresh address for this Lean implementation. -/
@[expose] def free (m : Memory) : Ptr := (seek (h := m) ⟨0⟩).val

theorem allocates (m : Memory) (v : Cell) :
    Mkcons m v.1 v.2 (free m) (m.put (free m) v) :=
  ⟨(seek (h := m) ⟨0⟩).property.1, rfl⟩

/-- The four active primitives. Fig. 16's setfst is absent from v3. -/
inductive Op : Type → Type where
  | mkcons (v : Cell) : Op Ptr
  | fst (p : Ptr) : Op Int
  | snd (p : Ptr) : Op Link
  | setsnd (p : Ptr) (q : Link) : Op Unit

variable {A : Type}

/-- A successful result includes the updated memory. A fault has no poststate. -/
@[expose] def run (m : Memory) : {A : Type} → Op A → Option (A × Memory)
  | _, .mkcons v => some (free m, m.put (free m) v)
  | _, .fst p => (fst m p).map fun x => (x, m)
  | _, .snd p => (snd m p).map fun q => (q, m)
  | _, .setsnd p q => (setsnd m p q).map fun t => ((), t)

/-- The error branch constrains only the result. -/
@[expose] def call (m : Memory) (op : Op A) (r : String ⊕ A) (t : Memory) : Prop :=
  match run m op with
  | none => r = .inl "Invalid pointer"
  | some (v, n) => r = .inr v ∧ t = n

theorem progress (m : Memory) (op : Op A) : ∃ t r, call m op r t := by
  unfold call
  cases run m op with
  | none => exact ⟨m, _, rfl⟩
  | some z => exact ⟨z.2, _, rfl, rfl⟩

theorem invalid (m t : Memory) (p : Ptr) (q : Link) (e : m.get p = none) :
    call m (.fst p) (.inl "Invalid pointer") t ∧
    call m (.snd p) (.inl "Invalid pointer") t ∧
    call m (.setsnd p q) (.inl "Invalid pointer") t := by
  simp [call, run, fst, snd, setsnd, e]

theorem success (m t : Memory) (op : Op A) (v : A) :
    call m op (.inr v) t ↔ run m op = some (v, t) := by
  unfold call
  cases run m op with
  | none => simp
  | some z => cases z; simp [eq_comm]

open AppendVC

theorem read_iff (m t : Memory) (p : Ptr) (v : Link) :
    call m (.snd p) (.inr v) t ↔ program.foreign Name.snd p ((), m) v ((), t) := by
  rw [success]
  change (snd m p).map (fun q => (q, m)) = some (v, t) ↔ snd m p = some v ∧ ((), t) = ((), m)
  cases snd m p <;> simp [eq_comm]

theorem write_iff (m t : Memory) (p : Ptr) (q : Link) :
    call m (.setsnd p q) (.inr ()) t ↔
      program.foreign Name.setsnd (p, q) ((), m) () ((), t) := by
  rw [success]
  change (setsnd m p q).map (fun n => ((), n)) = some ((), t) ↔ setsnd m p q = some t
  cases setsnd m p q <;> simp

end Papers.katamaran.LinkedLists.Foreign
