module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.Bounded

public section

namespace Papers.derivative_guided_symbolic_execution.Linked.Bounded

open Papers.derivative_guided_symbolic_execution.Bounded

/-! Split initialization, config.ml:305–314, specialized to nextP in remove_buggy.
Partition a call by its effect on the last link at the first ghost. A successful
write sets the bit, an overwrite clears it, and other calls retain the bit.
Each symbolic path is a sequence of these tests, independent of a valuation. -/

/-- Three outgoing atoms, one for each possible update of the bit. -/
@[expose] def edges (old : Bool) : List (Option Bool × Bool) :=
  [(none, old), (some false, false), (some true, true)]

/-- The two independent last-write predicates used by the four getters. -/
inductive Field where
  | pointer
  | value

/-- A write to the selected store. -/
@[expose] def Field.write : Field → Nat → Nat → Call
  | .pointer => .put
  | .value => .store

/-- Classify one event against an arbitrary key and desired value. -/
@[expose] def Field.classify (f : Field) (k v : Nat) : Call → Option Bool
  | .put x y => match f with
    | .pointer => if x = k then some (decide (y = v)) else none
    | .value => none
  | .store x y => match f with
    | .pointer => none
    | .value => if x = k then some (decide (y = v)) else none
  | _ => none

/-- The two ghosts specify the required pointer at the start of remove. -/
@[expose] def label (s : Inputs) : Call → Option Bool := Field.pointer.classify s.a s.b

/-- Transition on one of the three labels. -/
@[expose] def move (old : Bool) (l : Option Bool) : Bool := l.getD old

/-- The graph is exactly the transition table of the bit update. -/
theorem edge_iff (b : Bool) (l : Option Bool) (u : Bool) :
    (l, u) ∈ edges b ↔ move b l = u := by
  cases l with
  | none => simp [edges, move, eq_comm]
  | some x => cases x <;> simp [edges, move, eq_comm]

/-- Enumerating a path gives precisely its computed last-write bit. -/
theorem walk_iff (p : List (Option Bool)) (b : Bool) :
    Walk edges false p b ↔ p.foldl move false = b := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | snoc _ e ih => rw [List.foldl_append, ih]; exact (edge_iff ..).mp e
  · rintro rfl
    rw [← List.reverse_reverse p]
    generalize p.reverse = q
    induction q with
    | nil => exact .nil
    | cons x q ih =>
      rw [List.reverse_cons, List.foldl_append]
      exact .snoc ih ((edge_iff ..).mpr rfl)

variable (f : Field) (k v : Nat)

/-- Calls that leave the field alone. -/
theorem unchanged (c : Call) :
    f.classify k v c = none ↔ ∀ u, c ≠ f.write k u := by
  cases f <;> cases c <;> simp [Field.classify, Field.write]

/-- Calls that establish the requested field. -/
theorem establishes (c : Call) :
    f.classify k v c = some true ↔ c = f.write k v := by
  cases f <;> cases c <;> simp [Field.classify, Field.write]

/-- The input bit survives iff the whole segment is untouched. Otherwise,
success needs a last matching write somewhere in this segment. -/
theorem scan (w : List Call) (b : Bool) :
    (w.map (f.classify k v)).foldl move b = true ↔
      (b = true ∧ ∀ c ∈ w, f.classify k v c = none) ∨
      ∃ u z, w = u ++ f.write k v :: z ∧ ∀ c ∈ z, f.classify k v c = none := by
  induction w generalizing b with
  | nil => simp
  | cons c w ih =>
    have split :
        (∃ u z, c :: w = u ++ f.write k v :: z ∧ ∀ e ∈ z, f.classify k v e = none) ↔
        (f.classify k v c = some true ∧ ∀ e ∈ w, f.classify k v e = none) ∨
        ∃ u z, w = u ++ f.write k v :: z ∧ ∀ e ∈ z, f.classify k v e = none := by
      rw [establishes]
      constructor
      · rintro ⟨_ | ⟨d, u⟩, v, h, k⟩
        · cases h; exact .inl ⟨rfl, k⟩
        · exact .inr ⟨u, v, (List.cons.inj h).2, k⟩
      · rintro (⟨rfl, k⟩ | ⟨u, v, h, k⟩)
        · exact ⟨[], w, rfl, k⟩
        · exact ⟨c :: u, v, congrArg (List.cons c) h, k⟩
    rw [split, List.map_cons, List.foldl_cons, ih, List.forall_mem_cons]
    cases f.classify k v c with
    | none => simp [move]
    | some a => cases a <;> simp [move]

/-- Execute the atom tests from the initially false bit. -/
@[expose] def Field.seen (g : Field) (x y : Nat) (w : List Call) : Bool :=
  (w.map (g.classify x y)).foldl move false

/-- A true final bit certifies the presence of a matching write in the input. -/
theorem contains_write {w : List Call} (h : f.seen k v w = true) : f.write k v ∈ w := by
  rcases (scan f k v w false).mp h with ⟨h, _⟩ | ⟨u, z, rfl, _⟩
  · cases h
  · simp

/-- The same bit machine implements both last-write expressions. -/
theorem seen_iff (x y : Inputs → Nat) (s : Inputs) (w : List Call) :
    f.seen (x s) (y s) w = true ↔
      ((RE.anyEvent.star.cat (event fun a => f.write (x a) (y a))).cat
        (RE.lit fun a c => ∀ n, c ≠ f.write (x a) n).star).lang s w := by
  rw [Field.seen, scan]
  constructor
  · rintro (⟨h, _⟩ | ⟨u, z, rfl, h⟩)
    · cases h
    · refine ⟨u ++ [f.write (x s) (y s)], z, by simp,
        ⟨u, _, rfl, (all_events _).mpr (fun _ _ => trivial), _, rfl, rfl⟩,
        (all_events _).mpr ?_⟩
      exact fun c m => (unchanged ..).mp (h c m)
  · rintro ⟨_, z, rfl, ⟨u, _, rfl, _, _, rfl, rfl⟩, h⟩
    exact .inr ⟨u, z, by simp, fun c m =>
      (unchanged f _ (y s) c).mpr ((all_events _).mp h c m)⟩

/-- Exact equivalence to the formalized regular expression for nextP. -/
theorem nextP (s : Inputs) (w : List Call) :
    Walk edges false (w.map (label s)) true ↔ pre.lang s w :=
  (walk_iff ..).trans (seen_iff .pointer Inputs.a Inputs.b s w)

/-- The nullable endpoints of the inclusive bounded prehistory search.
The continuation is the effect alone in this branch of the initializer. -/
@[expose] def prefixes (bound : Int) : List (List (Option Bool)) :=
  ((enumerate edges false 0 bound).filter Prod.snd).map Prod.fst

/-- A symbolic prefix describes all and only the admitted words in budget. -/
theorem prefixes_iff (bound : Int) (s : Inputs) (w : List Call) :
    w.map (label s) ∈ prefixes bound ↔ pre.lang s w ∧ (w.length : Int) ≤ bound := by
  constructor
  · intro h
    obtain ⟨⟨p, b⟩, m, eq⟩ := List.mem_map.mp h
    obtain ⟨e, k⟩ := List.mem_filter.mp m
    change b = true at k
    change p = w.map (label s) at eq
    subst b p
    obtain ⟨d, _, hi⟩ := (mem_iff ..).mp e
    exact ⟨(nextP ..).mp d, by simpa using hi⟩
  · rintro ⟨h, k⟩
    refine List.mem_map.mpr ⟨(_, true), List.mem_filter.mpr ⟨(mem_iff ..).mpr ?_, rfl⟩, rfl⟩
    exact ⟨(nextP ..).mpr h, by simp, by simpa using k⟩

end Papers.derivative_guided_symbolic_execution.Linked.Bounded
