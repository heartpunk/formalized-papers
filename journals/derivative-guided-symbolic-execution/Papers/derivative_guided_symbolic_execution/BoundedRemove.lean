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

public import Papers.derivative_guided_symbolic_execution.BoundedLinked

public section

namespace Papers.derivative_guided_symbolic_execution.Linked.Bounded

open Harness

/-- Reading the two fields never overwrites a prior write. -/
theorem read_only (f : Field) (k v : Nat) (p : List Call) (x y : Nat) :
    f.seen k v (p ++ [.read x y]) = f.seen k v p ∧
    f.seen k v (p ++ [.next x y]) = f.seen k v p := by
  simp only [Field.seen, List.map_append, List.foldl_append]
  exact ⟨rfl, rfl⟩

/-- The four admissions on the selected branch. -/
@[expose] def admits (s : Inputs) (p : List Call) : Bool :=
  Field.value.seen s.n₀ s.u₀ p && Field.pointer.seen s.n₀ s.n₁ p &&
  Field.value.seen s.n₁ s.u₁ p && Field.pointer.seen s.n₁ s.n₂ p

private theorem emit_iff (r : R) (f : Inputs → Call) (s : Inputs) (p : List Call) :
    (r.cat (event f)).lang s (p ++ [f s]) ↔ r.lang s p := by
  constructor
  · intro h
    obtain ⟨u, eq, k⟩ := last_event h
    have same := congrArg List.reverse eq
    simp at same
    rwa [same]
  · intro h
    exact ⟨_, _, rfl, h, _, rfl, rfl⟩

private theorem after_iff (r t : R) (f : Inputs → Call) (s : Inputs) (p : List Call) :
    (after r t f).lang s (p ++ [f s]) ↔ r.lang s p ∧ t.lang s p :=
  emit_iff (r.meet t) f s p

/-- Every admission is checked at its real program point. Reading only affects
the trace, so all four scans can use the same input history. -/
theorem admits_iff (s : Inputs) (p : List Call) :
    history.lang s (p ++ calls s) ↔ pre.lang s p ∧ admits s p = true := by
  have snoc : p ++ calls s =
      ((((p ++ [.read s.n₀ s.u₀]) ++ [.next s.n₀ s.n₁]) ++ [.read s.n₁ s.u₁]) ++
        [.next s.n₁ s.n₂]) ++ [.put s.n₀ s.n₂] := by simp [calls]
  have storedTest (x y : Inputs → Nat) (w : List Call) :
      (stored x y).lang s w ↔ Field.value.seen (x s) (y s) w = true :=
    (seen_iff .value x y s w).symm
  have linkTest (x y : Inputs → Nat) (w : List Call) :
      (linked x y).lang s w ↔ Field.pointer.seen (x s) (y s) w = true :=
    (seen_iff .pointer x y s w).symm
  rw [snoc, history, emit_iff, after_iff, after_iff, after_iff, after_iff]
  simp only [storedTest, linkTest, (read_only ..).1, (read_only ..).2,
    admits, Bool.and_eq_true, and_assoc]

/-- Test the Figure 2b effect on exactly the five emitted calls. -/
@[expose] def violates (s : Inputs) : Bool := decide (s.n₀ ≠ s.a ∧ s.n₂ = s.b)

/-- No other call on the execution branch can change the effect to rejection. -/
theorem violates_iff (s : Inputs) :
    violates s = true ↔ ¬ (checkEffect conflict).lang (assign s) ((calls s).map encode) := by
  rw [effects.1 s (calls s), at_call]
  simp [violates, bad]
  constructor
  · exact fun ⟨a, b⟩ => ⟨_, a, rfl, b⟩
  · rintro ⟨_, a, rfl, b⟩; exact ⟨a, b⟩

/-- The split initializer, four reads and terminal test for a proposed valuation
and prefix. The ghost precondition in remove_buggy.ml includes b ≠ null. -/
@[expose] def check (bound : Int) (s : Inputs) (p : List Call) : Bool :=
  decide (p.map (label s) ∈ prefixes bound) &&
  decide (s.b ≠ 0 ∧ s.n₀ ≠ 0 ∧ s.u₀ ≠ s.u ∧ s.n₁ ≠ 0 ∧ s.u₁ = s.u) &&
  admits s p && violates s

/-- Exact validation against the computed terminal state, its typed assignment
and the Figure 2b effect at the real call boundary. -/
theorem check_iff (bound : Int) (s : Inputs) (p : List Call) :
    check bound s p = true ↔
      (p.length : Int) ≤ bound ∧ s.b ≠ 0 ∧ Program.Sorted [] finish (assign s) ∧
      guard (assign s) ∧ result.lang (assign s) ((p ++ calls s).map encode) ∧
      ¬ (checkEffect conflict).lang (assign s) ((calls s).map encode) := by
  rw [history_iff s _, admits_iff, (assigned s).2, ← violates_iff]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, prefixes_iff, condition]
  constructor
  · rintro ⟨⟨⟨⟨ctx, hi⟩, b, c⟩, a⟩, v⟩
    exact ⟨hi, b, (assigned s).1, c, ⟨ctx, a⟩, v⟩
  · rintro ⟨hi, b, _, c, ⟨ctx, a⟩, v⟩
    exact ⟨⟨⟨⟨ctx, hi⟩, b, c⟩, a⟩, v⟩

/-- A single key has at most one last-written value in a field. -/
theorem unique (f : Field) (k a b : Nat) (p : List Call)
    (ha : f.seen k a p = true) (hb : f.seen k b p = true) : a = b := by
  rw [← List.reverse_reverse p] at ha hb
  generalize p.reverse = q at ha hb
  induction q with
  | nil => cases ha
  | cons c q ih =>
    simp only [List.reverse_cons, Field.seen, List.map_append, List.map_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ha hb
    cases c with
    | read | next => exact ih ha hb
    | put x y | store x y =>
      cases f <;> by_cases eq : x = k <;>
        simp [Field.classify, move, eq] at ha hb <;>
        first | exact ha.symm.trans hb |
          apply ih <;> first | simpa [Field.seen, move] using ha |
            simpa [Field.seen, move] using hb

/-- Distinct required events have to fit in the input history, regardless of
the order of its writes and the multiplicity of other events. -/
private theorem fits {α : Type} {xs ys : List α}
    (nd : xs.Nodup) (mem : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (mem x List.mem_cons_self)
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have small : xs.length ≤ (u ++ v).length := by
      apply ih rest
      intro y hy
      rcases List.mem_append.mp (mem y (List.mem_cons_of_mem _ hy)) with a | b
      · exact List.mem_append.mpr (.inl a)
      rcases List.mem_cons.mp b with rfl | h
      · exact (fresh hy).elim
      · exact List.mem_append.mpr (.inr h)
    simp only [List.length_append, List.length_cons] at small ⊢
    omega

/-- Required assignments when the last read of next can reuse the ghost link. -/
@[expose] def four (s : Inputs) : List Call :=
  [.put s.a s.b, .store s.n₀ s.u₀, .put s.n₀ s.n₁, .store s.n₁ s.u₁]

/-- Otherwise set up the second next pointer separately. -/
@[expose] def construct (s : Inputs) : List Call :=
  if s.n₁ = s.a then four s else four s ++ [.put s.n₁ s.n₂]

/-- Necessary conditions on the ghosts, branch choices and final write. -/
@[expose] def Eligible (s : Inputs) : Prop :=
  s.b ≠ 0 ∧ condition s ∧ s.n₀ ≠ s.a ∧ s.n₂ = s.b ∧ s.n₀ ≠ s.n₁

/-- Necessity for every accepted prehistory, with the tighter bound when
the ghost predecessor and the removed node are distinct. -/
theorem necessary {bound : Int} {s : Inputs} {p : List Call} (h : check bound s p = true) :
    Eligible s ∧ (construct s).length ≤ p.length ∧ (p.length : Int) ≤ bound := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, prefixes_iff, admits,
    violates] at h
  obtain ⟨⟨⟨⟨ctx, hi⟩, b, n, ne, m, val⟩, ⟨⟨a, c⟩, d⟩, e⟩, key, bad⟩ := h
  have distinct : s.n₀ ≠ s.n₁ := by
    intro eq
    rw [eq] at a
    exact ne ((unique .value _ _ _ _ a d).trans val)
  refine ⟨⟨b, ⟨n, ne, m, val⟩, key, bad, distinct⟩, ?_, hi⟩
  have ghost : Call.put s.a s.b ∈ p :=
    contains_write .pointer _ _ ((walk_iff ..).mp ((nextP ..).mpr ctx))
  have one : Call.store s.n₀ s.u₀ ∈ p := contains_write .value _ _ a
  have two : Call.put s.n₀ s.n₁ ∈ p := contains_write .pointer _ _ c
  have three : Call.store s.n₁ s.u₁ ∈ p := contains_write .value _ _ d
  have last : Call.put s.n₁ s.n₂ ∈ p := contains_write .pointer _ _ e
  apply fits
  · unfold construct
    split
    · simp [four, Ne.symm key, distinct]
    · rename_i hne
      simp [four, Ne.symm key, distinct, Ne.symm hne]
  · intro x hx
    unfold construct at hx
    split at hx
    · simp [four] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · simp [four] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Canonical histories meet every last-write requirement simultaneously. -/
theorem produces {s : Inputs} (h : Eligible s) :
    pre.lang s (construct s) ∧ admits s (construct s) = true := by
  obtain ⟨_, _, key, bad, distinct⟩ := h
  rw [← nextP, walk_iff]
  unfold construct
  split <;>
    simp [four, label, admits, Field.seen, Field.classify, move, Ne.symm key,
      Ne.symm distinct, *]

/-- Executable bounded search supplies a shortest prehistory, without requiring
the caller to select the satisfying sequence of atoms. -/
@[expose] def search (bound : Int) (s : Inputs) : Option (List Call) :=
  if check bound s (construct s) then some (construct s) else none

/-- Exact per-assignment threshold. Only when the second node is the
ghost predecessor can its successor be read from the same last write. -/
theorem threshold (bound : Int) (s : Inputs) :
    search bound s = some (construct s) ↔
      Eligible s ∧ (if s.n₁ = s.a then (4 : Int) else 5) ≤ bound := by
  have size : ((construct s).length : Int) = if s.n₁ = s.a then 4 else 5 := by
    unfold construct
    split <;> simp [four]
  rw [← size]
  constructor
  · intro h
    have h' : check bound s (construct s) = true := by simpa [search] using h
    exact ⟨(necessary h').1, (necessary h').2.2⟩
  · rintro ⟨valid, len⟩
    have ⟨ctx, a⟩ := produces valid
    obtain ⟨b, ⟨n, ne, m, val⟩, key, bad, _⟩ := valid
    simp [search, check, prefixes_iff, ctx, len, b, n, ne, m, val, a, violates, key, bad]

/-- Completeness and minimum length over every proposed history. -/
theorem shortest (bound : Int) (s : Inputs) :
    (∃ p, check bound s p = true) ↔
      search bound s = some (construct s) ∧
      ∀ p, check bound s p = true → (construct s).length ≤ p.length := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨valid, size, hi⟩ := necessary h
    refine ⟨(threshold ..).mpr ⟨valid, ?_⟩, fun _ hp => (necessary hp).2.1⟩
    unfold construct at size
    split at size <;> simp [four, *] at size ⊢ <;> omega
  · rintro ⟨h, _⟩
    exact ⟨construct s, by simpa [search] using h⟩

/-- No smaller budget admits a violating execution on this branch, even
if the caller can choose the valuation. The positive witness uses four writes. -/
theorem cutoff (bound : Int) :
    (∃ s p, check bound s p = true) ↔ 4 ≤ bound := by
  constructor
  · rintro ⟨s, p, h⟩
    obtain ⟨_, size, hi⟩ := necessary h
    unfold construct at size
    split at size <;> simp [four] at size <;> omega
  · intro h
    have valid : Eligible witness := by simp [Eligible, witness, condition]
    have yes := (threshold bound witness).mpr ⟨valid, h⟩
    exact ⟨witness, (shortest bound witness).mpr ⟨yes, fun _ hp => (necessary hp).2.1⟩⟩

/-- Kernel reduction of the entire search at the two sides of the cutoff. -/
theorem run :
    search 3 witness = none ∧ search 4 witness = some (path.take 4) := by
  exact ⟨rfl, rfl⟩

open Program

/-- Connect every returned prefix to the executed program and the typed
derivative search. Fixing the caller's cut exposes a violation that both
whole-word checks miss. This does not bound the core program reduction count. -/
theorem found {bound : Int} {s : Inputs} {p : List Call} (h : search bound s = some p) :
    let σ := assign s
    let w := (p ++ calls s).map encode
    (p.length : Int) ≤ bound ∧ s.b ≠ 0 ∧ terminal finish ∧
    Naive Step (start harness) topPC .eps finish guard result ∧
    result.lang σ w ∧ (contextRE.cat (checkEffect detach)).lang σ w ∧
    (contextRE.cat (checkEffect conflict)).lang σ w ∧
    ¬ (pinned p.length conflict).lang σ w ∧
    ∃ d, Search Step .search prepared topPC ([], pinned p.length conflict) finish guard d ∧
      Sub d.1 result ∧ (¬ d.2.nu = true) ∧ Sorted [] finish σ ∧ guard σ ∧ Accept d.1 σ w := by
  have good : check bound s p = true := by
    unfold search at h
    split at h
    · cases h; assumption
    · cases h
  obtain ⟨hi, ghost, sorted, pc, word, reject⟩ := (check_iff ..).mp good
  have ctx : Harness.Matches pre contextRE := link (fun _ => rfl) (fun _ => rfl)
  have past := (ctx s p).mpr (((admits_iff ..).mp ((history_iff ..).mp word)).1)
  have fail : ¬ (pinned p.length conflict).lang (assign s) ((p ++ calls s).map encode) := by
    rw [List.map_append]
    have pin := pinned_iff (assign s) (p.map encode) ((calls s).map encode) conflict past
    rw [List.length_map] at pin
    exact mt pin.mp reject
  obtain ⟨a, b⟩ := both_accept _ _ word
  exact ⟨hi, ghost, ⟨_, rfl⟩, execute, word, a, b, fail,
    typed_complete_from .search run_body ⟨sorted, pc⟩ word fail⟩

end Papers.derivative_guided_symbolic_execution.Linked.Bounded
