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

public import Papers.derivative_guided_symbolic_execution.Control

public section

namespace Papers.derivative_guided_symbolic_execution

/-! HATch/data/ri/LinkedList_KVStore/{remove_buggy,lib_rty,automata_preds}.ml.
Executable reference semantics for the recursive branch. Pointer 0 and
natural equality instantiate null and element equality. Fuel here counts
entries into iter, not the artifact's normalized-expression reductions. -/

namespace Linked.Remove

open Linked.Bounded

/-- The latest write to a cell determines the unique legal return of a get. -/
@[expose] def update (f : Field) (k : Nat) (old : Option Nat) : Call → Option Nat
  | .put x y => match f with
    | .pointer => if x = k then some y else old
    | .value => old
  | .store x y => match f with
    | .value => if x = k then some y else old
    | .pointer => old
  | _ => old

/-- A missing cell has no legal get result. -/
@[expose] def lookup (f : Field) (k : Nat) (p : List Call) : Option Nat :=
  p.foldl (update f k) none

/-- Compute both reads and admissions without guessing a symbolic return. -/
theorem lookup_iff (f : Field) (k v : Nat) (p : List Call) :
    lookup f k p = some v ↔ f.seen k v p = true := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = l
  induction l with
  | nil => simp [lookup, Field.seen]
  | cons e l ih =>
    rw [List.reverse_cons]
    unfold lookup Field.seen at *
    simp only [List.foldl_append, List.map_append, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    cases e with
    | read | next => exact ih
    | put x y | store x y =>
      cases f <;> by_cases h : x = k <;>
        simp [Field.classify, update, move, h] at * <;> exact ih

/-- The absence of reads and an exhausted recursion budget are distinct. -/
inductive Result where
  | missing
  | exhausted
  | done (value : Nat) (emitted : List Call)

/-- Record events only on a completed path. -/
@[expose] def record (e : Call) : Result → Result
  | .done v w => .done v (e :: w)
  | .missing => .missing
  | .exhausted => .exhausted

/-- Iterate until the end, a missing cell, an element match or exhaustion.
The head is the result returned by the outer function after iteration. -/
@[expose] def walk (p : List Call) (hd target curr : Nat) : Nat → Result
  | 0 => .exhausted
  | fuel + 1 =>
    match lookup .pointer curr p with
    | none => .missing
    | some next =>
      record (.next curr next) <|
        if next = 0 then .done hd [] else
        match lookup .value next p with
        | none => .missing
        | some v =>
          record (.read next v) <|
            if v = target then
              match lookup .pointer next p with
              | none => .missing
              | some n => .done hd [.next next n, .put curr n]
            else walk p hd target next fuel

/-- The head-removal case returns the successor and does not update the store. -/
@[expose] def execute (p : List Call) (hd target fuel : Nat) : Result :=
  if hd = 0 then .done hd [] else
  match lookup .value hd p with
  | none => .missing
  | some v =>
    record (.read hd v) <|
      if v = target then
        match lookup .pointer hd p with
        | none => .missing
        | some next => .done next [.next hd next]
      else walk p hd target hd fuel

/-- Terminal rejection under the actual Figure 2b reading. -/
@[expose] def Fault (s : Inputs) : Result → Prop
  | .done _ w => ¬ diagram.lang s w
  | _ => False

private theorem read (s : Inputs) (x y : Nat) (r : Result) :
    Fault s (record (.read x y) r) ↔ Fault s r := by
  cases r <;> simp [Fault, record, diagram_cons, unlink, bad]

private theorem next (s : Inputs) (x y : Nat) (r : Result) :
    Fault s (record (.next x y) r) ↔ Fault s r := by
  cases r <;> simp [Fault, record, diagram_cons, unlink, bad]

private theorem nil_ok (s : Inputs) : diagram.lang s [] := .inr Many.nil

/-- Any failing iteration witnesses the shorter branch starting at its
current predecessor. Keep the original ghosts, target and entire prehistory. -/
theorem compress {bound : Int} {s : Inputs} {p : List Call} {hd curr old fuel : Nat}
    (ctx : pre.lang s p) (b : s.b ≠ 0) (hi : (p.length : Int) ≤ bound)
    (nonzero : curr ≠ 0) (value : lookup .value curr p = some old)
    (ne : old ≠ s.u) (badRun : Fault s (walk p hd s.u curr fuel)) :
    ∃ t, t.a = s.a ∧ t.b = s.b ∧ t.u = s.u ∧ check bound t p = true := by
  induction fuel generalizing curr old with
  | zero => cases badRun
  | succ n ih =>
    rw [walk] at badRun
    cases link : lookup .pointer curr p with
    | none => rw [link] at badRun; cases badRun
    | some j =>
      rw [link] at badRun
      simp only [next] at badRun
      by_cases null : j = 0
      · rw [ite_eq_left null] at badRun
        exact (badRun (nil_ok s)).elim
      rw [ite_eq_right null] at badRun
      cases v : lookup .value j p with
      | none => rw [v] at badRun; cases badRun
      | some u =>
        rw [v] at badRun
        simp only [read] at badRun
        by_cases eq : u = s.u
        · rw [ite_eq_left eq] at badRun
          cases succ : lookup .pointer j p with
          | none => rw [succ] at badRun; cases badRun
          | some k =>
            rw [succ] at badRun
            have violation : curr ≠ s.a ∧ k = s.b := by
              have conflict : ¬ (¬ bad s (.put curr k)) := by
                intro ok
                exact badRun ((diagram_cons ..).mpr (.inr ⟨by simp [bad],
                  (diagram_cons ..).mpr (.inr ⟨ok, nil_ok s⟩)⟩))
              refine ⟨fun eq => conflict ?_, ?_⟩
              · rintro ⟨x, h, same⟩
                exact h ((Call.put.inj same).1.symm.trans eq)
              · by_cases eq : k = s.b
                · exact eq
                · exact (conflict fun ⟨_, _, same⟩ => eq (Call.put.inj same).2).elim
            let t : Inputs := ⟨s.a, s.b, curr, j, k, s.u, old, u⟩
            have keep : pre.lang t p :=
              (seen_iff .pointer Inputs.a Inputs.b t p).mp
                ((seen_iff .pointer Inputs.a Inputs.b s p).mpr ctx)
            refine ⟨t, rfl, rfl, rfl, ?_⟩
            simp only [check, Bool.and_eq_true, decide_eq_true_eq, prefixes_iff, admits, violates]
            exact ⟨⟨⟨⟨keep, hi⟩, b, nonzero, ne, null, eq⟩,
              ⟨⟨(lookup_iff ..).mp value, (lookup_iff ..).mp link⟩,
                (lookup_iff ..).mp v⟩, (lookup_iff ..).mp succ⟩, violation⟩
        · rw [ite_eq_right eq] at badRun
          exact ih null v eq badRun

/-- Early return paths are safe. A violating call must enter the iterator. -/
theorem entered {bound : Int} {s : Inputs} {p : List Call} {fuel : Nat}
    (ctx : pre.lang s p) (b : s.b ≠ 0) (hi : (p.length : Int) ≤ bound)
    (h : Fault s (execute p s.n₀ s.u fuel)) :
    0 < fuel ∧ ∃ t, t.a = s.a ∧ t.b = s.b ∧ t.u = s.u ∧ check bound t p = true := by
  unfold execute at h
  split at h
  · exact (h (nil_ok s)).elim
  rename_i nz
  cases m : lookup .value s.n₀ p with
  | none => rw [m] at h; cases h
  | some v =>
    rw [m] at h
    simp only [read] at h
    split at h
    · cases k : lookup .pointer s.n₀ p with
      | none => rw [k] at h; cases h
      | some j =>
        rw [k] at h
        exact h.elim ((diagram_cons ..).mpr (.inr ⟨by simp [bad], nil_ok s⟩))
    · rename_i ne
      exact ⟨by cases fuel with
        | zero => cases h
        | succ => exact Nat.succ_pos _, compress ctx b hi nz m ne h⟩

/-- A checked short history executes with the exact expected read results.
All later iteration budgets give the same answer. -/
theorem expands {bound : Int} {s : Inputs} {p : List Call} (n : Nat)
    (h : check bound s p = true) :
    execute p s.n₀ s.u (n + 1) = .done s.n₀ (calls s) ∧
      Fault s (execute p s.n₀ s.u (n + 1)) := by
  obtain ⟨_, _, key, ret, _⟩ := (necessary h).1
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, admits, ← lookup_iff] at h
  obtain ⟨⟨⟨_, _, x, y, z, v⟩, ⟨⟨a, b⟩, c⟩, d⟩, _⟩ := h
  have eq : execute p s.n₀ s.u (n + 1) = .done s.n₀ (calls s) := by
    simp [execute, x, a, y, walk, b, z, c, v, d, record, calls]
  rw [eq]
  refine ⟨rfl, ?_⟩
  have conflict : bad s (.put s.n₀ s.n₂) := ⟨_, key, by rw [ret]⟩
  have keep : ¬ unlink s (.put s.n₀ s.n₂) := by
    rintro ⟨_, _, eq⟩
    exact key (Call.put.inj eq).1
  simp only [Fault, calls, diagram_cons]
  simp only [conflict, keep, not_true_eq_false, false_and, or_self]
  simp [unlink]

/-- Actual arguments and ghosts of remove. No proposed read results. -/
@[expose] def args (a b hd target : Nat) : Inputs := ⟨a, b, hd, 0, 0, target, 0, 0⟩

/-- An executable terminal check with separate append and iteration budgets.
The prehistory is one append. Every emitted event is a singleton append. -/
@[expose] def detect (bound : Int) (fuel a b hd target : Nat) (p : List Call) : Bool :=
  let s := args a b hd target
  decide (b ≠ 0 ∧ (p.length : Int) ≤ bound) &&
    SFA.accepts Contract.holds s Contract.before p &&
    match execute p hd target fuel with
    | .missing | .exhausted => false
    | .done _ w =>
      w.all (fun _ => decide (1 ≤ bound)) && !SFA.accepts Contract.holds s Contract.tail w

/-- Interpret an actual completed call against the source precondition and RI. -/
theorem detect_iff (bound : Int) (fuel a b hd target : Nat) (p : List Call) :
    detect bound fuel a b hd target p = true ↔
      let s := args a b hd target
      b ≠ 0 ∧ (p.length : Int) ≤ bound ∧ pre.lang s p ∧ Fault s (execute p hd target fuel) := by
  let s := args a b hd target
  simp only [detect, Bool.and_eq_true, decide_eq_true_eq, SFA.accepts_iff, Contract.context]
  constructor
  · rintro ⟨⟨⟨b, hi⟩, ctx⟩, no⟩
    refine ⟨b, hi, ctx, ?_⟩
    cases h : execute p hd target fuel with
    | missing | exhausted => rw [h] at no; cases no
    | done v w =>
      rw [h] at no
      simp [Fault, ← Contract.remainder, ← SFA.accepts_iff]
      simpa using (Bool.and_eq_true_iff.mp no).2
  · rintro ⟨ne, hi, ctx, fault⟩
    refine ⟨⟨⟨ne, hi⟩, ctx⟩, ?_⟩
    have need : 1 ≤ bound := by
      obtain ⟨_, t, _, _, _, yes⟩ := entered (s := s) ctx ne hi fault
      exact Int.le_trans (by decide) ((cutoff _).mp ⟨t, p, yes⟩)
    cases h : execute p hd target fuel with
    | missing | exhausted => rw [h] at fault; cases fault
    | done v w =>
      rw [h] at fault
      simp [need, ← Bool.not_eq_true, SFA.accepts_iff, Contract.remainder]
      exact fault

/-- A valuation computed solely from the two ghosts and the target.
Reserve a fresh head above both ghosts. For a null predecessor,
reserve a separate non-null middle node above the successor. -/
@[expose] def choose (a b target : Nat) : Inputs :=
  ⟨a, b, a + b + 2, if a = 0 then b + 1 else a, b, target, target + 1, target⟩

/-- Synthesize a head and concrete input history, then execute the actual
recursive call to validate the counterexample before returning it. -/
@[expose] def solve (bound : Int) (fuel a b target : Nat) : Option (Nat × List Call) :=
  let s := choose a b target
  let p := construct s
  if detect bound fuel a b s.n₀ target p then some (s.n₀, p) else none

private theorem chosen {bound : Int} {a b : Nat} (target : Nat) (ne : b ≠ 0)
    (hi : (if a = 0 then (5 : Int) else 4) ≤ bound) :
    let s := choose a b target
    Eligible s ∧ Bounded.search bound s = some (construct s) := by
  let s := choose a b target
  have valid : Eligible s := by
    refine ⟨ne, ⟨?_, Nat.succ_ne_self _, ?_, rfl⟩, ?_, rfl, ?_⟩
    all_goals simp only [s, choose] <;> (try split) <;> omega
  have len : (if s.n₁ = s.a then (4 : Int) else 5) ≤ bound := by
    by_cases h : a = 0 <;> simpa [s, choose, h] using hi
  exact ⟨valid, (threshold bound s).mpr ⟨valid, len⟩⟩

/-- The constructed input exposes a violation at the advertised budgets. -/
theorem produced {bound : Int} {fuel a b : Nat} (target : Nat) (ne : b ≠ 0)
    (pos : 0 < fuel) (hi : (if a = 0 then (5 : Int) else 4) ≤ bound) :
    let s := choose a b target
    detect bound fuel a b s.n₀ target (construct s) = true := by
  let s := choose a b target
  obtain ⟨valid, search⟩ := chosen target ne hi
  have h : check bound s (construct s) = true := by simpa [Bounded.search] using search
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  refine (detect_iff ..).mpr ⟨ne, (necessary h).2.2, ?_, ?_⟩
  · exact (produces valid).1
  · have k := (expands n h).2
    rw [(expands n h).1] at k
    change Fault _ (execute _ _ s.u _)
    rw [(expands n h).1]
    exact k

/-- Exact cutoff for arbitrary head and history. Holds at every recursion
depth, including fuel zero. Null successor ghosts violate the input contract. -/
theorem minimum (bound : Int) (fuel a b target : Nat) :
    (∃ hd p, detect bound fuel a b hd target p = true) ↔
      b ≠ 0 ∧ 0 < fuel ∧ (if a = 0 then (5 : Int) else 4) ≤ bound := by
  constructor
  · rintro ⟨hd, p, yes⟩
    obtain ⟨ne, hi, ctx, fault⟩ := (detect_iff ..).mp yes
    obtain ⟨pos, t, ha, _, _, check⟩ := entered ctx ne hi fault
    obtain ⟨valid, size, _⟩ := necessary check
    have nz := valid.2.1.2.2.1
    change t.a = a at ha
    refine ⟨ne, pos, ?_⟩
    unfold construct at size
    split at size <;> simp [four] at size <;> split <;> omega
  · rintro ⟨ne, pos, hi⟩
    exact ⟨_, _, produced target ne pos hi⟩

/-- Search succeeds exactly when some input triggers the fault. No read
results, head or prior word need be supplied to the solver. -/
theorem complete (bound : Int) (fuel a b target : Nat) :
    (solve bound fuel a b target).isSome = true ↔
      ∃ hd p, detect bound fuel a b hd target p = true := by
  constructor
  · dsimp only [solve]
    intro found
    split at found
    · rename_i isDetected
      exact ⟨_, _, isDetected⟩
    · cases found
  · intro h
    obtain ⟨ne, pos, hi⟩ := (minimum ..).mp h
    simp [solve, produced target ne pos hi]

/-- Any returned data replays concretely. -/
theorem sound {bound : Int} {fuel a b target hd : Nat} {p : List Call}
    (h : solve bound fuel a b target = some (hd, p)) :
    detect bound fuel a b hd target p = true := by
  dsimp only [solve] at h
  split at h
  · cases h
    assumption
  · cases h

/-- The ghost link is present even for inputs the solver did not construct.
With equal ghosts this is a self-link. With a null predecessor it is a
write at address zero. Neither case can simply be excluded by the checker. -/
theorem required_link {a b hd target : Nat} {p : List Call}
    (h : pre.lang (args a b hd target) p) : lookup .pointer a p = some b :=
  (lookup_iff ..).mpr ((seen_iff .pointer Inputs.a Inputs.b (args a b hd target) p).mpr h)

/-- Inspect the actual pointer cells of every successful solver result.
For distinct ghosts the segment has three distinct non-null nodes and
there is no further pointer write at the last node. Missing is not null. -/
theorem fresh_segment {bound : Int} {fuel a b target hd : Nat} {p : List Call}
    (different : a ≠ b) (h : solve bound fuel a b target = some (hd, p)) :
    ∃ mid, hd ≠ 0 ∧ mid ≠ 0 ∧ b ≠ 0 ∧ hd ≠ mid ∧ hd ≠ b ∧ mid ≠ b ∧
      lookup .pointer hd p = some mid ∧ lookup .pointer mid p = some b ∧
      lookup .pointer b p = none := by
  have nz := ((detect_iff ..).mp (sound h)).1
  dsimp only [solve] at h
  split at h
  · cases h
    refine ⟨(choose a b target).n₁, ?_⟩
    have high : a + b + 2 ≠ b :=
      Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_left b a)))
    by_cases ha : a = 0
    · subst a
      have top : b + 2 ≠ b := Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ _))
      simp [construct, choose, four, lookup, update, nz, Ne.symm nz, top,
        -Nat.add_eq_left, -Nat.right_eq_add]
    · have other : a + b + 2 ≠ a :=
        Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_add_right a b)))
      simp [construct, choose, four, lookup, update, ha, nz, different, other, high]
  · cases h

/-- Every reported violation has a direct witness on the same prehistory
and with the same ghosts and target. The initial head may change. -/
theorem direct {bound : Int} {fuel a b hd target : Nat} {p : List Call}
    (yes : detect bound fuel a b hd target p = true) :
    ∃ t, t.a = a ∧ t.b = b ∧ t.u = target ∧ Contract.query bound Contract.afterCall t p = true := by
  obtain ⟨ne, hi, ctx, fault⟩ := (detect_iff ..).mp yes
  obtain ⟨_, t, ha, hb, hu, h⟩ := entered ctx ne hi fault
  exact ⟨t, ha, hb, hu, (Contract.query_iff ..).mpr h⟩

/-- Concrete computations on both sides of the bound, including the alias
restriction and a recursive call that must traverse two links. -/
theorem examples :
    solve 3 1 1 2 4 = none ∧
    solve 4 1 1 2 4 = some (5, [.put 1 2, .store 5 5, .put 5 1, .store 1 4]) ∧
    solve 4 1 0 2 4 = none ∧
    solve 5 1 0 2 4 = some (4, [.put 0 2, .store 4 5, .put 4 3, .store 3 4, .put 3 2]) ∧
    let p : List Call := [.put 1 2, .store 3 5, .put 3 4, .store 4 5, .put 4 1, .store 1 4]
    execute p 3 4 1 = .exhausted ∧ detect 6 2 1 2 3 4 p = true ∧
    execute p 7 4 2 = .missing ∧ execute p 0 4 0 = .done 0 [] ∧
    execute p 1 4 0 = .done 2 [.read 1 4, .next 1 2] := by
  simp only [solve, detect, Contract.before_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Harness

/-- A result of the solver for arbitrary recursion gives a minimal history
and a typed core counterexample on the very same head, target and word.
The iteration bound and the core reduction count have different units. -/
theorem realized {bound : Int} {fuel a b target hd : Nat} {p : List Call}
    (h : solve bound fuel a b target = some (hd, p)) :
    let s := choose a b target
    hd = s.n₀ ∧
    (∀ hd' p', detect bound fuel a b hd' target p' = true → p.length ≤ p'.length) ∧
    execute p hd target fuel = .done hd (calls s) ∧
    (⟨finish, guard, result⟩ : Program.Node) ∈ Program.explore (Program.start harness) 50 ∧
    Contract.query bound Contract.afterCall s p = true ∧
    Contract.query bound Contract.wrapped s p = false ∧
    ∃ d, Search (Signature.Step api) .search prepared topPC
      ([], Signature.restrict api (pinned p.length conflict)) finish guard d ∧
      Program.Sorted [] finish (assign s) ∧ guard (assign s) ∧
      Accept d.1 (assign s) ((p ++ calls s).map pack) ∧ ¬ d.2.nu = true := by
  intro s
  obtain ⟨ne, pos, hi⟩ := (minimum bound fuel a b target).mp ⟨hd, p, sound h⟩
  have yes := produced target ne pos hi
  dsimp only [solve] at h
  rw [ite_eq_left yes] at h
  cases h
  have found := (chosen target ne hi).2
  have ok : check bound s (construct s) = true := by simpa [Bounded.search] using found
  refine ⟨rfl, ?_, ?_, Harness.observed (n := 50) (by decide) found⟩
  · intro hd' p' yes'
    obtain ⟨b', _, ctx, fail⟩ := (detect_iff ..).mp yes'
    have sameBound : detect (p'.length : Int) fuel a b hd' target p' = true :=
      (detect_iff ..).mpr ⟨b', Int.le_refl _, ctx, fail⟩
    have size := ((minimum ..).mp ⟨_, _, sameBound⟩).2.2
    by_cases eq : a = 0 <;> simp [construct, choose, eq, four] at size ⊢ <;> omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact (expands n ok).1

end Linked.Remove

end Papers.derivative_guided_symbolic_execution
