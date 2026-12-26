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

public import Papers.derivative_guided_symbolic_execution.Contract

public section

namespace Papers.derivative_guided_symbolic_execution

namespace Linked.Contract

/-- Joint truth partition of the four event predicates. -/
inductive Letter where
  | same
  | replace
  | conflict
  | other
  deriving DecidableEq

/-- No event is discarded, including calls on keys unrelated to the ghosts. -/
@[expose] def letter (s : Inputs) : Call → Letter
  | .put k v =>
    if k = s.a then (if v = s.b then .same else .replace)
    else if v = s.b then .conflict else .other
  | _ => .other

/-- Every abstract letter is realizable, without a distinctness assumption on a,b. -/
@[expose] def realize (s : Inputs) : Letter → Call
  | .same => .put s.a s.b
  | .replace => .put s.a (s.b + 1)
  | .conflict => .put (s.a + 1) s.b
  | .other => .read s.a s.u

/-- The enumerator does not generate spurious preconditions through empty atoms. -/
theorem realizable (s : Inputs) (p : List Letter) :
    (p.map (realize s)).map (letter s) = p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [letter, realize, ih, -List.map_map]

/-- Test an event name on its partition cell. -/
@[expose] def test : Name → Unit → Letter → Bool
  | .hit, _, l => decide (l = .same)
  | .key, _, l => decide (l = .same ∨ l = .replace)
  | .clash, _, l => decide (l = .conflict)
  | .detach, _, l => decide (l = .replace)

/-- The corresponding concrete tests. -/
@[expose] def holds (n : Name) (s : Inputs) (e : Call) : Bool :=
  test n () (letter s e)

/-- Every derivative factors through the partition, even on complements. -/
theorem quotient (s : Inputs) (r : SFA Name) (p : List Call) :
    SFA.scan test () r (p.map (letter s)) = SFA.scan holds s r p := by
  have one (e : Call) (t : SFA Name) :
      SFA.step test () (letter s e) t = SFA.step holds s e t := by
    induction t <;> simp [SFA.step, holds, *] <;> rfl
  induction p generalizing r with
  | nil => rfl
  | cons e p ih =>
    change SFA.scan test () (SFA.step test () (letter s e) r) (p.map (letter s)) = _
    rw [one, ih]
    rfl

private theorem atom (n : Name) (l : Lit Inputs Call)
    (h : ∀ s e, holds n s e = true ↔ l s e) :
    ((SFA.atom n).denote holds) = RE.lit l := by
  exact congrArg RE.lit (funext fun s => funext fun e => propext (h s e))

private theorem except (n : Name) (l : Lit Inputs Call)
    (h : ∀ s e, (¬ holds n s e = true) ↔ l s e) :
    ((SFA.any.diff (.atom n)).denote holds).lang = (RE.lit l).lang := by
  funext s w
  apply propext
  constructor
  · rintro ⟨⟨e, rfl, _⟩, no⟩
    exact ⟨e, rfl, (h s e).mp fun yes => no ⟨e, rfl, yes⟩⟩
  · rintro ⟨e, rfl, ok⟩
    refine ⟨⟨e, rfl, trivial⟩, ?_⟩
    rintro ⟨x, eq, yes⟩
    cases eq
    exact (h s e).mpr ok yes

private theorem assoc (r t u : R) (s : Inputs) (w : List Call) :
    (r.cat (t.cat u)).lang s w ↔ ((r.cat t).cat u).lang s w := by
  constructor
  · rintro ⟨a, _, rfl, ha, b, c, rfl, hb, hc⟩
    exact ⟨a ++ b, c, (List.append_assoc ..).symm, ⟨a, b, rfl, ha, hb⟩, hc⟩
  · rintro ⟨_, c, rfl, ⟨a, b, rfl, ha, hb⟩, hc⟩
    exact ⟨a, b ++ c, List.append_assoc .., ha, b, c, rfl, hb, hc⟩

/-- Translation of the artifact's last-write temporal precondition. -/
theorem context (s : Inputs) (p : List Call) :
    (before.denote holds).lang s p ↔ pre.lang s p := by
  have a := atom .hit (fun s e => e = .put s.a s.b) (by
    intro σ e
    cases e <;> simp [holds, test, letter]
    rename_i k v
    by_cases x : k = σ.a <;> by_cases y : v = σ.b <;> simp [x, y])
  have b := except .key (fun s e => ∀ v, e ≠ .put s.a v) (by
    intro σ e
    cases e <;> simp [holds, test, letter]
    rename_i k v
    by_cases x : k = σ.a <;> by_cases y : v = σ.b <;> simp [x, y])
  rw [before_eq]
  change (RE.anyEvent.star.cat (((SFA.atom Name.hit).denote holds).cat
    ((SFA.any.diff (.atom Name.key)).denote holds).star)).lang s p ↔ _
  rw [a, assoc]
  unfold pre linked event
  simp only [RE.lang, b]

/-- The actual RI translates to the diagram, separately from printed W. -/
theorem remainder (s : Inputs) (w : List Call) :
    (tail.denote holds).lang s w ↔ diagram.lang s w := by
  have a := atom .detach unlink (by
    intro σ e
    cases e <;> simp [holds, test, letter, unlink]
    rename_i k v
    by_cases x : k = σ.a <;> by_cases y : v = σ.b <;> simp [x, y])
  have b := except .clash (fun s e => ¬bad s e) (by
    intro σ e
    apply not_congr
    constructor
    · intro yes
      cases e <;> simp [holds, test, letter] at yes
      rename_i k v
      by_cases x : k = σ.a
      · by_cases y : v = σ.b <;> simp [x, y] at yes
      by_cases y : v = σ.b
      · exact ⟨k, x, by rw [y]⟩
      · simp [x, y] at yes
    · rintro ⟨k, ne, rfl⟩
      simp [holds, test, letter, ne])
  let safe := ((SFA.any.diff (.atom Name.clash)).denote holds).star
  change safe.lang s w ∨ (safe.cat (((SFA.atom Name.detach).denote holds).cat
    RE.anyEvent.star)).lang s w ↔ _
  rw [a, assoc, or_comm]
  unfold diagram first safe
  simp only [RE.lang, b]

/-- Full joint partition. Each cell has a concrete inhabitant. -/
@[expose] def alphabet : List Letter := [.same, .replace, .conflict, .other]

/-- Every call list corresponds to a generated configuration exactly when
its precondition and length permit it. The output is the actual continuation. -/
theorem generated (s : Inputs) (bound : Int) (post d : SFA Name) (p : List Call) :
    (p.map (letter s), d) ∈ SFA.configs test () alphabet bound before post ↔
      (p.length : Int) ≤ bound ∧ pre.lang s p ∧
        (SFA.split before post).getD (SFA.scan holds s post p) = d := by
  have all : ∀ e ∈ p.map (letter s), e ∈ alphabet := by
    intro e _
    cases e <;> simp [alphabet]
  rw [SFA.configs_iff, and_iff_right all, SFA.initConfig, SFA.accepts,
    quotient, quotient, List.length_map]
  change (if decide ((p.length : Int) ≤ bound) && SFA.accepts holds s before p then _
    else _) = _ ↔ _
  simp [SFA.accepts_iff, context, and_assoc]

/-- Keep every configuration with a non-nullable final continuation. -/
@[expose] def rejected (bound : Int) (post : SFA Name) (w : List Letter) : List (List Letter) :=
  ((SFA.configs test () alphabet bound before post).filter
    (fun c => !SFA.accepts test () c.2 w)).map Prod.fst

/-- The output tests the effect alone precisely in the split case. -/
theorem rejected_iff (s : Inputs) (bound : Int) (post : SFA Name) (p w : List Call) :
    p.map (letter s) ∈ rejected bound post (w.map (letter s)) ↔
      (p.length : Int) ≤ bound ∧ pre.lang s p ∧
        ¬ (match SFA.split before post with
           | none => (post.denote holds).lang s (p ++ w)
           | some t => (t.denote holds).lang s w) := by
  have aux (d : SFA Name) :
      (!SFA.accepts test () d (w.map (letter s))) = true ↔ ¬ (d.denote holds).lang s w := by
    rw [← SFA.accepts_iff, SFA.accepts, SFA.accepts, quotient]
    simp
  constructor
  · intro h
    obtain ⟨⟨q, d⟩, a, eq⟩ := List.mem_map.mp h
    change q = _ at eq
    subst q
    obtain ⟨m, no⟩ := List.mem_filter.mp a
    obtain ⟨hi, ctx, rfl⟩ := (generated ..).mp m
    refine ⟨hi, ctx, ?_⟩
    have k := (aux _).mp no
    cases h : SFA.split before post <;> simpa [h, SFA.scan_iff] using k
  · rintro ⟨hi, ctx, no⟩
    refine List.mem_map.mpr ⟨(_, _), List.mem_filter.mpr
      ⟨(generated ..).mpr ⟨hi, ctx, rfl⟩, (aux _).mpr ?_⟩, rfl⟩
    cases h : SFA.split before post <;> simpa [h, SFA.scan_iff] using no

/-- The syntactic branch actually selected for the translated contract. -/
theorem split_rejection (s : Inputs) (bound : Int) (p w : List Call) :
    p.map (letter s) ∈ rejected bound afterCall (w.map (letter s)) ↔
      (p.length : Int) ≤ bound ∧ pre.lang s p ∧ ¬diagram.lang s w := by
  rw [rejected_iff, selected, ← remainder]

/-- Control input at the SFA interface. Redundant intersection preserves
the language yet prevents the initializer's syntactic split. -/
@[expose] def wrapped : SFA Name := afterCall.meet afterCall

/-- Fallback matches the entire word against the same postcondition. -/
theorem fallback (s : Inputs) (bound : Int) (p w : List Call) :
    p.map (letter s) ∈ rejected bound wrapped (w.map (letter s)) ↔
      (p.length : Int) ≤ bound ∧ pre.lang s p ∧ ¬(pre.cat diagram).lang s (p ++ w) := by
  have shape := (SFA.split_iff ..).mp selected
  rw [rejected_iff]
  change _ ∧ _ ∧ ¬ ((afterCall.denote holds).lang s (p ++ w) ∧
    (afterCall.denote holds).lang s (p ++ w)) ↔ _
  rw [and_self, shape]
  simp only [SFA.denote, RE.lang, SeqLang, context, remainder]

/-- Run the caller guard, the four admissions and the continuation check
on the five singleton appends. Each append must fit its own bound. -/
@[expose] def query (bound : Int) (post : SFA Name) (s : Inputs) (p : List Call) : Bool :=
  decide (1 ≤ bound ∧ s.b ≠ 0 ∧ s.n₀ ≠ 0 ∧ s.u₀ ≠ s.u ∧ s.n₁ ≠ 0 ∧ s.u₁ = s.u) &&
  Bounded.admits s p &&
  decide (p.map (letter s) ∈ rejected bound post ((calls s).map (letter s)))

/-- Exact agreement of two independent procedures on arbitrary concrete histories.
In particular the graph implementation adds no extra bound restriction. -/
theorem query_iff (bound : Int) (s : Inputs) (p : List Call) :
    query bound afterCall s p = true ↔ Bounded.check bound s p = true := by
  have bad : ¬diagram.lang s (calls s) ↔ Bounded.violates s = true := by
    rw [Bounded.violates_iff, Harness.effects.1]
  have size (ok : Bounded.check bound s p = true) : 1 ≤ bound := by
    have h := (Bounded.cutoff bound).mp ⟨s, p, ok⟩
    exact Int.le_trans (by decide) h
  unfold query
  simp only [Bool.and_eq_true, decide_eq_true_eq, split_rejection, bad]
  constructor
  · rintro ⟨⟨⟨_, b, c⟩, a⟩, hi, ctx, v⟩
    simp only [Bounded.check, Bool.and_eq_true, decide_eq_true_eq, Bounded.prefixes_iff]
    exact ⟨⟨⟨⟨ctx, hi⟩, b, c⟩, a⟩, v⟩
  · intro h
    have one := size h
    simp only [Bounded.check, Bool.and_eq_true, decide_eq_true_eq, Bounded.prefixes_iff] at h
    obtain ⟨⟨⟨⟨ctx, hi⟩, b, c⟩, a⟩, v⟩ := h
    exact ⟨⟨⟨one, b, c⟩, a⟩, hi, ctx, v⟩

/-- The fallback cannot expose this violation for any budget or inputs.
An existential cut may absorb the offending write. -/
theorem missed (bound : Int) (s : Inputs) (p : List Call) :
    query bound wrapped s p = false := by
  suffices ¬ query bound wrapped s p = true by
    cases h : query bound wrapped s p
    · rfl
    · exact (this h).elim
  intro ok
  simp only [query, Bool.and_eq_true, decide_eq_true_eq, fallback] at ok
  obtain ⟨⟨_, a⟩, _, ctx, no⟩ := ok
  exact no (movable _ _ ((Bounded.admits_iff ..).mpr ⟨ctx, a⟩))

/-- Actual output difference for any history and inputs returned by the search. -/
theorem distinguishes {bound : Int} {s : Inputs} {p : List Call}
    (h : Bounded.search bound s = some p) :
    query bound afterCall s p = true ∧ query bound wrapped s p = false := by
  refine ⟨(query_iff ..).mpr ?_, missed ..⟩
  unfold Bounded.search at h
  split at h
  · cases h
    assumption
  · cases h

end Linked.Contract

end Papers.derivative_guided_symbolic_execution
