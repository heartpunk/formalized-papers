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

public import Papers.derivative_guided_symbolic_execution.Remove

public section

namespace Papers.derivative_guided_symbolic_execution.Linked.RemoveAux

open Linked.Bounded Linked.Remove

/-! Table 1, last row. HATch README.org:64–67,209–211 selects
data/ri/LinkedList_KVStore/remove_aux_buggy.ml:1–12. Unlike remove_buggy,
the measured function enters the loop immediately and returns unit.
We use the same concrete interpretation of null and equality as Remove. -/

/-- Interpret the six predicate names on concrete calls. -/
@[expose] def holds : Test → Inputs → Call → Bool
  | .ptr n, s, e => Contract.holds n s e
  | .otherVal, s, .store k v => decide (k = s.n₀ ∧ v ≠ s.u)
  | .headKey, s, .store k _ => decide (k = s.n₀)
  | _, _, _ => false

private theorem no_store :
    ((SFA.any.diff (.atom Test.headKey)).denote holds).lang =
      (RE.lit fun (s : Inputs) e => ∀ v, e ≠ Call.store s.n₀ v).lang := by
  funext s w
  apply propext
  constructor
  · rintro ⟨⟨e, rfl, _⟩, no⟩
    refine ⟨e, rfl, ?_⟩
    rintro v rfl
    exact no ⟨_, rfl, by simp [holds]⟩
  · rintro ⟨e, rfl, ok⟩
    refine ⟨⟨_, rfl, trivial⟩, ?_⟩
    rintro ⟨x, eq, yes⟩
    cases eq
    cases e <;> simp [holds] at yes
    subst_vars
    exact ok _ rfl

/-- The compiled test requires a present value that differs from the target.
Merely failing to establish valP for the target would allow a missing cell. -/
theorem before_iff (s : Inputs) (p : List Call) :
    (before.denote holds).lang s p ↔
      lookup .pointer s.a p = some s.b ∧
      ∃ v, lookup .value s.n₀ p = some v ∧ v ≠ s.u := by
  rw [before_eq]
  have ctx := Contract.context s p
  rw [Contract.before_eq] at ctx
  change ((SFA.seq (.star .any) (.seq (.atom Contract.Name.hit)
    (.star (.diff .any (.atom Contract.Name.key))))).denote Contract.holds).lang s p ∧
    (RE.anyEvent.star.cat ((RE.lit fun s e => holds .otherVal s e = true).cat
      ((SFA.any.diff (.atom Test.headKey)).denote holds).star)).lang s p ↔ _
  have link : pre.lang s p ↔ lookup .pointer s.a p = some s.b :=
    ((lookup_iff ..).trans (seen_iff .pointer Inputs.a Inputs.b s p)).symm
  rw [ctx, link]
  apply and_congr_right
  intro linkOK
  have val (v : Nat) : lookup .value s.n₀ p = some v ↔
      (stored Inputs.n₀ (fun _ => v)).lang s p :=
    (lookup_iff ..).trans (seen_iff .value Inputs.n₀ (fun _ => v) s p)
  have ns : ((SFA.any.diff (.atom Test.headKey)).denote holds).star.lang =
      (RE.lit fun (σ : Inputs) e => ∀ v, e ≠ Call.store σ.n₀ v).star.lang := by
    simp only [RE.lang, no_store]
  constructor
  · rintro ⟨u, _, rfl, a, _, z, rfl, ⟨e, rfl, he⟩, b⟩
    cases e <;> simp [holds] at he
    rename_i k v
    rw [ns] at b
    obtain ⟨rfl, ne⟩ := he
    exact ⟨v, (val v).mpr ⟨u ++ [.store s.n₀ v], z, by simp, ⟨u, _, rfl, a, _, rfl, rfl⟩, b⟩, ne⟩
  · rintro ⟨v, hv, ne⟩
    obtain ⟨_, z, rfl, ⟨u, _, rfl, a, _, rfl, rfl⟩, b⟩ := (val v).mp hv
    rw [← ns] at b
    exact ⟨u, _, by simp, a, _, z, rfl, ⟨.store s.n₀ v, rfl, by simp [holds, ne]⟩, b⟩

/-- The residual checks the Figure 2b invariant. -/
theorem tail_iff (s : Inputs) (w : List Call) :
    (tail.denote holds).lang s w ↔ diagram.lang s w :=
  Contract.remainder s w

/-- Separate the unit result of a completed loop from either incomplete outcome. -/
inductive Result where
  | missing
  | exhausted
  | done (value : Unit) (emitted : List Call)

/-- Erase the outer method's result slot, retaining every effect. -/
@[expose] def finish : Remove.Result → Result
  | .missing => .missing
  | .exhausted => .exhausted
  | .done _ w => .done () w

/-- No initial valuation read or early return for removal of the head. -/
@[expose] def run (p : List Call) (hd target fuel : Nat) : Result :=
  finish (walk p hd target hd fuel)

/-- Check input restrictions, prefix and per-event budgets, then reject only a
completed run whose emitted trace violates the residual invariant. -/
@[expose] def detect (bound : Int) (fuel a b hd target : Nat) (p : List Call) : Bool :=
  let s := args a b hd target
  decide (b ≠ 0 ∧ hd ≠ 0 ∧ (p.length : Int) ≤ bound) &&
    SFA.accepts holds s before p &&
    match run p hd target fuel with
    | .missing | .exhausted => false
    | .done _ w =>
      w.all (fun _ => decide (1 ≤ bound)) && !SFA.accepts holds s tail w

private theorem entered_iff (s : Inputs) (p : List Call) (fuel : Nat) :
    Fault s (execute p s.n₀ s.u fuel) ↔
      s.n₀ ≠ 0 ∧ (∃ v, lookup .value s.n₀ p = some v ∧ v ≠ s.u) ∧
      Fault s (walk p s.n₀ s.u s.n₀ fuel) := by
  have skip (v : Nat) (r : Remove.Result) :
      Fault s (record (.read s.n₀ v) r) ↔ Fault s r := by
    cases r <;> simp [Fault, record, diagram_cons, unlink, bad]
  have ok : diagram.lang s [] := .inr Many.nil
  unfold execute
  split
  · simp [*, Fault]
  · rename_i nz
    cases h : lookup .value s.n₀ p with
    | none => simp [Fault]
    | some v =>
      simp only [skip]
      by_cases e : v = s.u
      · cases k : lookup .pointer s.n₀ p <;>
          simp [e, Fault, diagram_cons, ok, bad]
      · simp [e, nz]

/-- Pointwise equivalence of the *fault checks*, despite different contexts,
result types and emitted traces. A successful fault of remove always entered
the iterator, so its extra read succeeded with a non-target value. -/
theorem outer (bound : Int) (fuel a b hd target : Nat) (p : List Call) :
    detect bound fuel a b hd target p = true ↔
      Remove.detect bound fuel a b hd target p = true := by
  let s := args a b hd target
  have ctx : pre.lang s p ↔ lookup .pointer a p = some b :=
    ((lookup_iff ..).trans (seen_iff .pointer Inputs.a Inputs.b s p)).symm
  rw [Remove.detect_iff]
  simp only [detect, Bool.and_eq_true, decide_eq_true_eq, SFA.accepts_iff,
    before_iff, run]
  have entry : Fault s (execute p hd target fuel) ↔ _ := entered_iff s p fuel
  rw [show pre.lang (args a b hd target) p ↔ _ from ctx, entry]
  change ((b ≠ 0 ∧ hd ≠ 0 ∧ (p.length : Int) ≤ bound) ∧
    lookup .pointer a p = some b ∧ (∃ v, lookup .value hd p = some v ∧ v ≠ target)) ∧ _ ↔
    b ≠ 0 ∧ (p.length : Int) ≤ bound ∧ lookup .pointer a p = some b ∧
    hd ≠ 0 ∧ (∃ v, lookup .value hd p = some v ∧ v ≠ target) ∧
    Fault s (walk p hd target hd fuel)
  cases h : walk p hd target hd fuel with
  | missing | exhausted => simp [finish, Fault]
  | done v w =>
    simp only [finish, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      SFA.accepts_iff, tail_iff, Fault]
    constructor
    · rintro ⟨⟨⟨nb, nh, len⟩, link, val⟩, _, fault⟩
      exact ⟨nb, len, link, nh, val, fault⟩
    · rintro ⟨nb, len, link, nh, val, fault⟩
      refine ⟨⟨⟨nb, nh, len⟩, link, val⟩, ?_, fault⟩
      have pos : 1 ≤ bound := by
        cases p with
        | nil => cases link
        | cons => simp at len; omega
      simp [pos]

/-- Sharp prefix and recursion thresholds for the unit-returning benchmark. -/
theorem minimum (bound : Int) (fuel a b target : Nat) :
    (∃ hd p, detect bound fuel a b hd target p = true) ↔
      b ≠ 0 ∧ 0 < fuel ∧ (if a = 0 then (5 : Int) else 4) ≤ bound := by
  simp only [outer, Remove.minimum]

/-- The existing constructor supplies exactly the inputs needed for this method. -/
theorem complete (bound : Int) (fuel a b target : Nat) :
    (Remove.solve bound fuel a b target).isSome = true ↔
      ∃ hd p, detect bound fuel a b hd target p = true := by
  simp only [outer, Remove.complete]

private def Unchanged (s : Inputs) (w : List Call) : Prop :=
  ∀ c ∈ w, ∀ f : Field, ∀ old,
    update f (match f with | .pointer => s.a | .value => s.n₀) old c = old

private def Protect (s : Inputs) : Remove.Result → Prop
  | .done _ w => (¬ diagram.lang s w) → Unchanged s w
  | _ => True

private theorem skip (s : Inputs) (r : Remove.Result) (e : Call)
    (he : ¬ bad s e) (same : Unchanged s [e]) (h : Protect s r) :
    Protect s (record e r) := by
  cases r with
  | missing | exhausted => trivial
  | done v w =>
    intro fail c hc
    rcases List.mem_cons.mp hc with rfl | later
    · exact same _ (by simp)
    · exact h (fun ok => fail ((diagram_cons ..).mpr (.inr ⟨he, ok⟩))) c later

/-- A rejecting walk may make arbitrarily many reads. Its sole write, if
present, cannot touch the ghost predecessor, since that would be safe. -/
private theorem protects (s : Inputs) (p : List Call) (curr fuel : Nat) :
    Protect s (walk p s.n₀ s.u curr fuel) := by
  induction fuel generalizing curr with
  | zero => trivial
  | succ n ih =>
    rw [walk]
    split
    · trivial
    · apply skip _ _ _ (by simp [bad]) (by simp [Unchanged, update])
      split
      · intro h
        exact (h (.inr Many.nil)).elim
      · split
        · trivial
        · apply skip _ _ _ (by simp [bad]) (by simp [Unchanged, update])
          split
          · split
            · trivial
            · intro h
              have neq : curr ≠ s.a := by
                intro eq
                apply h
                rw [diagram_cons, diagram_cons]
                refine .inr ⟨by simp [bad], .inr ⟨?_, .inr Many.nil⟩⟩
                rintro ⟨k, hk, same⟩
                exact hk ((Call.put.inj same).1.symm.trans eq)
              simp only [Unchanged, List.forall_mem_cons, List.not_mem_nil, false_implies,
                implies_true, and_true]
              constructor
              · intros; rfl
              · intro f old
                cases f <;> simp [update, neq]
          · exact ih _

private theorem stable (s : Inputs) (p w : List Call) (same : Unchanged s w) (f : Field) :
    let k := match f with | .pointer => s.a | .value => s.n₀
    lookup f k (p ++ w) = lookup f k p := by
  simp only [lookup, List.foldl_append]
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.foldl_cons, same c (by simp) f]
    exact ih fun e h => same e (by simp [h])

/-- A free split accepts every terminating call from the required context.
When the suffix fails at the actual boundary, absorb the complete walk into
the prefix. Both last writes are preserved, and the empty suffix is legal. -/
theorem movable (s : Inputs) (p w : List Call) (fuel : Nat)
    (ctx : (before.denote holds).lang s p)
    (h : run p s.n₀ s.u fuel = .done () w) :
    SFA.accepts holds s afterCall (p ++ w) = true := by
  rw [SFA.accepts_iff, (SFA.split_iff ..).mp selected]
  change ∃ a b, p ++ w = a ++ b ∧ (before.denote holds).lang s a ∧
    (tail.denote holds).lang s b
  cases ok : SFA.accepts holds s tail w with
  | true => exact ⟨p, w, rfl, ctx, (SFA.accepts_iff ..).mp ok⟩
  | false =>
    have no : ¬diagram.lang s w := by
      rw [← tail_iff, ← SFA.accepts_iff, ok]
      decide
    have same : Unchanged s w := by
      have keep := protects s p s.n₀ fuel
      unfold run at h
      cases e : walk p s.n₀ s.u s.n₀ fuel <;> rw [e] at h keep <;> cases h
      exact keep no
    refine ⟨p ++ w, [], by simp, ?_, (tail_iff ..).mpr (.inr Many.nil)⟩
    rw [before_iff] at ctx ⊢
    have a := stable s p w same .pointer
    have b := stable s p w same .value
    simp only at a b
    rw [a, b]
    exact ctx

/-- Every synthesized input replays in the measured method and gives opposite
answers at the fixed boundary and in the whole concatenated language. -/
theorem distinguishes {bound : Int} {fuel a b hd target : Nat} {p : List Call}
    (h : Remove.solve bound fuel a b target = some (hd, p)) :
    let s := args a b hd target
    detect bound fuel a b hd target p = true ∧
    ∃ w, run p hd target fuel = .done () w ∧
      SFA.accepts holds s tail w = false ∧
      SFA.accepts holds s afterCall (p ++ w) = true := by
  have yes := (outer ..).mpr (Remove.sound h)
  refine ⟨yes, ?_⟩
  simp only [detect, Bool.and_eq_true] at yes
  obtain ⟨⟨_, ctx⟩, reject⟩ := yes
  cases e : run p hd target fuel with
  | missing | exhausted => rw [e] at reject; cases reject
  | done u w =>
    rw [e] at reject
    refine ⟨w, rfl, ?_, movable _ _ _ fuel ((SFA.accepts_iff ..).mp ctx) e⟩
    exact Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp reject).2

/-- Replay the short history on the method that the experiment actually calls. -/
theorem example_run :
    let p : List Call := [.put 1 2, .store 2 5, .put 2 1, .store 1 4]
    let w : List Call := [.next 2 1, .read 1 4, .next 1 2, .put 2 2]
    run p 2 4 1 = .done () w ∧ detect 4 1 1 2 2 4 p = true ∧
    SFA.accepts holds (args 1 2 2 4) afterCall (p ++ w) = true := by
  dsimp only
  refine ⟨rfl, (outer ..).mpr ?_, movable _ _ _ 1 ?_ rfl⟩
  · exact Remove.sound Remove.examples.2.1
  · exact (before_iff ..).mpr ⟨rfl, 5, rfl, by decide⟩

end Papers.derivative_guided_symbolic_execution.Linked.RemoveAux
