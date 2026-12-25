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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Bridge

public section

namespace Papers.derivative_guided_symbolic_execution


namespace Linked.Harness

open Program

/-- Nxt.put by a different predecessor to b. -/
@[expose] def conflict : Lit World Event :=
  fun σ e => ∃ k, Const.other 0 k ≠ sym 0 0 σ ∧ e = write 0 (.other 0 k) (sym 0 1 σ)

/-- Overwrite the edge from a with a different successor. -/
@[expose] def detach : Lit World Event :=
  fun σ e => ∃ v, Const.other 0 v ≠ sym 0 1 σ ∧ e = write 0 (sym 0 0 σ) (.other 0 v)

/-- Both specifications at the generated ghost names. -/
@[expose] def checkEffect (exclude : Lit World Event) : RE World Event :=
  (((RE.lit fun σ e => ¬ conflict σ e).star.cat (.lit detach)).cat RE.anyEvent.star).alt
    (RE.lit fun σ e => ¬ exclude σ e).star

/-- Figure 2b versus Example 4.3 in the actual engine alphabet. -/
theorem effects :
    Matches diagram (checkEffect conflict) ∧ Matches effect (checkEffect detach) := by
  have bc (s : Inputs) (e : Call) : conflict (assign s) (encode e) ↔ bad s e := by
    cases e <;> first | solve | simp [conflict, bad, encode, write_eq, sym, assign] |
      simp [conflict, bad, encode, write, sym, assign]
  have un (s : Inputs) (e : Call) : detach (assign s) (encode e) ↔ unlink s e := by
    cases e <;> first | solve | simp [detach, unlink, encode, write_eq, sym, assign] |
      simp [detach, unlink, encode, write, sym, assign]
  have b := (Matches.lit (p := fun s e => ¬ bad s e) (q := fun σ e => ¬ conflict σ e)
    (fun s e => not_congr (bc s e))).star
  have a := (b.cat (Matches.lit un)).cat Matches.any
  exact ⟨a.alt b, a.alt (Matches.star (Matches.lit (fun s e => not_congr (un s e))))⟩

/-- The required prehistory as executed by the harness. -/
@[expose] def contextRE : RE World Event := last 0 (sym 0 0) (sym 0 1)

/-- Neither whole-trace check rejects any encoded word of this branch. -/
theorem both_accept (s : Inputs) (w : List Call)
    (h : result.lang (assign s) (w.map encode)) :
    (contextRE.cat (checkEffect detach)).lang (assign s) (w.map encode) ∧
    (contextRE.cat (checkEffect conflict)).lang (assign s) (w.map encode) := by
  have ctx : Matches pre contextRE := link (fun _ => rfl) (fun _ => rfl)
  have word := (history_iff s w).mp h
  exact ⟨((ctx.cat effects.2) s w).mpr (history_in_post s w word),
    ((ctx.cat effects.1) s w).mpr (movable s w word)⟩

/-- At the first append of Example 5.12 the path cannot stay ε.
Every admitted context contains a write, and an inhabited refinement cannot drop it. -/
theorem initial_nonempty {p q : Path World Event} {σ : World} {w : List Event}
    (sub : ∀ u, Accept p σ u → contextRE.lang σ u)
    (refinePath : ∀ u, Accept q σ u → Accept p σ u)
    (hit : Accept q σ w) : [] ++ q ≠ [] := by
  obtain ⟨_, _, rfl, ⟨_, _, rfl, _, _, rfl, _⟩, _⟩ := sub _ (refinePath _ hit)
  have len := hit.length
  intro eq
  simp at eq
  simp [eq] at len

/-- The entire computed branch passes both original free-cut checks even
with arbitrary prehistory events and without any event typing assumption. -/
theorem engine_accepts {σ : World} {w : List Event} (h : result.lang σ w) :
    (contextRE.cat (checkEffect detach)).lang σ w ∧
    (contextRE.cat (checkEffect conflict)).lang σ w := by
  obtain ⟨_, _, rfl, h4, _, rfl, rfl⟩ := h
  obtain ⟨_, _, rfl, ⟨h3, _⟩, _, rfl, rfl⟩ := h4
  obtain ⟨_, _, rfl, ⟨h2, _⟩, _, rfl, rfl⟩ := h3
  obtain ⟨_, _, rfl, ⟨h1, _⟩, _, rfl, rfl⟩ := h2
  obtain ⟨_, _, rfl, ⟨h0, _⟩, _, rfl, rfl⟩ := h1
  obtain ⟨_, past, rfl, rfl, hp⟩ := h0
  let reads : List Event := [⟨3, sym 0 2 σ, sym 1 4 σ⟩, ⟨2, sym 0 2 σ, sym 0 5 σ⟩,
    ⟨3, sym 0 5 σ, sym 1 6 σ⟩, ⟨2, sym 0 5 σ, sym 0 7 σ⟩]
  let e := write 0 (sym 0 2 σ) (sym 0 7 σ)
  have safe : ∀ x ∈ reads, ¬ conflict σ x ∧ ¬ detach σ x := by
    simp [reads, conflict, detach, write]
  constructor
  · refine ⟨past, reads ++ [e], by simp [reads, e], hp, ?_⟩
    by_cases he : detach σ e
    · exact .inl ⟨_, [], (List.append_nil _).symm, ⟨reads, [e], rfl,
        (all_events _).mpr fun x hx => (safe x hx).1, e, rfl, he⟩, Many.nil⟩
    · apply Or.inr
      apply (all_events _).mpr
      intro x hx
      rcases List.mem_append.mp hx with k | k
      · exact (safe x k).2
      · exact (List.mem_singleton.mp k).symm ▸ he
  · by_cases badPut : conflict σ e
    · obtain ⟨k, hk, eq⟩ := badPut
      have key := (write_eq ..).mp eq
      obtain ⟨a, b, rfl, ha, hb⟩ := hp
      refine ⟨a ++ (b ++ (reads ++ [e])), [], by simp [reads, e],
        ⟨a, _, rfl, ha, (all_events _).mpr ?_⟩, .inr Many.nil⟩
      intro x hx
      rcases List.mem_append.mp hx with old | fresh
      · exact (all_events _).mp hb x old
      rcases List.mem_append.mp fresh with read | final
      · simp [reads] at read
        rcases read with rfl | rfl | rfl | rfl <;> simp
      · rw [List.mem_singleton.mp final]
        change 0 = 0 → some (sym 0 2 σ) ≠ some (sym 0 0 σ)
        simp [key.2.1, hk]
    · refine ⟨past, reads ++ [e], by simp [reads, e], hp, .inr ((all_events _).mpr ?_)⟩
      intro x hx
      rcases List.mem_append.mp hx with k | k
      · exact (safe x k).1
      · exact (List.mem_singleton.mp k).symm ▸ badPut

/-- Exactly n events, used only to pin the call boundary in a diagnostic query. -/
@[expose] def count : Nat → RE World Event
  | 0 => .eps
  | n + 1 => RE.anyEvent.cat (count n)

/-- The generated cut test has the stated length. -/
theorem count_iff (n : Nat) (σ : World) (w : List Event) :
    (count n).lang σ w ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [count, RE.lang]
  | succ n ih =>
    constructor
    · rintro ⟨_, b, rfl, ⟨e, rfl, _⟩, hb⟩
      simp [(ih b).mp hb]
    · cases w with
      | nil => simp
      | cons e u =>
        intro h
        exact ⟨[e], u, rfl, ⟨e, rfl, trivial⟩, (ih u).mpr (Nat.succ.inj h)⟩

/-- Diagnostic variant of the harness. The prehistory must have the supplied length. -/
@[expose] def pinned (n : Nat) (exclude : Lit World Event) : RE World Event :=
  (contextRE.meet (count n)).cat (checkEffect exclude)

/-- Pinning the cut at the actual call tests exactly the suffix. -/
theorem pinned_iff (σ : World) (p u : List Event) (exclude : Lit World Event)
    (h : contextRE.lang σ p) :
    (pinned p.length exclude).lang σ (p ++ u) ↔ (checkEffect exclude).lang σ u := by
  constructor
  · rintro ⟨a, b, eq, ⟨_, ha⟩, hb⟩
    have len := (count_iff _ _ _).mp ha
    have same := congrArg (List.drop p.length) eq
    rw [List.drop_left, ← len, List.drop_left] at same
    rwa [same]
  · intro ok
    exact ⟨p, u, rfl, ⟨h, (count_iff ..).mpr rfl⟩, ok⟩

/-- The execution guards and supply describe the example's eight symbols. -/
theorem assigned (s : Inputs) :
    Sorted [] finish (assign s) ∧ (guard (assign s) ↔ condition s) := by
  refine ⟨⟨by simp, .other _ _, .other _ _, .other _ _, .other _ _, .other _ _,
    .other _ _, .other _ _, .other _ _, trivial⟩, ?_⟩
  simp [guard, sym, assign, condition, and_assoc]

/-- Only the two already allocated ghosts affect the pinned query. -/
theorem pinned_support (n : Nat) (σ δ : World)
    (ha : sym 0 0 σ = sym 0 0 δ) (hb : sym 0 1 σ = sym 0 1 δ) :
    (pinned n conflict).lang σ = (pinned n conflict).lang δ := by
  have len : (count n).lang σ = (count n).lang δ := by
    funext w
    exact propext ((count_iff ..).trans (count_iff ..).symm)
  simp only [pinned, contextRE, last, checkEffect, RE.anyEvent, RE.lang,
    conflict, detach, len, ha, hb]

/-- Execute Example 4.6 and search its fixed-cut diagnostic variant. The same
actual word satisfies both free cuts and the pinned printed effect. Only the
pinned Figure 2b effect is rejected. The four-write prehistory is from path. -/
theorem comparison :
    let σ := assign witness
    let w := path.map encode
    terminal finish ∧ Naive Step (start harness) topPC .eps finish guard result ∧
    result.lang σ w ∧ (contextRE.cat (checkEffect detach)).lang σ w ∧
    (contextRE.cat (checkEffect conflict)).lang σ w ∧
    (pinned 4 detach).lang σ w ∧ ¬ (pinned 4 conflict).lang σ w ∧
    ∃ d, Search Step .search prepared topPC ([], pinned 4 conflict) finish guard d ∧
      Sub d.1 result ∧ (¬ d.2.nu = true) ∧ Sorted [] finish σ ∧ guard σ ∧ Accept d.1 σ w := by
  intro σ w
  have hw := (history_iff witness path).mpr reachable_history.2.1
  obtain ⟨a, b⟩ := both_accept _ _ hw
  have ctx : Matches pre contextRE := link (fun _ => rfl) (fun _ => rfl)
  have past := (ctx _ _).mpr cuts.2.1
  have check (l : Lit World Event) : (pinned 4 l).lang σ w ↔
      (checkEffect l).lang σ ((calls witness).map encode) :=
    pinned_iff σ ((path.take 4).map encode) _ l past
  have reject := mt ((check conflict).mp) (mt (effects.1 _ _).mp cuts.2.2.2.2.2)
  exact ⟨⟨_, rfl⟩, execute, hw, a, b, (check detach).mpr
    ((effects.2 _ _).mpr cuts.2.2.2.2.1), reject,
    typed_complete_from .search run_body
      ⟨(assigned _).1, (assigned _).2.mpr reachable_history.1⟩ hw reject⟩

/-- Separate initialization and effect layers, as in the matching-prefix
case of HATch config.ml. No fixed prehistory length or exploration budget. -/
theorem split_layers (s : Inputs) (past : List Call) (h : pre.lang s past) :
    let σ := assign s
    let u := past.map encode
    let v := (calls s).map encode
    ∃ p t q r, (p, t) ∈ layer u.length contextRE ∧ t.nu = true ∧ Accept p σ u ∧
      (q, r) ∈ layer v.length (checkEffect conflict) ∧ Accept q σ v ∧
      (r.nu = true ↔ ¬ bad s (.put s.n₀ s.n₂)) := by
  intro σ u v
  have ctx : Matches pre contextRE := link (fun _ => rfl) (fun _ => rfl)
  obtain ⟨p, t, m, n, a, _⟩ := sample ((ctx s past).mpr h)
  obtain ⟨q, r, k, b⟩ := layer_covers (checkEffect conflict) σ v
  exact ⟨p, t, q, r, m, n, a, k, b,
    ((layer_sound k).1.sound.test b).trans ((effects.1 s (calls s)).trans (at_call s))⟩

end Linked.Harness

end Papers.derivative_guided_symbolic_execution
