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

public import Papers.derivative_guided_symbolic_execution.Next

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## §6. Symbolic derivative calculation and prefix enumeration -/

variable {W E : Type}

/-- The displayed singleton rules in Lemma 6.4. Each literal comparison
has to justify one of the two cases. -/
inductive Calc (p : Lit W E) : RE W E → RE W E → Prop where
  | zero : Calc p .zero .zero
  | eps : Calc p .eps .zero
  | hit {l} : (∀ σ e, p σ e → l σ e) → Calc p (.lit l) .eps
  | miss {l} : (∀ σ e, p σ e → ¬l σ e) → Calc p (.lit l) .zero
  | star {r s} : Calc p r s → Calc p r.star (s.cat r.star)
  | neg {r s} : Calc p r s → Calc p r.neg s.neg
  | cat {r s t} : r.nu = false → Calc p r s → Calc p (r.cat t) (s.cat t)
  | both {r s t v} : r.nu = true → Calc p r s → Calc p t v →
      Calc p (r.cat t) ((s.cat t).alt v)
  | meet {r s t v} : Calc p r s → Calc p t v → Calc p (r.meet t) (s.meet v)
  | alt {r s t v} : Calc p r s → Calc p t v → Calc p (r.alt t) (s.alt v)

/-- Each applicable clause of Lemma 6.4 computes a derivative. The empty and
concatenation clauses are `Derivative.eps` and `Derivative.append`. -/
theorem Calc.correct {p : Lit W E} {r t : RE W E} (h : Calc p r t) : On p r t := by
  induction h with
  | zero => exact fun _ _ _ _ => Iff.rfl
  | eps => exact fun _ _ _ _ => iff_of_false id (by simp [RE.lang])
  | hit h =>
    intro σ e hp u
    simp [RE.lang, and_assoc, h σ e hp]
  | miss h =>
    intro σ e hp u
    simp [RE.lang, and_assoc, h σ e hp]
  | star _ ih => exact ih.star
  | neg _ ih => exact ih.neg
  | cat h _ ih => exact ih.cat _ h
  | both h _ _ ih ik => exact fun σ e k => ih.both ik h σ e ⟨k, k⟩
  | meet _ _ ih ik => exact fun σ e k => ih.meet ik σ e ⟨k, k⟩
  | alt _ _ ih ik => exact fun σ e k => ih.alt ik σ e ⟨k, k⟩

/-- A prefix of a union need not be a prefix of its two operands. -/
theorem mixed_prefix :
    ∃ (p : Lit Unit Bool) (r : RE Unit Bool),
      IsPrefix [p] r ∧ ¬ ∃ t, Calc p r t := by
  let l : Lit Unit Bool := fun _ e => e = true
  let k : Lit Unit Bool := fun _ e => e = false
  let p : Lit Unit Bool := fun _ _ => True
  have h : On p ((RE.lit l).alt (.lit k)) .eps := by
    intro σ e _ w
    cases e <;> simp [RE.lang, l, k, and_assoc]
  refine ⟨p, _, ⟨_, h.singleton⟩, ?_⟩
  rintro ⟨t, m⟩
  cases m with
  | alt a _ =>
    cases a with
    | hit h => exact Bool.false_ne_true (h () false trivial)
    | miss h => exact h () true trivial rfl

/-- Figure 7. A next-event derivative is understood relationally as in Definition 5.5. -/
inductive Prefix : RE W E → Path W E → RE W E → Prop where
  | eps (r) : Prefix r [] r
  | event {r l t s} : (l, s) ∈ (Table.next r).total → On l r t → Prefix r [l] t
  | cat {r p s q t} : Prefix r p s → Prefix s q t → Prefix r (p ++ q) t

namespace Prefix

variable {p : Path W E} {r t : RE W E}

/-- Lemma 6.5. Every enumerated pair satisfies the semantic quotient condition. -/
theorem sound (h : Prefix r p t) : Derivative p r t := by
  induction h with
  | eps => exact .eps _
  | event _ d => exact d.singleton
  | cat _ _ h k => exact h.append k

/-- The only empty-prefix rule leaves the input expression unchanged. -/
theorem empty (h : Prefix r p t) (hp : p = []) : r = t := by
  induction h with
  | eps => rfl
  | event => cases hp
  | cat _ _ h k =>
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp hp
    exact (h a).trans (k b)

/-- Every singleton enumerated path uses one of the original next labels. -/
theorem single (h : Prefix r p t) {l : Lit W E} (hp : p = [l]) :
    ∃ s, (l, s) ∈ (Table.next r).total := by
  induction h with
  | eps => cases hp
  | event m _ => cases hp; exact ⟨_, m⟩
  | @cat r p s q t h _ ih ik =>
    cases p with
    | nil => rw [h.empty rfl]; exact ik hp
    | cons a p =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hp
      exact ih (by rw [hp.1, hp.2.1])

end Prefix

/-- The finite layer of paths of a given length, using the uniform table derivatives. -/
@[expose] def layer : Nat → RE W E → List (Path W E × RE W E)
  | 0, r => [([], r)]
  | n + 1, r => (Table.next r).total.flatMap fun (l, s) =>
      (layer n s).map fun (q, t) => (l :: q, t)

/-- An enumerated item belongs to Figure 7 with exactly its advertised length. -/
theorem layer_sound {r t : RE W E} {p : Path W E} {n : Nat} (h : (p, t) ∈ layer n r) :
    Prefix r p t ∧ p.length = n := by
  induction n generalizing r p with
  | zero =>
    simp only [layer, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1, h.2]
    exact ⟨.eps _, rfl⟩
  | succ n ih =>
    obtain ⟨⟨l, s⟩, hl, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨q, v⟩, hq, eq⟩ := List.mem_map.mp hm
    cases eq
    obtain ⟨h, k⟩ := Table.next_correct r
    obtain ⟨a, b⟩ := ih hq
    exact ⟨Prefix.cat (.event hl (Table.complete_sound h k _ _ hl)) a, congrArg Nat.succ b⟩

/-- No concrete trace is missed, including traces leading to a dead state. -/
theorem layer_covers (r : RE W E) (σ : W) (w : List E) :
    ∃ p t, (p, t) ∈ layer w.length r ∧ Accept p σ w := by
  induction w generalizing r with
  | nil => exact ⟨[], r, List.mem_singleton_self _, rfl⟩
  | cons e w ih =>
    obtain ⟨l, s, m, k⟩ := Table.complete_hits (Table.next r) σ e
    obtain ⟨p, t, h, j⟩ := ih s
    exact ⟨l :: p, t, List.mem_flatMap.mpr ⟨(l, s), m,
      List.mem_map.mpr ⟨(p, t), h, rfl⟩⟩, k, j⟩

/-- Nullable endpoints of a finite layer exhaust the accepted traces of that length. -/
theorem sample {r : RE W E} {σ : W} {w : List E} (h : r.lang σ w) :
    ∃ p t, (p, t) ∈ layer w.length r ∧ t.nu = true ∧ Accept p σ w ∧ Sub p r := by
  obtain ⟨p, t, m, k⟩ := layer_covers r σ w
  have d := (layer_sound m).1.sound
  have hn := (d.test k).mpr h
  exact ⟨p, t, m, hn, k, ((d.nullable_iff k).1.mpr hn)⟩

/-- A valuation-local version of Lemma 6.6 with a finite cover. Each chosen target
agrees on the valuation witnessing the trace, for every suffix. -/
theorem cover_locally {r t : RE W E} {p : Path W E} (d : Derivative p r t)
    {σ : W} {w : List E} (h : Accept p σ w) :
    ∃ q s, (q, s) ∈ layer p.length r ∧ Accept q σ w ∧ ∀ u, s.lang σ u ↔ t.lang σ u := by
  obtain ⟨q, s, m, k⟩ := layer_covers r σ w
  rw [h.length]
  exact ⟨q, s, m, k, fun u => ((layer_sound m).1.sound σ w k u).trans (d σ w h u).symm⟩

/-- Lemma 6.6 with a *fixed* target can fail. A restricted label has no
realizations at the other valuation. All nonempty next labels for ∅ do. -/
theorem target_not_uniform :
    ∃ (r t : RE Bool Unit) (p : Path Bool Unit),
      Derivative p r t ∧ ∃ σ w, Accept p σ w ∧
        ¬ ∃ q s, Prefix r q s ∧ Accept q σ w ∧ s.Equiv t := by
  let t : RE Bool Unit := .lit (fun σ _ => σ = false)
  let p : Path Bool Unit := [fun σ _ => σ = true]
  refine ⟨.zero, t, p, ?_, true, [()], ⟨rfl, rfl⟩, ?_⟩
  · intro σ w h u
    cases w with
    | nil => cases h
    | cons e w => simp [t, RE.lang, show σ = true from h.1]
  · rintro ⟨q, s, hq, k, eq⟩
    have len := k.length
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨v, m⟩ := hq.single rfl
    have hl : l false () := by
      simp only [Table.next, Table.total, Table.dual, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at m
      rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp [Table.Hits]
      · exact k.1
    have ht : t.lang false [()] := ⟨(), rfl, rfl⟩
    exact (hq.sound false [()] ⟨hl, rfl⟩ [()]).mp ((eq _ _).mpr ht)

end Papers.derivative_guided_symbolic_execution
