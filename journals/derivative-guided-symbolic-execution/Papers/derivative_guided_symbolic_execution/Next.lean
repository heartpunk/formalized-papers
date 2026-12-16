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

public import Papers.derivative_guided_symbolic_execution.Trace

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Definition 6.3. Admissible next events and their residuals

Each table entry pairs the literal in the displayed equations with its derivative.
Cross-products implement ⊓. A missing branch has the empty language as its derivative.
This gives an effective completion even where the leaf test of Lemma 6.4 is partial.
-/

variable {W E : Type}

/-- A single event with a well-defined uniform residual. -/
@[expose] def On (p : Lit W E) (r t : RE W E) : Prop :=
  ∀ σ e, p σ e → ∀ u, t.lang σ u ↔ r.lang σ (e :: u)

namespace On

variable {p q : Lit W E} {r s t v : RE W E}

/-- Singletons are the one-letter case of Definition 5.5. -/
theorem singleton (d : On p r s) : Derivative [p] r s := by
  intro σ w h
  cases w with
  | nil => cases h
  | cons e w =>
    obtain ⟨a, b⟩ := h
    cases b
    exact d σ e a

/-- Complement derivatives retain the same label. -/
theorem neg (d : On p r s) : On p r.neg s.neg :=
  fun σ e h u => not_congr (d σ e h u)

/-- Iterating the source after its first nonempty factor. -/
theorem star (d : On p r s) : On p r.star (s.cat r.star) := by
  intro σ e h u
  simp only [RE.lang, Many.uncons, SeqLang, d σ e h]

/-- Left-only case of concatenation. -/
theorem cat (d : On p r s) (t : RE W E) (h : r.nu = false) :
    On p (r.cat t) (s.cat t) := by
  intro σ e k u
  rw [RE.lang, RE.lang, SeqLang.uncons, ← RE.nullable, h]
  simp [SeqLang, d σ e k]

/-- Three binary operations using both derivative results. -/
theorem meet (d : On p r s) (f : On q t v) :
    On (fun σ e => p σ e ∧ q σ e) (r.meet t) (s.meet v) :=
  fun σ e h u => and_congr (d σ e h.1 u) (f σ e h.2 u)

/-- A union accepts either derivative language. -/
theorem alt (d : On p r s) (f : On q t v) :
    On (fun σ e => p σ e ∧ q σ e) (r.alt t) (s.alt v) :=
  fun σ e h u => or_congr (d σ e h.1 u) (f σ e h.2 u)

/-- The nullable branch of concatenation. -/
theorem both (d : On p r s) (f : On q t v) (h : r.nu = true) :
    On (fun σ e => p σ e ∧ q σ e) (r.cat t) ((s.cat t).alt v) := by
  intro σ e k u
  rw [RE.lang, RE.lang, SeqLang.uncons, ← RE.nullable, h]
  simp [RE.lang, SeqLang, d σ e k.1, f σ e k.2]

end On

/-- The next literals carry the target residual of each transition. -/
abbrev Table (W E : Type) := List (Lit W E × RE W E)

namespace Table

variable {a b : Table W E} {σ : W} {e : E} {r t : RE W E}

/-- Union of next events. -/
@[expose] def Hits (a : Table W E) (σ : W) (e : E) : Prop :=
  ∃ l s, (l, s) ∈ a ∧ l σ e

/-- Complement of the union, leading to the dead state. -/
@[expose] def dual (a : Table W E) : Lit W E × RE W E :=
  (fun σ e => ¬ Hits a σ e, .zero)

/-- The extra next event from Figure 7. -/
@[expose] def total (a : Table W E) : Table W E := dual a :: a

/-- Change target states, retaining labels. -/
@[expose] def targets (f : RE W E → RE W E) (a : Table W E) : Table W E :=
  a.map fun (l, s) => (l, f s)

/-- Intersection of event sets, retaining all pairwise conjunctions. -/
@[expose] def cross (f : RE W E → RE W E → RE W E) (a b : Table W E) : Table W E :=
  a.flatMap fun (l, s) => b.map fun (k, v) => (fun σ e => l σ e ∧ k σ e, f s v)

/-- Join of event sets. A pair of two complements is not included. -/
@[expose] def join (f : RE W E → RE W E → RE W E) (a b : Table W E) : Table W E :=
  cross f a b ++ cross f a [dual b] ++ cross f [dual a] b

/-- Definition 6.3. The nonnullable concatenation case uses the displayed left operand. -/
@[expose] def next : RE W E → Table W E
  | .zero | .eps => [(fun _ _ => False, .zero)]
  | .lit l => [(l, .eps)]
  | .star r => targets (fun s => s.cat r.star) (next r)
  | .cat r t =>
    if r.nu then join (fun s v => (s.cat t).alt v) (next r) (next t)
    else targets (fun s => s.cat t) (next r)
  | .neg r => targets .neg (total (next r))
  | .meet r t => cross .meet (next r) (next t)
  | .alt r t => join .alt (next r) (next t)

/-- Every transition in the table has the exact residual. -/
@[expose] def Sound (a : Table W E) (r : RE W E) : Prop :=
  ∀ l s, (l, s) ∈ a → On l r s

/-- Every accepting nonempty word has a first transition. -/
@[expose] def Covers (a : Table W E) (r : RE W E) : Prop :=
  ∀ σ e w, r.lang σ (e :: w) → Hits a σ e

/-- The complement of the union never starts an accepted word. -/
theorem Covers.dead (c : Covers a r) : Sound [dual a] r := by
  intro l s h
  simp only [dual, List.mem_singleton, Prod.mk.injEq] at h
  rw [h.1, h.2]
  exact fun σ e k u => iff_of_false id (fun v => k (c σ e u v))

/-- The completed table is sound, including its sink edge. -/
theorem complete_sound (h : Sound a r) (c : Covers a r) : Sound (total a) r := by
  intro l s hm
  rcases List.mem_cons.mp hm with eq | h'
  · exact c.dead l s (List.mem_singleton.mpr eq)
  · exact h _ _ h'

/-- Every event is assigned a transition, even one not starting any accepted word. -/
theorem complete_hits (a : Table W E) (σ : W) (e : E) : Hits (total a) σ e := by
  by_cases h : Hits a σ e
  · obtain ⟨l, s, m, k⟩ := h
    exact ⟨l, s, List.mem_cons_of_mem _ m, k⟩
  · exact ⟨_, _, List.mem_cons_self, h⟩

/-- Target substitution lifts any valid unary rule. -/
theorem map_sound {f : RE W E → RE W E} (h : Sound a r)
    (rule : ∀ {l s}, On l r s → On l t (f s)) : Sound (targets f a) t := by
  intro l s m
  obtain ⟨⟨k, v⟩, h', eq⟩ := List.mem_map.mp m
  cases eq
  exact rule (h _ _ h')

/-- Mapping the target states does not remove any labels. -/
theorem map_hits (f : RE W E → RE W E) (h : Hits a σ e) :
    Hits (targets f a) σ e := by
  obtain ⟨l, s, m, k⟩ := h
  exact ⟨l, f s, List.mem_map.mpr ⟨(l, s), m, rfl⟩, k⟩

/-- A pointwise proof of a derivative rule lifts to a cross product. -/
theorem cross_sound {f : RE W E → RE W E → RE W E} {u : RE W E}
    (h : Sound a r) (k : Sound b t)
    (rule : ∀ {l s m v}, On l r s → On m t v → On (fun σ e => l σ e ∧ m σ e) u (f s v)) :
    Sound (cross f a b) u := by
  intro l s hm
  obtain ⟨⟨p, x⟩, hp, ha⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨q, y⟩, hq, eq⟩ := List.mem_map.mp ha
  cases eq
  exact rule (h _ _ hp) (k _ _ hq)

/-- Intersecting labels suffices when both sides have a transition. -/
theorem cross_hits (f : RE W E → RE W E → RE W E) (h : Hits a σ e) (k : Hits b σ e) :
    Hits (cross f a b) σ e := by
  obtain ⟨l, s, m, u⟩ := h
  obtain ⟨p, t, n, v⟩ := k
  exact ⟨_, _, List.mem_flatMap.mpr ⟨(l, s), m,
    List.mem_map.mpr ⟨(p, t), n, rfl⟩⟩, u, v⟩

/-- Join discharges the missing side by the sink derivative. -/
theorem join_sound {f : RE W E → RE W E → RE W E} {u : RE W E}
    (h : Sound a r) (c : Covers a r) (k : Sound b t) (d : Covers b t)
    (rule : ∀ {l s m v}, On l r s → On m t v → On (fun σ e => l σ e ∧ m σ e) u (f s v)) :
    Sound (join f a b) u := by
  intro l s hm
  simp only [join, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact cross_sound h k @rule l s hm
  · exact cross_sound h d.dead @rule l s hm
  · exact cross_sound c.dead k @rule l s hm

/-- A join includes the union of the two label supports. -/
theorem join_hits (f : RE W E → RE W E → RE W E) (h : Hits a σ e ∨ Hits b σ e) :
    Hits (join f a b) σ e := by
  by_cases ha : Hits a σ e
  · by_cases hb : Hits b σ e
    · obtain ⟨l, s, m, k⟩ := cross_hits f ha hb
      exact ⟨l, s, by simp [join, m], k⟩
    · have hd : Hits [dual b] σ e := ⟨_, _, List.mem_singleton_self _, hb⟩
      obtain ⟨l, s, m, k⟩ := cross_hits f ha hd
      exact ⟨l, s, by simp [join, m], k⟩
  · have hd : Hits [dual a] σ e := ⟨_, _, List.mem_singleton_self _, ha⟩
    obtain ⟨l, s, m, k⟩ := cross_hits f hd (h.resolve_left ha)
    exact ⟨l, s, by simp [join, m], k⟩

/-- Correctness of the annotated next-event algorithm, including mixed intersections. -/
theorem next_correct (r : RE W E) : Sound (next r) r ∧ Covers (next r) r := by
  induction r with
  | zero | eps =>
    constructor
    · intro l s h
      simp only [next, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.1]
      exact fun _ _ k => k.elim
    · intro σ e w h
      simp [RE.lang] at h
  | lit l =>
    constructor
    · intro p t h
      simp only [next, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.1, h.2]
      intro σ e k w
      simp [RE.lang, and_assoc, k]
    · intro σ e w h
      obtain ⟨x, eq, k⟩ := h
      cases eq
      exact ⟨l, .eps, List.mem_singleton_self _, k⟩
  | star r h =>
    refine ⟨map_sound h.1 (fun d => d.star), ?_⟩
    intro σ e w k
    obtain ⟨a, b, _, ha, _⟩ := Many.uncons.mp k
    exact map_hits _ (h.2 _ _ a ha)
  | neg r h =>
    exact ⟨map_sound (complete_sound h.1 h.2) (fun d => d.neg),
      fun σ e _ _ => map_hits _ (complete_hits _ σ e)⟩
  | meet r t h k =>
    exact ⟨cross_sound h.1 k.1 (fun d f => d.meet f),
      fun _ _ _ z => cross_hits _ (h.2 _ _ _ z.1) (k.2 _ _ _ z.2)⟩
  | alt r t h k =>
    exact ⟨join_sound h.1 h.2 k.1 k.2 (fun d f => d.alt f),
      fun _ _ _ z => join_hits _ (Or.imp (h.2 _ _ _) (k.2 _ _ _) z)⟩
  | cat r t h k =>
    rw [next]
    split
    next hn =>
      refine ⟨join_sound h.1 h.2 k.1 k.2 (fun d f => d.both f hn), ?_⟩
      intro σ e w z
      apply join_hits
      rcases SeqLang.uncons.mp z with ⟨a, b, _, ha, _⟩ | ⟨_, hb⟩
      · exact .inl (h.2 _ _ _ ha)
      · exact .inr (k.2 _ _ _ hb)
    next hn =>
      refine ⟨map_sound h.1 (fun d => d.cat t (Bool.eq_false_iff.mpr hn)), ?_⟩
      intro σ e w z
      rcases SeqLang.uncons.mp z with ⟨a, b, _, ha, _⟩ | ⟨ha, _⟩
      · exact map_hits _ (h.2 _ _ _ ha)
      · exact (hn ((r.nullable σ).mpr ha)).elim

end Table

end Papers.derivative_guided_symbolic_execution
