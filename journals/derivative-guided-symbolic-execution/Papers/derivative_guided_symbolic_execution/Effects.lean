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

public import Papers.derivative_guided_symbolic_execution.Enumeration

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Figures 5 and 6. Effects on symbolic states

The common program rules emit at most one action per reduction. The two context
updates are stated separately. An optional restriction to enumerated transitions
will let us prove completeness for the actual choices constructed by §6.
-/

/-- A reduction may refine a path condition or inspect or extend the trace. -/
inductive Action (W E : Type) where
  | skip
  | assume (φ : W → Prop)
  | admitTrace (r : RE W E)
  | append (r : RE W E)

variable {W E : Type}

namespace Action

/-- Figure 5, path condition update. -/
@[expose] def refinePC : Action W E → (W → Prop) → W → Prop
  | .assume ψ, φ => fun σ => φ σ ∧ ψ σ
  | _, φ => φ

/-- A satisfying valuation after a step also satisfies the prior path condition. -/
theorem prior (a : Action W E) {φ : W → Prop} {σ : W} (h : a.refinePC φ σ) : φ σ := by
  cases a with
  | assume => exact h.1
  | _ => exact h

/-- Figure 5, naïve trace update. -/
@[expose] def update : Action W E → RE W E → RE W E
  | .admitTrace r, s => s.meet r
  | .append r, s => s.cat r
  | _, s => s

end Action

/-- Allow arbitrary witnesses as in Figure 6, or select them by §6. -/
inductive Mode where
  | free
  | search

/-- Underapproximation premise, either declarative or via a nullable endpoint. -/
@[expose] def Sample : Mode → Path W E → RE W E → Prop
  | .free, p, r => Sub p r
  | .search, p, r => ∃ t n, (p, t) ∈ layer n r ∧ t.nu = true

/-- Continuation derivative premise, either declarative or via a finite layer. -/
@[expose] def Select : Mode → Path W E → RE W E → RE W E → Prop
  | .free, p, r, t => Derivative p r t
  | .search, p, r, t => ∃ n, (p, t) ∈ layer n r

variable {m : Mode} {p q : Path W E} {r t : RE W E}

/-- An accepting endpoint supplies a valid sample even when the label is empty. -/
theorem Sample.sub (h : Sample m p r) : Sub p r := by
  cases m with
  | free => exact h
  | search =>
    obtain ⟨s, _, k, hn⟩ := h
    exact fun _ _ a => ((layer_sound k).1.sound.test a).mp hn

/-- A selected continuation computes the quotient. -/
theorem Select.sound (h : Select m p r t) : Derivative p r t := by
  cases m with
  | free => exact h
  | search =>
    obtain ⟨_, k⟩ := h
    exact (layer_sound k).1.sound

/-- Both modes can select a trace containing the given accepting word. -/
theorem sample_word (m : Mode) {σ : W} {w : List E} (h : r.lang σ w) :
    ∃ p, Sample m p r ∧ Accept p σ w := by
  obtain ⟨p, t, k, hn, a, b⟩ := sample h
  cases m with
  | free => exact ⟨p, b, a⟩
  | search => exact ⟨p, ⟨t, _, k, hn⟩, a⟩

/-- Both modes cover all words, including those reaching nonaccepting states. -/
theorem select_word (m : Mode) (r : RE W E) (σ : W) (w : List E) :
    ∃ p t, Select m p r t ∧ Accept p σ w := by
  obtain ⟨p, t, k, a⟩ := layer_covers r σ w
  cases m with
  | free => exact ⟨p, t, (layer_sound k).1.sound, a⟩
  | search => exact ⟨p, t, ⟨_, k⟩, a⟩

/-- A derivative context stores its history and the residual safety property. -/
abbrev Context (W E : Type) := Path W E × RE W E

/-- Figure 6. DAdmit keeps the continuation. DAppend differentiates by
the selected prefix, appending its conjunction with the sampled effect. -/
inductive Guided (m : Mode) : Action W E → Context W E → Context W E → Prop where
  | skip {c} : Guided m .skip c c
  | assume {c φ} : Guided m (.assume φ) c c
  | admitTrace {p q v r t} : Sample m q t → Conj p q v → Guided m (.admitTrace t) (p, r) (v, r)
  | append {p q l v r s t} : Sample m q t → Select m l r s → Conj q l v →
      Guided m (.append t) (p, r) (p ++ v, s)

namespace Guided

variable {a : Action W E} {c d : Context W E}

/-- Every algorithmic reduction satisfies the printed declarative rule. -/
theorem forget (h : Guided m a c d) : Guided .free a c d := by
  cases h with
  | skip => exact .skip
  | assume => exact .assume
  | admitTrace s k => exact .admitTrace s.sub k
  | append s l k => exact .append s.sub l.sound k

/-- Lemma 5.14. Preservation of the continuation invariant in one step. -/
theorem preserves (h : Guided m a c d) {post : RE W E}
    (i : Derivative c.1 post c.2) : Derivative d.1 post d.2 := by
  cases h with
  | skip | assume => exact i
  | admitTrace _ k => exact i.restrict (fun σ w z => ((k σ w).mp z).1)
  | append _ l k =>
    exact i.append (l.sound.restrict (fun σ w z => ((k σ w).mp z).2))

/-- Lemma 5.15. The naïve successor with the very same control step
overapproximates the derivative successor. -/
theorem simulates (h : Guided m a c d) (i : Sub c.1 r) : Sub d.1 (a.update r) := by
  cases h with
  | skip | assume => exact i
  | admitTrace s k =>
    intro σ w u
    obtain ⟨v, z⟩ := (k σ w).mp u
    exact ⟨i _ _ v, s.sub _ _ z⟩
  | append s _ k =>
    intro σ w u
    obtain ⟨x, y, eq, hx, hy⟩ := accept_append.mp u
    exact ⟨x, y, eq, i _ _ hx, s.sub _ _ ((k _ _).mp hy).1⟩

/-- Safety remains possible at the predecessor whenever it is possible
at the successor, with one fixed valuation throughout. -/
theorem pull (h : Guided m a c d) {σ : W} {w u : List E}
    (hw : Accept d.1 σ w) (hu : d.2.lang σ u) :
    ∃ x y, Accept c.1 σ x ∧ c.2.lang σ y := by
  cases h with
  | skip | assume => exact ⟨w, u, hw, hu⟩
  | admitTrace _ k => exact ⟨w, u, ((k _ _).mp hw).1, hu⟩
  | append _ l k =>
    obtain ⟨x, y, _, hx, hy⟩ := accept_append.mp hw
    exact ⟨x, y ++ u, hx, l.sound.residual ((k _ _).mp hy).2 hu⟩

/-- Wordwise replacement for Lemma 5.18. A concrete witness determines a cut.
For every history representing the predecessor witness, some guided successor
then represents the given successor witness. No global split of a path is used. -/
theorem lift_word (m : Mode) {σ : W} {w : List E}
    (h : (a.update r).lang σ w) :
    ∃ u, r.lang σ u ∧ ∀ c : Context W E, Accept c.1 σ u →
      ∃ d, Guided m a c d ∧ Accept d.1 σ w := by
  cases a with
  | skip => exact ⟨w, h, fun c k => ⟨c, .skip, k⟩⟩
  | assume => exact ⟨w, h, fun c k => ⟨c, .assume, k⟩⟩
  | admitTrace t =>
    refine ⟨w, h.1, ?_⟩
    rintro ⟨p, s⟩ k
    obtain ⟨q, a, b⟩ := sample_word m (r := t) h.2
    have e := intersect_correct (k.length.trans b.length.symm)
    exact ⟨_, .admitTrace a e, (e _ _).mpr ⟨k, b⟩⟩
  | append t =>
    obtain ⟨x, y, rfl, hx, hy⟩ := h
    refine ⟨x, hx, ?_⟩
    rintro ⟨p, s⟩ k
    obtain ⟨q, a, b⟩ := sample_word m hy
    obtain ⟨l, v, f, g⟩ := select_word m s σ y
    have e := intersect_correct (b.length.trans g.length.symm)
    exact ⟨_, .append a f e, k.append ((e _ _).mpr ⟨b, g⟩)⟩

end Guided

end Papers.derivative_guided_symbolic_execution
