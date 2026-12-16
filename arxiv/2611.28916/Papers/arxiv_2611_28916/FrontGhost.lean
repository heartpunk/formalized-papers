module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontLemma

public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Ghost commands and induction on lemma measures -/

/-- A condition may be undefined. -/
abbrev Test (W S : Type) := W → S → Option Bool

/-- Figure 5 and §4. Constructor matches compile to ordered tests after
instantiating branch-local names, preserving the first-match convention. -/
inductive Ghost (W S : Type) where
  | skip
  | seq (a b : Ghost W S)
  | branch (t : Test W S) (a b : Ghost W S)
  | fail (reason : String)
  | use (e : Entry W S) (args : W → W)
  | fold (a b : Path W S) (defining : ∀ θ s, a θ s ↔ b θ s)
  | unfold (a b : Path W S) (defining : ∀ θ s, a θ s ↔ b θ s)
  | check (g : Guard W S)

variable {W S : Type}

/-- Path-condition strengthening. -/
@[expose] def restrict (p : Path W S) (t : Test W S) (v : Option Bool) : Path W S :=
  fun θ s => p θ s ∧ t θ s = v

/-- Replacing an assertion by a predicate with the same interpretation and conversely. -/
@[expose] def replace (d : Resources S) (p a b : Path W S) : Path W S :=
  produce d (consume d p a) b

/-- OX execution of an annotation. A failure preserves reachability of the failing branch.
An unproved global entailment conservatively aborts the path. -/
inductive GExec (d : Resources S) (Λ : Lemmas W S) (M : Measure W) :
    Ghost W S → Path W S → Outcome → Path W S → Prop where
  | skip {p} : GExec d Λ M .skip p .ok p
  | seq {a b p u k v} : GExec d Λ M a p .ok u → GExec d Λ M b u k v →
      GExec d Λ M (.seq a b) p k v
  | stop {a b p u} : GExec d Λ M a p .abort u → GExec d Λ M (.seq a b) p .abort u
  | branch {a b p t k u} (v : Bool) :
      GExec d Λ M (if v then a else b) (restrict p t (some v)) k u →
      GExec d Λ M (.branch t a b) p k u
  | badTest {a b p t} : GExec d Λ M (.branch t a b) p .abort (restrict p t none)
  | fail {p reason} : GExec d Λ M (.fail reason) p .abort p
  | use {e args p} : Applicable d Λ M p e args →
      GExec d Λ M (.use e args) p .ok (applied d p e.claim args)
  | badUse {e args p} : ¬ Applicable d Λ M p e args →
      GExec d Λ M (.use e args) p .abort p
  | fold {a b eq p} : Available d p a →
      GExec d Λ M (.fold a b eq) p .ok (replace d p a b)
  | unfold {a b eq p} : Available d p b →
      GExec d Λ M (.unfold a b eq) p .ok (replace d p b a)
  | badFold {a b eq p} : ¬ Available d p a → GExec d Λ M (.fold a b eq) p .abort p
  | badUnfold {a b eq p} : ¬ Available d p b → GExec d Λ M (.unfold a b eq) p .abort p
  | check {g p u} : Check g p u → GExec d Λ M (.check g) p .ok u

variable {d : Resources S} {Λ : Lemmas W S} {M : Measure W} {θ : W} {s : S}
    {p u : Path W S} {a : Ghost W S}

/-- The abort guard in Theorem 4.2. Ghost steps have no miss outcome. -/
@[expose] def GhostSafe (d : Resources S) (Λ : Lemmas W S) (M : Measure W)
    (a : Ghost W S) (p : Path W S) : Prop :=
  ∀ u, GExec d Λ M a p .abort u → ¬ Sat u

/-- A fold or unfold preserves every input model when the definition applies. -/
theorem replace_ox {l r : Path W S} (eq : Entails l r) (ready : Available d p l)
    (h : p θ s) : replace d p l r θ s := by
  obtain ⟨x, f, j, hl⟩ := ready θ s h
  exact ⟨x, f, j, eq _ _ hl, s, x, h, j, hl⟩

/-- Theorem 4.2. The same concrete state and interpretation satisfy a successful result. -/
theorem ghost_ox (valid : Below Λ M (numify (M θ))) (h : p θ s)
    (safe : GhostSafe d Λ M a p) : ∃ u, GExec d Λ M a p .ok u ∧ u θ s := by
  induction a generalizing p with
  | skip => exact ⟨_, .skip, h⟩
  | seq a b ih₁ ih₂ =>
    obtain ⟨q, r, m⟩ := ih₁ h fun _ e => safe _ (.stop e)
    obtain ⟨u, t, v⟩ := ih₂ m fun _ e => safe _ (.seq r e)
    exact ⟨_, .seq r t, v⟩
  | branch t a b ih₁ ih₂ =>
    cases e : t θ s with
    | none => exact (safe _ .badTest ⟨θ, s, h, e⟩).elim
    | some v =>
      have k : restrict p t (some v) θ s := ⟨h, e⟩
      have j : GhostSafe d Λ M (if v then a else b) (restrict p t (some v)) :=
        fun _ f => safe _ (.branch v f)
      cases v
      · obtain ⟨u, r, m⟩ := ih₂ k j
        exact ⟨_, .branch false r, m⟩
      · obtain ⟨u, r, m⟩ := ih₁ k j
        exact ⟨_, .branch true r, m⟩
  | fail => exact (safe _ .fail ⟨θ, s, h⟩).elim
  | use e args =>
    have ok : Applicable d Λ M p e args :=
      Classical.byContradiction fun b => safe _ (.badUse b) ⟨θ, s, h⟩
    exact ⟨_, .use ok, apply_ox valid ok h⟩
  | fold a b eq =>
    have ok : Available d p a :=
      Classical.byContradiction fun bad => safe _ (.badFold bad) ⟨θ, s, h⟩
    exact ⟨_, .fold ok, replace_ox (fun ρ x => (eq ρ x).mp) ok h⟩
  | unfold a b eq =>
    have ok : Available d p b :=
      Classical.byContradiction fun bad => safe _ (.badUnfold bad) ⟨θ, s, h⟩
    exact ⟨_, .unfold ok, replace_ox (fun ρ x => (eq ρ x).mpr) ok h⟩
  | check g => exact ⟨_, .check (.step (g.sound h)), h⟩

/-- The initial state in Appendix B.2 uses the identity substitution. -/
@[expose] def beginLemma (d : Resources S) (l : Statement W S) : Path W S :=
  produce d (fun θ f => l.bound θ ∧ d.empty f) l.lhs

/-- Appendix B.2, proof checking with the marked lemma in scope. -/
@[expose] def VerifiedLemma (d : Resources S) (g : Guard W S) (Λ : Lemmas W S)
    (M : Measure W) (l : Statement W S) (a : Ghost W S) : Prop :=
  l.dir = .forward ∧
  ∀ k u, GExec d Λ M a (beginLemma d l) k u → g.keep u →
    k = .ok ∧ Discharged d g u l.rhs

/-- Extend a set of lemmas with one statement, optionally retaining its measure. -/
@[expose] def insertLemma (Λ : Lemmas W S) (l : Statement W S) (b : Bool) : Lemmas W S :=
  fun e => Λ e ∨ e = ⟨l, b⟩

/-- Theorem 4.3. A successful inductive proof adds the unmeasured conclusion. -/
theorem verify_lemma {l : Statement W S} {g : Guard W S} (valid : ValidLemmas Λ)
    (verified : VerifiedLemma d g (insertLemma Λ l true) M l a) :
    ValidLemmas (insertLemma Λ l false) := by
  have all : ∀ n, Below (insertLemma Λ l true) M n := by
    intro n
    induction n with
    | zero =>
      intro e he ρ lt
      rcases he with old | rfl
      · exact (valid _ old).2 ρ
      · exact (Nat.not_lt_zero _ (lt rfl)).elim
    | succ n ih =>
      intro e he ρ lt
      rcases he with old | rfl
      · exact (valid _ old).2 ρ
      have le : numify (M ρ) ≤ n := Nat.le_of_lt_succ (lt rfl)
      rcases Nat.lt_or_eq_of_le le with small | eq
      · exact ih _ (Or.inr rfl) ρ (fun _ => small)
      change l.atEnv ρ
      intro bound
      refine ⟨?_, fun bad => (bad verified.1).elim⟩
      intro _ x h
      obtain ⟨f, emp, j⟩ := d.intro x
      have start : beginLemma d l ρ x := ⟨x, f, j, h, bound, emp⟩
      have safe : GhostSafe d (insertLemma Λ l true) M a (beginLemma d l) := by
        rintro u r ⟨ψ, y, hy⟩
        cases (verified.2 _ _ r (g.sound hy)).1
      rw [← eq] at ih
      obtain ⟨u, run, m⟩ := ghost_ox ih start safe
      exact (verified.2 _ _ run (g.sound m)).2.entails _ _ m
  intro e he
  rcases he with old | rfl
  · exact valid e old
  · exact ⟨rfl, (below_iff _ _).mp all ⟨l, true⟩ (Or.inr rfl)⟩

end Papers.arxiv_2611_28916.Front
