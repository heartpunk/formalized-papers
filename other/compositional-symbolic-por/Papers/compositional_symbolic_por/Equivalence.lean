module

/- Source paper attribution (adapted work):
Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen,
“Compositional Correctness and Completeness for Symbolic Partial Order Reduction”,
CONCUR 2023, article 9. https://doi.org/10.4230/LIPIcs.CONCUR.2023.9
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties.
This AI-assisted adaptation gives Lean definitions, proofs and checks. No endorsement
by the authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_por.Direct

public section

namespace Papers.compositional_symbolic_por

/-- Definition 3.1. Permutation and store and path agreement are all required. -/
structure SEq (t u : Sym) : Prop where
  /-- The same events with multiplicities. -/
  perm : t.events.Perm u.events
  /-- Equality as syntax for each initial substitution. -/
  store : ∀ σ, finalSub σ t = finalSub σ u
  /-- Logical equivalence of path conditions. -/
  path : ∀ v, Feasible v t ↔ Feasible v u

/-- Definition 3.2. Concrete equivalence quantifies over every initial valuation. -/
structure CEq (t u : Con) : Prop where
  /-- The same assignments with multiplicities. -/
  perm : t.events.Perm u.events
  /-- Equality for every valuation. -/
  store : ∀ v, finalVal v t = finalVal v u

/-- Symbolic equivalence is reflexive. -/
theorem SEq.refl (t : Sym) : SEq t t := ⟨.refl _, fun _ => rfl, fun _ => .rfl⟩

/-- Concrete equivalence is reflexive. -/
theorem CEq.refl (t : Con) : CEq t t := ⟨.refl _, fun _ => rfl⟩

variable {s t u : Sym} {p q r : Con}

/-- Symbolic equivalence is symmetric. -/
theorem SEq.symm (h : SEq s t) : SEq t s :=
  ⟨h.perm.symm, fun σ => (h.store σ).symm, fun v => (h.path v).symm⟩

/-- Concrete equivalence is symmetric. -/
theorem CEq.symm (h : CEq p q) : CEq q p :=
  ⟨h.perm.symm, fun v => (h.store v).symm⟩

/-- Symbolic equivalence is transitive. -/
theorem SEq.trans (h : SEq s t) (k : SEq t u) : SEq s u :=
  ⟨h.perm.trans k.perm, fun σ => (h.store σ).trans (k.store σ),
    fun v => (h.path v).trans (k.path v)⟩

/-- Concrete equivalence is transitive. -/
theorem CEq.trans (h : CEq p q) (k : CEq q r) : CEq p r :=
  ⟨h.perm.trans k.perm, fun v => (h.store v).trans (k.store v)⟩

/-- Equivalence laws for Definition 3.1. -/
theorem symbolic_equivalence : Equivalence SEq :=
  ⟨SEq.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- Equivalence laws for Definition 3.2. -/
theorem concrete_equivalence : Equivalence CEq :=
  ⟨CEq.refl, fun h => h.symm, fun h k => h.trans k⟩

namespace Artifact

/-- CONCUR23 PartialOrderReduction.v:21–22, with Boolean agreement expressed as an iff. -/
@[expose] def SameS (s t : Sym) : Prop :=
  (∀ σ, finalSub σ s = finalSub σ t) ∧ ∀ v, Feasible v s ↔ Feasible v t

/-- The artifact tests equality of the two Booleans at every valuation. -/
theorem sameS_iff : SameS s t ↔
    (∀ σ, finalSub σ s = finalSub σ t) ∧ ∀ v, (pc s).eval v = (pc t).eval v := by
  unfold SameS Feasible
  exact and_congr_right fun _ => forall_congr' fun v => by
    cases (pc s).eval v <;> cases (pc t).eval v <;> simp

/-- Traces.v:127–132 puts the newest guard first. Definition 2.10 puts it last. -/
@[expose] def rocqPC : Sym → Guard
  | .empty => .yes
  | .snoc t (.write _) => rocqPC t
  | .snoc t (.test g) => .and (g.sub (subst t)) (rocqPC t)

/-- The guard trees can differ even for a single test. -/
theorem pc_syntax : rocqPC (.snoc .empty (.test .no)) ≠ pc (.snoc .empty (.test .no)) := by
  intro h
  cases h

/-- Conjunction order has no effect on the Boolean consumed by path equivalence. -/
theorem rocqPC_eval (v : Val) (p : Sym) : (rocqPC p).eval v = (pc p).eval v := by
  induction p with
  | empty => rfl
  | snoc _ e ih =>
    cases e with
    | write => exact ih
    | test => simp only [rocqPC, pc, Guard.eval, ih, Bool.and_comm]

/-- Recover path_equiv__S with the artifact's actual order of conjunctions. -/
theorem sameS_rocq : SameS s t ↔
    (∀ σ, finalSub σ s = finalSub σ t) ∧ ∀ v, (rocqPC s).eval v = (rocqPC t).eval v := by
  simp only [rocqPC_eval]
  exact sameS_iff

/-- CONCUR23 PartialOrderReduction.v:153, with no permutation requirement. -/
@[expose] def SameC (p q : Con) : Prop := ∀ v, finalVal v p = finalVal v q

/-- Forget only the permutation witness from Definition 3.1. -/
theorem of_symbolic (h : SEq s t) : SameS s t := ⟨h.store, h.path⟩

/-- Forget only the permutation witness from Definition 3.2. -/
theorem of_concrete (h : CEq p q) : SameC p q := h.store

/-- Extension by one symbolic event preserves equivalence. -/
theorem SameS.snoc (h : SameS s t) (e : Event) : SameS (s.snoc e) (t.snoc e) := by
  refine ⟨?_, ?_⟩
  · intro σ
    cases e <;> simp only [finalSub, h.1 σ]
  · intro v
    cases e with
    | write => exact h.2 v
    | test b =>
      have hs : subst s = subst t := h.1 Expr.var
      rw [feasible_test, feasible_test, hs, h.2 v]

/-- Extension by one concrete event preserves equivalence. -/
theorem SameC.snoc (h : SameC p q) (w : Write) : SameC (p.snoc w) (q.snoc w) := by
  intro v
  simp only [finalVal, h v]

end Artifact

/-- Extension by one symbolic event preserves Definition 3.1. -/
theorem SEq.snoc (h : SEq s t) (e : Event) : SEq (s.snoc e) (t.snoc e) :=
  let k := (Artifact.of_symbolic h).snoc e
  ⟨h.perm.append_right [e], k.1, k.2⟩

/-- Extension by one concrete event preserves Definition 3.2. -/
theorem CEq.snoc (h : CEq p q) (w : Write) : CEq (p.snoc w) (q.snoc w) :=
  ⟨h.perm.append_right [w], (Artifact.of_concrete h).snoc w⟩

/-- Transport across a common symbolic suffix. -/
theorem SEq.cat (h : SEq s t) (z : Sym) : SEq (s.cat z) (t.cat z) := by
  induction z with
  | empty => exact h
  | snoc _ e ih => exact ih.snoc e

/-- Transport across a common concrete suffix. -/
theorem CEq.cat (h : CEq p q) (z : Con) : CEq (p.cat z) (q.cat z) := by
  induction z with
  | empty => exact h
  | snoc _ w ih => exact ih.snoc w

/-- Symbolic heads transport any relation stable under extension. -/
theorem sym_head_transport {U : Sym → Sym → Prop}
    (extend : ∀ {s t}, U s t → ∀ e, U (s.snoc e) (t.snoc e)) :
    Matches SHead SHead U (fun _ => True) := by
  intro a b t u t' h step _
  cases step with
  | assign => exact ⟨_, .assign, extend h _⟩
  | yes => exact ⟨_, .yes, extend h _⟩
  | no => exact ⟨_, .no, extend h _⟩
  | enter => exact ⟨_, .enter, extend h _⟩
  | exit => exact ⟨_, .exit, extend h _⟩
  | seq => exact ⟨_, .seq, h⟩
  | par => exact ⟨_, .par, h⟩

/-- The concrete version also preserves the selected branch. -/
theorem con_head_transport {W : Con → Con → Prop} (v : Val)
    (extend : ∀ {p q}, W p q → ∀ e, W (p.snoc e) (q.snoc e))
    (agree : ∀ {p q}, W p q → finalVal v p = finalVal v q) :
    Matches (CHead v) (CHead v) W (fun _ => True) := by
  intro a b p q p' h step _
  cases step with
  | assign => exact ⟨_, .assign, extend h _⟩
  | yes g => exact ⟨_, .yes (by rw [← agree h]; exact g), h⟩
  | no g => exact ⟨_, .no (by rw [← agree h]; exact g), h⟩
  | enter g => exact ⟨_, .enter (by rw [← agree h]; exact g), h⟩
  | exit g => exact ⟨_, .exit (by rw [← agree h]; exact g), h⟩
  | seq => exact ⟨_, .seq, h⟩
  | par => exact ⟨_, .par, h⟩

/-- Lemma 3.4, symbolic steps. -/
theorem sym_transport : Matches SStep SStep SEq (fun _ => True) :=
  Matches.context (sym_head_transport SEq.snoc)

/-- Lemma 3.4, concrete steps. -/
theorem con_transport (v : Val) : Matches (CStep v) (CStep v) CEq (fun _ => True) :=
  Matches.context (con_head_transport v CEq.snoc (fun h => h.store v))

/-- Theorem 3.5, abstraction congruence. -/
theorem abstraction_congruence {v : Val} (a : Abstracts v s p) (h : SEq s t) (k : CEq p q) :
    Abstracts v t q := by
  refine ⟨(h.path v).mp a.1, ?_⟩
  have hs : subst s = subst t := h.store Expr.var
  rw [← k.store v, ← hs, a.2]

/-- An assignment-only trace considered as a symbolic trace. -/
@[expose] def liftWrites : Con → Sym
  | .empty => .empty
  | .snoc u w => .snoc (liftWrites u) (.write w)

/-- The general observation at the end of Example 3.6. -/
theorem writes_abstract (v : Val) (t : Con) : Abstracts v (liftWrites t) t := by
  induction t with
  | empty => exact empty_abstracts v
  | snoc _ w ih => exact ih.write w

/-- Equality of the final substitution implies equality of concrete folds. -/
theorem writes_store (v : Val) (h : SEq (liftWrites p) (liftWrites q)) :
    finalVal v p = finalVal v q := by
  have hs : subst (liftWrites p) = subst (liftWrites q) := h.store Expr.var
  rw [(writes_abstract v p).2, (writes_abstract v q).2, hs]

end Papers.compositional_symbolic_por
