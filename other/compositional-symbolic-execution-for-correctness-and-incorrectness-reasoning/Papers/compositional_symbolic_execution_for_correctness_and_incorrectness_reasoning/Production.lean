module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Assertions

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- The symbolic substitution applied to a single, possibly pure, assertion. -/
@[expose] noncomputable def chunk (θ : Sub) (q : Simple) : Chunk :=
  fun e => q.eval (θ.val e)

/-- Write a pure condition to the path, or emit a cell/predicate with the conditions
needed for successful evaluation. The address disjointness check is in Sym.add. -/
inductive Emit (θ : Sub) : List Simple → Res → PC → Prop where
  | nil : Emit θ [] [] (fun _ => True)
  | pure {l r p} (q : Simple) (tail : Emit θ l r p) :
      Emit θ (q :: l) r (fun e => chunk θ q e = some .pure ∧ p e)
  | spatial {l r p} (q : Simple) (tail : Emit θ l r p) :
      Emit θ (q :: l) (chunk θ q :: r)
        (fun e => (∃ v, chunk θ q e = some v ∧ v ≠ .pure) ∧ p e)

/-- Produce a satisfiable branch of a finite disjunction. Unsatisfiable branches are cut. -/
@[expose] def Produce (Q : List (List Simple)) (θ : Sub) (s t : Sym) : Prop :=
  ∃ qs ∈ Q, ∃ r p, Emit θ qs r p ∧ sat (s.add r p).pc ∧ t = s.add r p

variable {s t : Sym} {d : Preds} {θ : Sub} {e : Env} {r : Res} {p : PC}
  {qs : List Simple} {Q : List (List Simple)}

/-- An emitted branch represents exactly the matched disjunct whenever its guard holds. -/
theorem Emit.mean (a : Emit θ qs r p) (hp : p e) :
    models d e r = allOf d (θ.val e) qs := by
  induction a with
  | nil => rfl
  | @pure l r p q _ ih =>
    have hm : interp d (θ.val e) q = emp := by
      change meaning d (chunk θ q e) = emp
      rw [hp.1]
      rfl
    change models d e r = star (interp d (θ.val e) q) (allOf d (θ.val e) l)
    rw [hm, emp_star]
    exact ih hp.2
  | @spatial l r p q _ ih =>
    change star (interp d (θ.val e) q) (models d e r) = _
    rw [ih hp.2]
    rfl

/-- Every concrete model selects a branch before the check for overlap. -/
theorem emit_complete {h : Heap} (m : allOf d (θ.val e) qs h) :
    ∃ r p, Emit θ qs r p ∧ p e ∧ models d e r h := by
  induction qs generalizing h with
  | nil => exact ⟨_, _, .nil, trivial, m⟩
  | cons q qs ih =>
    obtain ⟨a, b, j, ha, hb⟩ := m
    obtain ⟨r, p, em, hp, mb⟩ := ih hb
    change meaning d (chunk θ q e) a at ha
    cases hq : chunk θ q e with
    | none => rw [hq] at ha; contradiction
    | some v =>
      by_cases eq : v = .pure
      · subst v
        rw [hq] at ha
        change a = empty at ha
        subst a
        rw [j.symm.drop]
        exact ⟨_, _, .pure q em, ⟨hq, hp⟩, mb⟩
      · exact ⟨_, _, .spatial q em, ⟨⟨v, hq, eq⟩, hp⟩, a, b, j, ha, mb⟩

/-- Figure 4, Properties 1, 2 and 4 for produce. The witness is independent of ε. -/
theorem produce_sound (a : Produce Q θ s t) (w : s.wf) :
    t.sto = s.sto ∧ t.wf ∧ (∀ z, t.pc z → s.pc z) ∧
      ∃ u, t.res = s.res ++ u ∧
        ∀ z h, t.pc z → models d z u h → anyOf d (θ.val z) Q h := by
  obtain ⟨l, hl, r, p, em, sat', rfl⟩ := a
  refine ⟨rfl, ⟨sat', ?_⟩, fun _ h => h.1, r, rfl, ?_⟩
  · exact fun z h => ⟨(w.2 z h.1).1, h.2.2⟩
  · intro z h hp hm
    rw [em.mean hp.2.1] at hm
    exact ⟨l, hl, hm⟩

/-- Figure 4, Property 7. Completeness retains the original valuation. -/
theorem produce_complete {σ : State} {h h' : Heap} (a : s.holds d e σ)
    (m : anyOf d (θ.val e) Q h) (j : Join σ.heap h h') :
    ∃ r p, Produce Q θ s (s.add r p) ∧ p e ∧ models d e r h ∧
      (s.add r p).holds d e ⟨σ.sto, h'⟩ := by
  obtain ⟨qs, hq, ma⟩ := m
  obtain ⟨r, p, em, hp, mh⟩ := emit_complete ma
  have z := Sym.compose a mh hp j
  exact ⟨r, p, ⟨qs, hq, r, p, em, ⟨e, z.1⟩, rfl⟩, hp, mh, z⟩

/-- A branch of figure 4's production interface without reference to an implementation. -/
@[expose] def ProductionContract (d : Preds) (Q : List (List Simple)) (θ : Sub)
    (s : Sym) (run : Sym → Prop) : Prop :=
  (∀ t, run t → t.sto = s.sto ∧ t.wf ∧ (∀ z, t.pc z → s.pc z) ∧
    ∃ u, t.res = s.res ++ u ∧
      ∀ z h, t.pc z → models d z u h → anyOf d (θ.val z) Q h) ∧
  (∀ z σ h h', s.holds d z σ → anyOf d (θ.val z) Q h → Join σ.heap h h' →
    ∃ r p, run (s.add r p) ∧ p z ∧ models d z r h)

/-- Theorem 6, production half. This implementation works even if some expressions
are not covered, in which case strict evaluation rules out a satisfying model. -/
theorem theorem6_produce (w : s.wf) :
    ProductionContract d Q θ s (Produce Q θ s) := by
  refine ⟨fun _ h => produce_sound h w, ?_⟩
  intro z σ h h' hs hm j
  obtain ⟨r, p, hr, hp, hv, _⟩ := produce_complete hs hm j
  exact ⟨r, p, hr, hp, hv⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
