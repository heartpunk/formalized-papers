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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Calls

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

open Core

/-- The body of p is a finite disjunction of existentially quantified conjunctions.
Each branch gives a choice of witnesses followed by the learned output arguments. -/
structure Definition where
  /-- Alternative matrices of the predicate body. -/
  branches : List (List Simple)
  /-- Predicate token built from the ins and learned outs. -/
  packed : Sub → Chunk

/-- A branch entails the predicate after instantiating its parameters and witnesses. -/
@[expose] def Definition.intro (D : Definition) (d : Preds) : Prop :=
  ∀ l ∈ D.branches, ∀ ρ z h, allOf d (ρ.val z) l h → meaning d (D.packed ρ z) h

/-- Fold appends a predicate instance, leaving the path and store of the frame intact. -/
@[expose] def pack (t : Sym) (x : Chunk) : Sym := { t with res := x :: t.res }

/-- The fold rule after evaluating the predicate's in-parameters. The substitution
returned by consume determines the out-parameters. -/
inductive Fold (D : Definition) (cons : ConsumeOp) (m : Mode) (θ : Sub) (s : Sym) :
    Sym → Prop where
  | step {q : List Simple} {ρ : Sub} {t : Sym}
      (mem : q ∈ D.branches) (pre : cons m q θ s ρ t) : Fold D cons m θ s (pack t (D.packed ρ))

/-- Abort at fold if every branch aborts. -/
@[expose] def foldAbort (D : Definition) (ops : Ops) (θ : Sub) (s : Sym) : Prop :=
  ∀ q ∈ D.branches, ops.abort q θ s

variable {d : Preds} {e : Env} {σ : State} {s t : Sym} {ops : Ops}
  {D : Definition} {θ : Sub}

/-- OX fold preserves every model on a nonaborting branch. -/
theorem fold_ox (introD : D.intro d)
    (laws : ∀ q ∈ D.branches,
      ConsumptionContract d .ox q θ s (ops.cons .ox q θ s) (ops.abort q θ s))
    (safe : ¬foldAbort D ops θ s) (h : s.holds d e σ) :
    ∃ u, Fold D ops.cons .ox θ s u ∧ u.holds d e σ := by
  have someQ : ∃ q ∈ D.branches, ¬ops.abort q θ s := by
    apply Classical.byContradiction
    exact fun hn => safe fun q hq => Classical.byContradiction (fun f => hn ⟨q, hq, f⟩)
  obtain ⟨q, hq, hx⟩ := someQ
  obtain ⟨ρ, t, _, hc, ht⟩ := (laws q hq).2 rfl hx _ _ h
  obtain ⟨a, b, j, ha, hb⟩ := ((laws q hq).1 _ _ hc).decompose ht.1 h
  exact ⟨_, .step hq hc, ht.1, hb.2.1, a, b, j, introD q hq ρ e a ha, hb.2.2⟩

/-- The UX argument in App. D.4 needs a model of the original resource at this ε.
Strict exactness then identifies the two models of the predicate, even if their
disjuncts or existential witnesses differ. -/
theorem fold_ux_with_model (introD : D.intro d)
    (exactD : ∀ ρ z, Exact (meaning d (D.packed ρ z)))
    (laws : ∀ q ∈ D.branches, ∀ ρ u, ops.cons .ux q θ s ρ u → Removed d .ux q θ s ρ u)
    (run : Fold D ops.cons .ux θ s t) (h : t.holds d e σ)
    (inhabited : ∃ k, models d e s.res k) : s.holds d e σ := by
  cases run with
  | @step q ρ u hq pre =>
    obtain ⟨sto, _, _, inc, _, _, r, split, sound, _⟩ := laws q hq ρ u pre
    obtain ⟨k, mk⟩ := inhabited
    rw [models_perm _ _ split, models_append] at mk
    obtain ⟨a, _, _, ma, _⟩ := mk
    obtain ⟨hp, st, x, f, j, hx, hf⟩ := h
    have hb := introD q hq ρ e a (sound e a hp ma)
    have eq := exactD ρ e hb hx
    subst x
    refine ⟨inc e hp, ?_, ?_⟩
    · exact (congrFun sto e).symm.trans st
    · rw [models_perm _ _ split, models_append]
      exact ⟨_, _, j, ma, hf⟩

/-- A predicate selected by consPred after the input comparison, with its remainder. -/
@[expose] def Takes (s t : Sym) (x : Chunk) : Prop :=
  t.sto = s.sto ∧ s.res.Perm (x :: t.res) ∧ (∀ z, t.pc z → s.pc z)

/-- Unfold replaces the selected predicate by a production of its body. Witnesses for
the chosen branch are fresh symbolic variables in the substitution. -/
@[expose] def Unfold (ops : Ops) (D : Definition) (s u : Sym) : Prop :=
  ∃ t ρ, Takes s t (D.packed ρ) ∧ ops.prod D.branches ρ t u

/-- Any output of unfold can be folded back logically, without heap uniqueness. -/
theorem unfold_ux (introD : D.intro d)
    (laws : ∀ t ρ, Takes s t (D.packed ρ) →
      ProductionContract d D.branches ρ t (ops.prod D.branches ρ t))
    (run : Unfold ops D s t) (h : t.holds d e σ) : s.holds d e σ := by
  obtain ⟨u, ρ, tk, post⟩ := run
  obtain ⟨sto, _, inc, r, eq, sound⟩ := (laws _ _ tk).1 _ post
  obtain ⟨hp, st, mh⟩ := h
  rw [eq, models_append] at mh
  obtain ⟨f, a, j, hf, ha⟩ := mh
  obtain ⟨l, hl, hm⟩ := sound e a hp ha
  refine ⟨tk.2.2 e (inc _ hp), (congrFun (sto.trans tk.1) e).symm.trans st, ?_⟩
  rw [models_perm _ _ tk.2.1]
  exact ⟨a, f, j.symm, introD l hl _ _ _ hm, hf⟩

/-- Successful predicate selection at ε leaves a frame that can be extended when fresh
symbols are introduced. The body is a disjunction with existentially bound witnesses.
The premise enumerates those witnesses in terms of the chosen predicate model. -/
theorem unfold_ox {u : Sym} {x : Chunk} (pick : Takes s u x) (hp : u.pc e)
    (extendFrame : ∀ δ σ, Extends e δ → u.holds d e σ → u.holds d δ σ)
    (body : ∀ h, meaning d (x e) h →
      ∃ ρ δ, Extends e δ ∧ D.packed ρ = x ∧ anyOf d (ρ.val δ) D.branches h)
    (laws : ∀ ρ, D.packed ρ = x →
      ProductionContract d D.branches ρ u (ops.prod D.branches ρ u))
    (hs : s.holds d e σ) :
    ∃ t δ, Unfold ops D s t ∧ Extends e δ ∧ t.holds d δ σ := by
  obtain ⟨_, st, mh⟩ := hs
  rw [models_perm _ _ pick.2.1] at mh
  obtain ⟨a, f, j, ha, hf⟩ := mh
  obtain ⟨ρ, δ, ext, eq, hm⟩ := body a ha
  have hf' : u.holds d e ⟨σ.sto, f⟩ := ⟨hp, (congrFun pick.1 e).trans st, hf⟩
  have hδ := extendFrame δ _ ext hf'
  obtain ⟨r, p, prod, hp', mr⟩ := (laws ρ eq).2 δ _ _ _ hδ hm j.symm
  exact ⟨_, δ, ⟨u, ρ, eq ▸ pick, prod⟩, ext, Sym.compose (σ := ⟨σ.sto, f⟩) hδ mr hp' j.symm⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
