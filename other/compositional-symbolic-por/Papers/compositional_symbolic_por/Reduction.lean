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

public import Papers.compositional_symbolic_por.Independence

public section

namespace Papers.compositional_symbolic_por

variable {α : Type} {E F : α → α → Prop} {R : Rel α}

/-- Definition 4.1. The premise compares the old trace of a direct head step
to the trace in the conclusion. There is no post-step permutation. -/
inductive PORHead (E : α → α → Prop) (R : Rel α) : Rel α where
  | choose {s r t u t'} (eq : E t u) (step : R s t r t') : PORHead E R s u r t'

/-- The two context rules of Definition 4.1. -/
abbrev POR (E : α → α → Prop) (R : Rel α) := Under (PORHead E R)

/-- Symbolic partial order reduction. -/
abbrev SPOR := POR SEq SHead

/-- Concrete partial order reduction. -/
abbrev CPOR (v : Val) := POR CEq (CHead v)

/-- Choosing a representative commutes with lifting through a context. -/
theorem por_iff {s r : Stmt} {u t' : α} :
    POR E R s u r t' ↔ ∃ t, E t u ∧ Under R s t r t' := by
  constructor
  · intro step
    cases step with
    | ctx c h =>
      cases h with
      | choose eq d => exact ⟨_, eq, .ctx c d⟩
  · rintro ⟨_, eq, step⟩
    cases step with
    | ctx c h => exact .ctx c (.choose eq h)

/-- Definition 4.1 contains every direct step. -/
theorem por_includes (eq : Equivalence E) {s r : Stmt} {t u : α} (step : Under R s t r u) :
    POR E R s t r u := por_iff.mpr ⟨t, eq.refl t, step⟩

/-- Both directions in Theorem 4.3, oriented from the computation supplied. -/
structure Reduction (D P : Rel α) (E : α → α → Prop) : Prop where
  /-- Reduced to direct. -/
  toDirect : Matches P D E (fun _ => True)
  /-- Direct to reduced. -/
  toReduced : Matches D P E (fun _ => True)

/-- Last-step induction gives the two arrows of Corollary 4.4. -/
theorem Reduction.run {D P : Rel α} (h : Reduction D P E) : Reduction (Run D) (Run P) E :=
  ⟨Matches.run h.toDirect (by intro _ _ _ _ _ _; trivial),
   Matches.run h.toReduced (by intro _ _ _ _ _ _; trivial)⟩

/-- Parametric form of Theorem 4.3. The relation used to pick representatives
can be any finer equivalence. The conclusion uses the semantic equivalence E. -/
theorem reduction_of_subrelation (eq : Equivalence E) (sub : ∀ {t u}, F t u → E t u)
    (refl : ∀ u, F u u) (compat : Matches (Under R) (Under R) E (fun _ => True)) :
    Reduction (Under R) (POR F R) E := by
  constructor
  · intro s r t u t' a step _
    obtain ⟨p, h, d⟩ := por_iff.mp step
    exact compat (eq.trans (sub h) a) d trivial
  · intro s r t u t' a step _
    obtain ⟨u', d, b⟩ := compat a step trivial
    exact ⟨u', por_iff.mpr ⟨u, refl u, d⟩, b⟩

/-- Theorem 4.3 for any equivalence supporting Lemma 3.4. -/
theorem reduction_of_transport (eq : Equivalence E)
    (compat : Matches (Under R) (Under R) E (fun _ => True)) :
    Reduction (Under R) (POR E R) E :=
  reduction_of_subrelation eq (fun h => h) eq.refl compat

/-- Theorem 4.3, symbolic pair. -/
theorem symbolic_por_bisim : Reduction SStep SPOR SEq :=
  reduction_of_transport symbolic_equivalence sym_transport

/-- Theorem 4.3, concrete pair. -/
theorem concrete_por_bisim (v : Val) : Reduction (CStep v) (CPOR v) CEq :=
  reduction_of_transport concrete_equivalence (con_transport v)

/-- Corollary 4.4, symbolic pair. -/
theorem symbolic_por_runs : Reduction (Run SStep) (Run SPOR) SEq :=
  symbolic_por_bisim.run

/-- Corollary 4.4, concrete pair. -/
theorem concrete_por_runs (v : Val) : Reduction (Run (CStep v)) (Run (CPOR v)) CEq :=
  (concrete_por_bisim v).run

/-- The reduced feasibility condition propagates backwards even when the
representative chosen by a step differs from the incoming trace. -/
theorem por_prefix_of_subrelation {U : Sym → Sym → Prop}
    (sub : ∀ {t u}, U t u → SEq t u) (v : Val) :
    PrefixClosed (POR U SHead) (Feasible v) := by
  intro s t r u step ok
  obtain ⟨_, eq, d⟩ := por_iff.mp step
  exact ((sub eq).path v).mp (direct_prefix v d ok)

/-- Lemma 2.11 for Definition 4.1. -/
theorem por_prefix (v : Val) : PrefixClosed SPOR (Feasible v) :=
  por_prefix_of_subrelation (fun h => h) v

/-- Symbolic head transport needs only extension by one event. -/
theorem sym_reorder_transport (I : Event → Event → Prop) :
    Matches SStep SStep (Reorder I) (fun _ => True) :=
  Matches.context (sym_head_transport Reorder.snoc)

/-- Concrete head transport additionally requires the same final valuation. -/
theorem con_reorder_transport (I : Write → Write → Prop)
    (sub : ∀ {t u}, Reorder I t u → CEq t u) (v : Val) :
    Matches (CStep v) (CStep v) (Reorder I) (fun _ => True) :=
  Matches.context (con_head_transport v Reorder.snoc (fun h => (sub h).store v))

/-- The symbolic half of the artifact's POR module works for arbitrary
exchange generators. It only needs stability under a common next event. -/
theorem sym_reorder_reduction (I : Event → Event → Prop) :
    Reduction SStep (POR (Reorder I) SHead) (Reorder I) :=
  reduction_of_transport (reorder_equivalence I) (sym_reorder_transport I)

/-- The symbolic instance of §3.1 also admits the stronger postcondition
that the two computations are related by independent exchanges. -/
theorem symbolic_if_runs :
    Reduction (Run SStep) (Run (POR (Reorder Free) SHead)) (Reorder Free) :=
  (sym_reorder_reduction Free).run

/-- The concrete instance of §3.1, with the same stronger postcondition. -/
theorem concrete_if_runs (v : Val) :
    Reduction (Run (CStep v)) (Run (POR (Reorder FreeWrites) (CHead v)))
      (Reorder FreeWrites) :=
  (reduction_of_transport (reorder_equivalence FreeWrites)
    (con_reorder_transport FreeWrites reorder_con v)).run

end Papers.compositional_symbolic_por
