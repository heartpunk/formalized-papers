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

public import Papers.compositional_symbolic_por.Reduction

public section

namespace Papers.compositional_symbolic_por

variable {α β : Type} {S S' : Rel α} {C C' : Rel β} {E : α → α → Prop} {F : β → β → Prop}
  {A : α → β → Prop} {P : α → Prop}

/-- Sections 5 and 5.1. Replace the symbolic system by its reduction.
Abstraction and feasibility are transported across equivalent symbolic traces. -/
theorem Bisim.reduce_symbolic (base : Bisim S C A P) (red : Reduction S S' E)
    (congr : ∀ {t t' u}, A t u → E t t' → A t' u)
    (equiv : Equivalence E) (sat : ∀ {t u}, E t u → P t → P u) :
    Bisim S' C A P := by
  constructor
  · intro s r t u t' a step ok
    obtain ⟨w, d, eq⟩ := red.toDirect (equiv.refl t) step trivial
    obtain ⟨u', e, b⟩ := base.sound a d (sat eq ok)
    exact ⟨u', e, congr b (equiv.symm eq)⟩
  · intro s r u t u' a step _
    obtain ⟨w, d, b⟩ := base.complete a step trivial
    obtain ⟨t', e, eq⟩ := red.toReduced (equiv.refl t) d trivial
    exact ⟨t', e, congr b eq⟩

/-- The same composition on the concrete side has no feasibility premise. -/
theorem Bisim.reduce_concrete (base : Bisim S C A P) (red : Reduction C C' F)
    (congr : ∀ {t u u'}, A t u → F u u' → A t u') (eq : Equivalence F) :
    Bisim S C' A P := by
  constructor
  · intro s r t u t' a step ok
    obtain ⟨w, d, b⟩ := base.sound a step ok
    obtain ⟨u', e, h⟩ := red.toReduced (eq.refl u) d trivial
    exact ⟨u', e, congr b h⟩
  · intro s r u t u' a step _
    obtain ⟨w, d, h⟩ := red.toDirect (eq.refl u) step trivial
    obtain ⟨t', e, b⟩ := base.complete a d trivial
    exact ⟨t', e, congr b (eq.symm h)⟩

/-- Theorem 5.4, generalized to any choice relation contained in Definition 3.1
that always allows the current trace. -/
theorem total_of_subrelation {U : Sym → Sym → Prop} (sub : ∀ {t u}, U t u → SEq t u)
    (refl : ∀ t, U t t) (v : Val) :
    Bisim (POR U SHead) (CStep v) (Abstracts v) (Feasible v) :=
  (direct_bisim v).reduce_symbolic
    (reduction_of_subrelation symbolic_equivalence sub refl sym_transport)
    (fun a e => abstraction_congruence a e (.refl _))
    symbolic_equivalence (fun e => (e.path v).mp)

/-- Theorem 5.1, generalized to finer choices on both sides. -/
theorem por_of_subrelations {U : Sym → Sym → Prop} {W : Con → Con → Prop}
    (sub : ∀ {t u}, U t u → SEq t u) (refl : ∀ t, U t t)
    (sub' : ∀ {t u}, W t u → CEq t u) (refl' : ∀ t, W t t) (v : Val) :
    Bisim (POR U SHead) (POR W (CHead v)) (Abstracts v) (Feasible v) :=
  (total_of_subrelation sub refl v).reduce_concrete
    (reduction_of_subrelation concrete_equivalence sub' refl' (con_transport v))
    (fun a e => abstraction_congruence a (.refl _) e) concrete_equivalence

/-- Theorem 5.1, POR on both sides. -/
theorem por_bisim (v : Val) : Bisim SPOR (CPOR v) (Abstracts v) (Feasible v) :=
  por_of_subrelations (fun h => h) SEq.refl (fun h => h) CEq.refl v

/-- Interference-free reordering on both sides, for finite computations. -/
theorem if_bisim_runs (v : Val) :
    Bisim (Run (POR (Reorder Free) SHead)) (Run (POR (Reorder FreeWrites) (CHead v)))
      (Abstracts v) (Feasible v) :=
  (por_of_subrelations reorder_sym Reorder.refl reorder_con Reorder.refl v).run
    (por_prefix_of_subrelation reorder_sym v)

variable {v : Val} {s r : Stmt} {t t' : Sym} {u u' : Con}

/-- Definition 2.12 version of POR correctness. See Printed for Corollary 5.2. -/
theorem por_correct (path : Run SPOR s t r t') (a : Abstracts v t u) (ok : Feasible v t') :
    ∃ w, Run (CPOR v) s u r w ∧ Abstracts v t' w :=
  ((por_bisim v).run (por_prefix v)).sound a path ok

/-- Corollary 5.3. -/
theorem por_complete (path : Run (CPOR v) s u r u') (a : Abstracts v t u) :
    ∃ w, Run SPOR s t r w ∧ Abstracts v w u' :=
  ((por_bisim v).run (por_prefix v)).complete a path trivial

/-- Theorem 5.4. Symbolic POR versus direct concrete execution. -/
theorem total_bisim (v : Val) : Bisim SPOR (CStep v) (Abstracts v) (Feasible v) :=
  total_of_subrelation (fun h => h) SEq.refl v

/-- Corollary 5.5. -/
theorem total_correct (path : Run SPOR s t r t') (a : Abstracts v t u) (ok : Feasible v t') :
    ∃ w, Run (CStep v) s u r w ∧ Abstracts v t' w :=
  ((total_bisim v).run (por_prefix v)).sound a path ok

/-- Corollary 5.6. -/
theorem total_complete (path : Run (CStep v) s u r u') (a : Abstracts v t u) :
    ∃ w, Run SPOR s t r w ∧ Abstracts v w u' :=
  ((total_bisim v).run (por_prefix v)).complete a path trivial

/-- Figure 4. Given a concrete execution, choose the three other executions
together, retaining both equivalences and all four abstraction relationships. -/
theorem diagram (path : Run (CStep v) s .empty r u) :
    ∃ a b c, Run SStep s .empty r a ∧ Run SPOR s .empty r b ∧ Run (CPOR v) s .empty r c ∧
      SEq a b ∧ CEq u c ∧ Abstracts v a u ∧ Abstracts v b c ∧ Abstracts v b u ∧
      Abstracts v a c := by
  obtain ⟨a, d, h⟩ := direct_complete path (empty_abstracts v)
  obtain ⟨b, e, i⟩ := symbolic_por_runs.toReduced (.refl _) d trivial
  obtain ⟨c, f, j⟩ := (concrete_por_runs v).toReduced (.refl _) path trivial
  exact ⟨a, b, c, d, e, f, i, j, h, abstraction_congruence h i j,
    abstraction_congruence h i (.refl _), abstraction_congruence h (.refl _) j⟩

end Papers.compositional_symbolic_por
