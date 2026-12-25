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

public import Papers.compositional_symbolic_por.Composition

public section

namespace Papers.compositional_symbolic_por

namespace Printed

/-- The store equality in Corollaries 2.14 and 5.2 as printed. The valuation
used to evaluate the entire final substitution is the incoming concrete fold. -/
@[expose] def Conclusion (C : Rel Con) (v : Val) (s : Stmt) (u : Con) (r : Stmt) (t' : Sym) :
    Prop :=
  ∃ u', Run C s u r u' ∧ finalVal v u' = realize (finalVal v u) (subst t')

/-- Schema shared by the two printed corollaries. -/
@[expose] def Correct (S : Rel Sym) (C : Val → Rel Con) : Prop :=
  ∀ {v s r t t' u}, Run S s t r t' → Abstracts v t u → Feasible v t' →
    Conclusion (C v) v s u r t'

variable {v : Val} {s r : Stmt} {u : Con} {t t' : Sym}

/-- The literal equality follows from Definition 2.12 if the incoming valuation
and the original one agree on the images of the final substitution. -/
theorem of_agreement {C : Rel Con} (h : ∃ u', Run C s u r u' ∧ Abstracts v t' u')
    (same : realize v (subst t') = realize (finalVal v u) (subst t')) :
    Conclusion C v s u r t' := by
  obtain ⟨w, run, a⟩ := h
  exact ⟨w, run, a.2.trans same⟩

/-- Corollary 2.14 for a prefix leaving the input unchanged, including empty traces. -/
theorem direct_fixed (d : Run SStep s t r t') (a : Abstracts v t u) (ok : Feasible v t')
    (fixed : finalVal v u = v) : Conclusion (CStep v) v s u r t' :=
  of_agreement (direct_correct d a ok) (by rw [fixed])

/-- Corollary 5.2 for a prefix leaving the input unchanged, including empty traces. -/
theorem por_fixed (d : Run SPOR s t r t') (a : Abstracts v t u) (ok : Feasible v t')
    (fixed : finalVal v u = v) : Conclusion (CPOR v) v s u r t' :=
  of_agreement (por_correct d a ok) (by rw [fixed])

/-- The direct arrow of Figure 4 in the exact form of the printed equality. -/
theorem direct_empty (d : Run SStep s .empty r t') (ok : Feasible v t') :
    Conclusion (CStep v) v s .empty r t' := direct_fixed d (empty_abstracts v) ok rfl

/-- The reduced arrow of Figure 4 in the exact form of the printed equality. -/
theorem por_empty (d : Run SPOR s .empty r t') (ok : Feasible v t') :
    Conclusion (CPOR v) v s .empty r t' := por_fixed d (empty_abstracts v) ok rfl

/-- The counterexample uses only administrative reductions after the assignment. -/
@[expose] def Admin : Stmt → Prop
  | .skip => True
  | .seq a b | .par a b => Admin a ∧ Admin b
  | _ => False

/-- A context filled by an administrative redex retains this property on replacement. -/
theorem admin_context (c : Context) (h : Admin (c.plug s)) :
    Admin s ∧ ∀ p, Admin p → Admin (c.plug p) := by
  induction c with
  | hole => exact ⟨h, fun _ hp => hp⟩
  | seq _ _ ih | left _ _ ih =>
    obtain ⟨a, b⟩ := ih h.1
    exact ⟨a, fun p hp => ⟨b p hp, h.2⟩⟩
  | right _ _ ih =>
    obtain ⟨a, b⟩ := ih h.2
    exact ⟨a, fun p hp => ⟨h.1, b p hp⟩⟩

/-- Such a step records no assignments. -/
theorem admin_step {u' : Con} (d : CStep v s u r u') (h : Admin s) : Admin r ∧ u' = u := by
  cases d with
  | ctx c head =>
    obtain ⟨a, b⟩ := admin_context c h
    cases head with
    | seq => exact ⟨b _ a.2, rfl⟩
    | par => exact ⟨b _ trivial, rfl⟩
    | _ => contradiction

/-- No direct path from such code changes the trace. -/
theorem admin_run {u' : Con} (d : Run (CStep v) s u r u') (h : Admin s) :
    Admin r ∧ u' = u := by
  induction d with
  | refl => exact ⟨h, rfl⟩
  | snoc _ last ih =>
    obtain ⟨a, b⟩ := ih h
    obtain ⟨c, e⟩ := admin_step last a
    exact ⟨c, e.trans b⟩

/-- No reduced path from such code changes the final valuation, either. -/
theorem admin_por {u' : Con} (d : Run (CPOR v) s u r u') (h : Admin s) :
    finalVal v u' = finalVal v u := by
  obtain ⟨w, direct, eq⟩ := (concrete_por_runs v).toDirect (.refl _) d trivial
  rw [eq.store v, (admin_run direct h).2]

/-- All inputs are zero. -/
@[expose] def zero : Val := fun _ => 0

/-- A single increment. -/
@[expose] def inc : Write := ⟨"x", .add (.var "x") (.num 1)⟩

/-- Initial symbolic prefix for the counterexample. -/
@[expose] def symbolic : Sym := .snoc .empty (.write inc)

/-- Initial concrete prefix for the counterexample. -/
@[expose] def concrete : Con := .snoc .empty inc

/-- Both incoming configurations are reachable from the same program on empty traces. -/
theorem reachable (v : Val) :
    SStep (.seq (.assign inc.x inc.e) .skip) .empty (.seq .skip .skip) symbolic ∧
    CStep v (.seq (.assign inc.x inc.e) .skip) .empty (.seq .skip .skip) concrete ∧
    Abstracts v symbolic concrete :=
  ⟨.ctx (.seq .hole .skip) .assign, .ctx (.seq .hole .skip) .assign,
    (empty_abstracts v).write inc⟩

/-- The same pair is reachable under the reduced rules. -/
theorem por_reachable (v : Val) :
    SPOR (.seq (.assign inc.x inc.e) .skip) .empty (.seq .skip .skip) symbolic ∧
    CPOR v (.seq (.assign inc.x inc.e) .skip) .empty (.seq .skip .skip) concrete :=
  ⟨por_includes symbolic_equivalence (reachable v).1,
    por_includes concrete_equivalence (reachable v).2.1⟩

/-- The concrete input to the continuation has x = 1. Reapplying the whole
symbolic prefix to this store yields x = 2. -/
theorem double_count :
    finalVal zero concrete "x" = 1 ∧ realize (finalVal zero concrete) (subst symbolic) "x" = 2 :=
  ⟨rfl, rfl⟩

/-- The stores in the printed target are distinct if the concrete trace is unchanged. -/
theorem mismatch : finalVal zero concrete ≠ realize (finalVal zero concrete) (subst symbolic) := by
  intro eq
  have bad := congrFun eq "x"
  rw [double_count.1, double_count.2] at bad
  contradiction

/-- A positive-length, terminating continuation. -/
theorem advance : SStep (.seq .skip .skip) symbolic .skip symbolic := .ctx .hole .seq

/-- Corollary 2.14 as printed fails for an arbitrary abstracted prefix. -/
theorem corollary_2_14 : ¬ Correct SStep CStep := by
  intro claim
  have a := (reachable zero).2.2
  obtain ⟨w, path, eq⟩ := claim (.snoc .refl advance) a a.1
  have same := (admin_run path ⟨trivial, trivial⟩).2
  rw [same] at eq
  exact mismatch eq

/-- Corollary 5.2 has the same issue, even allowing any equivalent representative. -/
theorem corollary_5_2 : ¬ Correct SPOR CPOR := by
  intro claim
  have a := (reachable zero).2.2
  obtain ⟨w, path, eq⟩ := claim (.snoc .refl (por_includes symbolic_equivalence advance)) a a.1
  exact mismatch ((admin_por path ⟨trivial, trivial⟩).symm.trans eq)

end Printed

end Papers.compositional_symbolic_por
