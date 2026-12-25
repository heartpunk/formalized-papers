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

namespace Papers.compositional_symbolic_por.Artifact

/-- Symbolic equivalence in the authors' CONCUR23 development. -/
theorem symbolic : Equivalence SameS :=
  ⟨fun _ => ⟨fun _ => rfl, fun _ => .rfl⟩,
    fun h => ⟨fun σ => (h.1 σ).symm, fun v => (h.2 v).symm⟩,
    fun h k => ⟨fun σ => (h.1 σ).trans (k.1 σ), fun v => (h.2 v).trans (k.2 v)⟩⟩

/-- Concrete equivalence in the same development. -/
theorem concrete : Equivalence SameC :=
  ⟨fun _ _ => rfl, fun h v => (h v).symm, fun h k v => (h v).trans (k v)⟩

/-- Symbolic POR allowing every representative in path_equiv__S. -/
abbrev SymPOR := POR SameS SHead

/-- Concrete POR allowing every representative in path_equiv__C. -/
abbrev ConPOR (v : Val) := POR SameC (CHead v)

/-- Every paper choice is also allowed by the artifact, including in context. -/
theorem includes_symbolic {s r : Stmt} {t u : Sym} (d : SPOR s t r u) : SymPOR s t r u := by
  obtain ⟨w, eq, step⟩ := por_iff.mp d
  exact por_iff.mpr ⟨w, of_symbolic eq, step⟩

/-- The same inclusion holds for concrete steps. -/
theorem includes_concrete {v : Val} {s r : Stmt} {t u : Con} (d : CPOR v s t r u) :
    ConPOR v s t r u := by
  obtain ⟨w, eq, step⟩ := por_iff.mp d
  exact por_iff.mpr ⟨w, of_concrete eq, step⟩

/-- PartialOrderReduction.v, bisim__POR. Apply Reduction.run for finite paths. -/
theorem sym_reduction : Reduction SStep SymPOR SameS :=
  reduction_of_transport symbolic (Matches.context (sym_head_transport SameS.snoc))

/-- PartialOrderReduction.v, bisim__PORC. Apply Reduction.run for finite paths. -/
theorem con_reduction (v : Val) : Reduction (CStep v) (ConPOR v) SameC :=
  reduction_of_transport concrete
    (Matches.context (con_head_transport v SameC.snoc (fun h => h v)))

/-- Transport abstraction across both artifact equivalences. -/
theorem congr {s t : Sym} {p q : Con} {v : Val}
    (a : Abstracts v s p) (h : SameS s t) (k : SameC p q) : Abstracts v t q :=
  ⟨(h.2 v).mp a.1, (k v).symm.trans (a.2.trans (congrArg (realize v) (h.1 Expr.var)))⟩

/-- Feasibility propagates backwards across representative changes. -/
theorem por_prefix (v : Val) : PrefixClosed SymPOR (Feasible v) := by
  intro s t r u step ok
  obtain ⟨_, eq, d⟩ := por_iff.mp step
  exact (eq.2 v).mp (direct_prefix v d ok)

/-- PartialOrderReduction.v, bisim__total. -/
theorem total (v : Val) : Bisim SymPOR (CStep v) (Abstracts v) (Feasible v) :=
  (direct_bisim v).reduce_symbolic sym_reduction (fun a h => congr a h (concrete.refl _))
    symbolic (fun h => (h.2 v).mp)

/-- PartialOrderReduction.v, POR_bisim. -/
theorem both (v : Val) : Bisim SymPOR (ConPOR v) (Abstracts v) (Feasible v) :=
  (total v).reduce_concrete (con_reduction v) (fun a h => congr a (symbolic.refl _) h) concrete

/-- Correctness and completeness against ordinary concrete runs. -/
theorem total_runs (v : Val) :
    Bisim (Run SymPOR) (Run (CStep v)) (Abstracts v) (Feasible v) :=
  (total v).run (por_prefix v)

/-- POR_correctness and its converse, using the original valuation throughout. -/
theorem both_runs (v : Val) :
    Bisim (Run SymPOR) (Run (ConPOR v)) (Abstracts v) (Feasible v) :=
  (both v).run (por_prefix v)

/-- InterferenceFreedom.v, symbolic independent swaps against direct concrete runs. -/
theorem if_total_runs (v : Val) :
    Bisim (Run (POR (Reorder Free) SHead)) (Run (CStep v)) (Abstracts v) (Feasible v) :=
  (total_of_subrelation reorder_sym Reorder.refl v).run (por_prefix_of_subrelation reorder_sym v)

/-- A store-neutral assignment still counts as an event in the paper. -/
@[expose] def neutral : Write := ⟨"x", .var "x"⟩

/-- A silent sequence cleanup can drop an identity write only under the artifact rule. -/
theorem extra_symbolic :
    let t : Sym := .snoc .empty (.write neutral)
    SameS .empty t ∧ ¬ SEq .empty t ∧
    SymPOR (.seq .skip .skip) t .skip .empty ∧ ¬ SPOR (.seq .skip .skip) t .skip .empty := by
  intro t
  have h : SameS .empty t := by
    refine ⟨?_, fun _ => .rfl⟩
    intro σ
    funext y
    by_cases e : y = "x" <;> simp [t, finalSub, neutral, setVar, Expr.sub, e]
  refine ⟨h, fun e => ?_, por_iff.mpr ⟨_, h, .ctx .hole .seq⟩, ?_⟩
  · cases e.perm.length_eq
  · intro d
    obtain ⟨_, eq, step⟩ := por_iff.mp d
    generalize Stmt.seq .skip .skip = s at step
    generalize Stmt.skip = r at step
    cases step with
    | ctx _ head => cases head <;> cases eq.perm.length_eq

/-- Concrete separation works at every initial valuation. -/
theorem extra_concrete (v : Val) :
    let t : Con := .snoc .empty neutral
    SameC .empty t ∧ ¬ CEq .empty t ∧
    ConPOR v (.seq .skip .skip) t .skip .empty ∧ ¬ CPOR v (.seq .skip .skip) t .skip .empty := by
  intro t
  have h : SameC .empty t := by
    intro σ
    funext y
    by_cases e : y = "x" <;> simp [t, finalVal, neutral, setVar, Expr.eval, e]
  refine ⟨h, fun e => ?_, por_iff.mpr ⟨_, h, .ctx .hole .seq⟩, ?_⟩
  · cases e.perm.length_eq
  · intro d
    obtain ⟨_, eq, step⟩ := por_iff.mp d
    generalize Stmt.seq .skip .skip = s at step
    generalize Stmt.skip = r at step
    cases step with
    | ctx _ head => cases head <;> cases eq.perm.length_eq

end Papers.compositional_symbolic_por.Artifact
