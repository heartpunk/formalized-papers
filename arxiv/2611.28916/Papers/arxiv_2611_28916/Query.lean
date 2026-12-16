module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.Decision
public import Papers.arxiv_2611_28916.Guards
public import Papers.arxiv_2611_28916.EncodeFree
public import Papers.arxiv_2611_28916.EncodeIll
public import Papers.arxiv_2611_28916.EncodeSorting
public import Papers.arxiv_2611_28916.EncodeTarget
public import Papers.arxiv_2611_28916.State

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- A Boolean query. Its declarations consist of the type environment and
the free variables of the expression. Guard terms belong to the packet. -/
structure Query where
  /-- Variables with known sorts. -/
  types : Ctx
  /-- Free variables including those with no entry in the context. -/
  names : List String
  /-- The translated terms for the value and the side conditions. -/
  terms : Packet

/-- The solver contract is needed only when the generated query is well sorted. -/
@[expose] def Query.sorted (D : Decl) (q : Query) : Prop :=
  ContextWF D q.types ∧ Sorted D q.types q.terms ∧ q.terms.sort = some .bool

/-- Totalize a finite valuation by using the absent MaybeVal outside the declarations. -/
@[expose] noncomputable def restrict {α : Type} (T : Ctx) (names : List String)
    (r : String → α) (defaultValue : α) (x : String) : α :=
  open Classical in if Declared T names x then r x else defaultValue

/-- A query includes the background theory, representability guards, the conjunction
of side conditions and the translated Boolean term. -/
@[expose] def Query.sat (D : Decl) (q : Query) : Prop :=
  ∃ A ρ, SMT.Theory D A ∧ Guards D q.types q.names ρ ∧
    let η := restrict q.types q.names ρ .absent
    Passes D A η q.terms ∧ Term.run D A η q.terms.body = .rep (.bool true)

/-- Solver compliance means sound positive and negative answers for Boolean queries. -/
@[expose] def SolverOK (D : Decl) (solver : Query → Answer) : Prop :=
  Compliant (Query.sorted D) (Query.sat D) solver

/-- First two tests in §6.6. Negative typing differs from failure to infer a type. -/
@[expose] def Reject (D : Decl) (T : Ctx) (e : Expr) : Prop :=
  Ill D T e .bool ∨ ¬ ContextWF D T

/-- The actual graph of the expression encoder supplies the query. -/
@[expose] noncomputable def translate (D : Decl) (T : Ctx) (e : Expr) : Option Query :=
  (encodeAs D T e .bool).map fun p => ⟨T, fv e, p⟩

/-- Operational expression check. Failure of encoding yields unknown after the static tests. -/
@[expose] noncomputable def checkSat (D : Decl) (solve : Query → Answer) : Checker :=
  fun T e => decideQuery (Reject D T e) (translate D T e) solve

/-- The Boolean instance of Theorem 6.3 consumed by the solver proof. -/
@[expose] def BooleanEncoding (D : Decl) : Prop :=
  ∀ {A T θ ρ e p}, Satisfies D A → Models D T θ → Legal D θ →
    (∀ x, Enc.Equiv (θ x) (ρ x)) → encodeAs D T e .bool = some p →
    (Holds D θ e ↔ Passes D A ρ p ∧ Term.run D A ρ p.body = .rep (.bool true))

variable {D : Decl} {T : Ctx} {e : Expr} {ρ : Valuation} {p : Packet}
  {solve : Query → Answer} {names : List String}

/-- Malformed contexts and negative Boolean typing both exclude source witnesses. -/
theorem rejected (hd : Good D) (h : Reject D T e) : ¬ Sat D T e := by
  rintro ⟨θ, _, ht, he⟩
  rcases h with hi | hw
  · exact ill_not_true hd hi ⟨θ, ht, he⟩
  · apply hw
    intro x t hx
    obtain ⟨_, _, hv⟩ := ht x t hx
    exact hv.wf

/-- Declared values survive restriction, and other variables have no value. -/
theorem restricted (g : Guards D T names ρ) :
    Guards D T names (restrict T names ρ .absent) ∧
    Extension D T names (restrict T names ρ .absent) := by
  classical
  constructor
  · intro x hx
    simpa [restrict, hx] using g x hx
  · intro x hx
    rw [restrict, ite_eq_right hx]
    exact (absent_iff D _).mpr rfl

/-- The expression check and the SMT query have exactly the same witnesses up to
interpretation and restriction to the declared names, whenever encoding succeeds. -/
theorem encoded_iff (correct : BooleanEncoding D)
    (h : encodeAs D T e .bool = some p) : Sat D T e ↔ Query.sat D ⟨T, fv e, p⟩ := by
  classical
  constructor
  · rintro ⟨θ, legal, typed, he⟩
    obtain ⟨A, theory⟩ := SMT.model_exists D
    let η := restrict T (fv e) θ none
    have ht : Models D T η := by
      intro x t hx
      have present : Declared T (fv e) x := .inr ⟨t, hx⟩
      simpa [η, restrict, present] using typed x t hx
    have hl : Legal D η := by
      intro x v hv
      unfold η restrict at hv
      split at hv
      · exact legal x v hv
      · contradiction
    have same : eval D η e = eval D θ e := by
      apply eval_agree
      intro x hx
      exact ite_eq_left (show Declared T (fv e) x from .inl hx)
    have agree : ∀ x, Enc.Equiv (η x) (restrict T (fv e) (valuation θ) .absent x) := by
      intro x
      by_cases hx : Declared T (fv e) x <;>
        simp [Enc.Equiv, η, restrict, hx, embed, valuation]
    refine ⟨A, valuation θ, theory, (from_source typed legal _).1, ?_⟩
    exact (correct theory.1 ht hl agree h).mp (same.trans he)
  · rintro ⟨A, ξ, theory, guarded, yes⟩
    obtain ⟨g, rest⟩ := restricted guarded
    obtain ⟨θ, typed, legal, agree⟩ := to_source g rest
    exact ⟨θ, legal, typed, (correct theory.1 typed legal agree h).mpr yes⟩

/-- §6.6 combines expression correctness, the typing results, model existence and
solver compliance. A SAT answer yields a witness. UNKNOWN never justifies pruning. -/
theorem of_encoding (hd : Good D) (correct : BooleanEncoding D) (solver : SolverOK D solve) :
    Reliable D (checkSat D solve) := by
  intro T e
  refine decide_sound solver (rejected hd) ?_
  intro q ok h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have wf : ContextWF D T := Classical.byContradiction fun bad => ok (.inr bad)
  exact ⟨⟨wf, sorted_as hd wf (by trivial : Wf D .bool) hp⟩, encoded_iff correct hp⟩

end Papers.arxiv_2611_28916.Check
