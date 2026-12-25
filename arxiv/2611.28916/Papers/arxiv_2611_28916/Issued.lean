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

public import Papers.arxiv_2611_28916.Source
public import Papers.arxiv_2611_28916.Consumer

public section

namespace Papers.arxiv_2611_28916.Check.Fresh

open Enc Front.Data

variable {D : Decl} {F : String → SMT.Definition} {R : Type}

/-- Generated-equation instance of the semantic oracle used for testing. -/
@[expose] noncomputable def solver (B : SMT.Reals R) (D : Decl) (F : String → SMT.Definition) :=
  oracle (WithEquations B D F)

/-- Every emitted packet has the same answer in both semantic tests.
No equivalence for ungenerated or ill-sorted target packets is required. -/
theorem same_check (B : SMT.Reals R) (v : Valid (Source.source D F))
    (wf : WellFormed (Source.source D F)) (ar : Source.Arity D F)
    (ty : SMT.ConsistentDefinitions (backend v) F) :
    checkSat (backend v) (solver B (backend v) F) = test (backend v) := by
  funext T e
  unfold test checkSat decideQuery
  split
  · rfl
  · unfold translate
    cases hp : encodeAs (backend v) T e .bool with
    | none => rfl
    | some p =>
      have eq := (Source.query_iff (B := B) v wf ar ty hp).symm.trans
        (encoded_iff (encoding (good v wf)) hp)
      simp only [Option.map_some, solver, oracle]
      split <;> split
      all_goals first | rfl | exact (‹¬ _› (eq.mp ‹_›)).elim | exact (‹¬ _› (eq.mpr ‹_›)).elim

/-- Actual packets for both checks, with no static rejection or UNKNOWN. -/
@[expose] def Issued (D : Decl) (solve : Query → Answer) (x : Expr) : Prop :=
  let e := Expr.bin .and after.pc (.un .neg x)
  ¬ Reject D after.types e ∧
    ∃ q, translate D after.types e = some q ∧ q.sorted D ∧ solve q = .unsat

private theorem issue {solve : Query → Answer} {x} (hd : Good D)
    (tx : Typed D after.types x .bool)
    (no : checkSat D solve after.types (.bin .and after.pc (.un .neg x)) = .unsat) :
    Issued D solve x := by
  obtain ⟨ok, q, sent⟩ := reaches tx
  refine ⟨ok, q, sent, ?_, by simpa [checkSat, decideQuery, ok, sent] using no⟩
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp sent
  have ctx : ContextWF D after.types := fun _ _ e => by contradiction
  exact ⟨ctx, sorted_as hd ctx (by trivial : Wf D .bool) hp⟩

/-- Theorem 4.1 followed by A.1 with actual SMT equations on the fresh allocation.
The source translation supplies dependency well-foundedness. -/
theorem generated (B : SMT.Reals R) (v : Valid (Source.source D F))
    (wf : WellFormed (Source.source D F)) (ar : Source.Arity D F)
    (ty : SMT.ConsistentDefinitions (backend v) F) :
    let d := backend v
    let solve := solver B d F
    Issued d solve (.test (.test (.var "p") .dyn) .bool) ∧
    Issued d solve (.test (.var "p") .dyn) ∧
    External (fun name => if name = "make" then some (.prim Limits.newCell) else none)
      (fun name => if name = "make" then some sig else none) "make" contract true := by
  have hd := good v wf
  have ok : Reliable (backend v) (checkSat (backend v) (solver B (backend v) F)) :=
    with_equations hd (Source.denotes v ar) ty (Source.wellFounded v ar) (oracle_compliant _ _)
  have eq := same_check B v wf ar ty
  have h := queries hd
  rw [← eq] at h
  have tx : Typed (backend v) after.types (.test (.var "p") .dyn) .bool :=
    .test (.unknown (t := .nat) rfl trivial)
  refine ⟨issue hd (.test tx) h.1, issue hd tx h.2, ?_⟩
  have body : Front.Verified engine (guard ok) spec (.prim Limits.newCell)
      (fun b => sig.ret b.1) := by
    have transport : ∀ c, c = test (backend v) → ∀ z : Reliable (backend v) c,
        Front.Verified engine (guard z) spec (.prim Limits.newCell) (fun b => sig.ret b.1) := by
      rintro _ rfl _
      exact checked hd
    exact transport _ eq ok
  have verifiedBody := Front.recursive_verification
    (γ := fun name => if name = "make" then some (.prim Limits.newCell) else none)
    (Γ := fun _ => False) (fun _ h => h.elim) rfl (e := engine) (f := spec) rfl
    (fun _ h => False.elim h) body
  exact success_external verifiedBody (Or.inr rfl) rfl (by decide) rfl

/-- Allocation has no logical functions or user-defined types. -/
@[expose] def language : Decl :=
  ⟨fun _ => none, fun _ => none, fun _ _ => none, fun _ => False⟩

/-- The empty declaration table never selects this default. -/
@[expose] def table : String → SMT.Definition :=
  fun _ => ⟨[], .lit (.bool true), .lit .null⟩

theorem source_valid : Valid (Source.source language table) :=
  fun _ _ h => by contradiction

theorem source_wf : WellFormed (Source.source language table) := by
  constructor
  · intro d; simp [language]
  · intro _ _ _ h; contradiction
  · intro _ _ h; contradiction
  · intro _; rfl
  · intro _ _ h; contradiction

theorem example_checked (B : SMT.Reals R) :
    let d := backend source_valid
    let solve := solver B d table
    Issued d solve (.test (.test (.var "p") .dyn) .bool) ∧
    Issued d solve (.test (.var "p") .dyn) ∧
    External (fun name => if name = "make" then some (.prim Limits.newCell) else none)
      (fun name => if name = "make" then some sig else none) "make" contract true :=
  generated B source_valid source_wf (fun _ _ _ h => by contradiction)
    (fun _ _ _ h => by contradiction)

end Papers.arxiv_2611_28916.Check.Fresh
