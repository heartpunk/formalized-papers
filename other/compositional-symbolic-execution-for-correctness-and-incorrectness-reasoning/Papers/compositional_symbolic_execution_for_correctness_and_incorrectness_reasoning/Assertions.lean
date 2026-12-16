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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Separation

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- Logical variables are a separate namespace from program and symbolic variables. -/
abbrev Logic := Nat → Option Val

/-- Full assertion denotation (§5.1). -/
abbrev Assertion := Logic → Store → HP

/-- Pointwise implication. -/
@[expose] def implies (P Q : Assertion) : Assertion :=
  fun θ s h => P θ s h → Q θ s h

/-- Disjunction. -/
@[expose] def either (P Q : Assertion) : Assertion :=
  fun θ s h => P θ s h ∨ Q θ s h

/-- Existential quantification, shadowing a logical variable. -/
@[expose] def ex (x : Nat) (P : Assertion) : Assertion :=
  fun θ s h => ∃ v, P (fun y => if y = x then some v else θ y) s h

/-- Separating conjunction for open assertions. -/
@[expose] def sepConj (P Q : Assertion) : Assertion :=
  fun θ s => star (P θ s) (Q θ s)

/-- Linear lift of a pure constraint, with False obtained by the empty truth set. -/
@[expose] def liftPure (p : Logic → Store → Prop) : Assertion :=
  fun θ s h => p θ s ∧ emp h

/-- A logical expression with its free variable support. -/
structure Term (α : Type) where
  /-- Free logical variables. -/
  vars : List Nat
  /-- Evaluate in the restricted logical environment. -/
  run : Logic → Option α

/-- Expressions can only inspect their free variables. -/
@[expose] def restrict (θ : Logic) (xs : List Nat) : Logic :=
  fun x => if x ∈ xs then θ x else none

/-- All free variables must be defined. -/
@[expose] def bound (θ : Logic) (xs : List Nat) : Prop :=
  ∀ x, x ∈ xs → ∃ v, θ x = some v

/-- Strict evaluation. Errors and unbound variables do not produce values. -/
@[expose] noncomputable def Term.eval {α : Type} (t : Term α) (θ : Logic) : Option α :=
  open Classical in if bound θ t.vars then t.run (restrict θ t.vars) else none

/-- Successful evaluation requires definitions for all free variables. -/
theorem Term.defined {α : Type} {t : Term α} {θ : Logic} {a : α}
    (h : t.eval θ = some a) : bound θ t.vars := by
  unfold eval at h
  split at h
  · assumption
  · contradiction

/-- The fragment consumed by matching plans. A pure assertion is compiled to a guard
yielding .pure when satisfied. A spatial assertion gives one cell or predicate. -/
abbrev Simple := Term Piece

/-- Consuming a pure proposition adds no spatial resource. -/
@[expose] def pureA (p : Term Bool) : Simple :=
  ⟨p.vars, fun θ => if p.run θ = some true then some .pure else none⟩

/-- A positive points-to assertion requires a natural address and a defined value. -/
@[expose] def pointsTo (a v : Term Val) : Simple :=
  ⟨a.vars ++ v.vars, fun θ => do
    let .nat n ← a.run (restrict θ a.vars) | none
    return .cell n (.live (← v.run (restrict θ v.vars)))⟩

/-- A negative points-to assertion. -/
@[expose] def negative (a : Term Val) : Simple :=
  ⟨a.vars, fun θ => do
    let .nat n ← a.run θ | none
    return .cell n .freed⟩

/-- The separation of ins and outs affects matching but leaves the full argument tuple. -/
@[expose] def predicate (p : String) (i o : Term (List Val)) : Simple :=
  ⟨i.vars ++ o.vars, fun θ => do
    return .pred p (← i.run (restrict θ i.vars)) (← o.run (restrict θ o.vars))⟩

/-- Evaluation of a simple assertion is independent of the program store. -/
@[expose] noncomputable def interp (d : Preds) (θ : Logic) (q : Simple) : HP :=
  meaning d (q.eval θ)

/-- A consumption request is a star-separated list. -/
@[expose] noncomputable def allOf (d : Preds) (θ : Logic) : List Simple → HP :=
  sep (interp d θ)

/-- Production also supports disjunction. Nested stars distribute over finite choices. -/
@[expose] noncomputable def anyOf (d : Preds) (θ : Logic)
    (q : List (List Simple)) : HP :=
  fun h => ∃ qs ∈ q, allOf d θ qs h

/-- Equivalence with star of disjunctions. -/
theorem distribute (d : Preds) (θ : Logic) (l r : List (List Simple)) (h : Heap) :
    anyOf d θ (l.flatMap fun x => r.map (x ++ ·)) h ↔
      star (anyOf d θ l) (anyOf d θ r) h := by
  constructor
  · rintro ⟨q, hm, hq⟩
    obtain ⟨x, hx, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    rw [allOf, sep_append] at hq
    obtain ⟨a, b, j, ha, hb⟩ := hq
    exact ⟨a, b, j, ⟨_, hx, ha⟩, ⟨_, hy, hb⟩⟩
  · rintro ⟨a, b, j, ⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
    refine ⟨x ++ y, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩, ?_⟩
    rw [allOf, sep_append]
    exact ⟨a, b, j, ha, hb⟩

/-- Logical-to-symbolic substitution with explicit finite domain. -/
structure Sub where
  /-- Finite set of mapped names, represented by a list. -/
  dom : List Nat
  /-- Pointwise interpretation at a symbolic valuation. -/
  val : Env → Logic

/-- The semantic image is total on the declared domain under the path condition. -/
@[expose] def Sub.wf (θ : Sub) (p : PC) : Prop := ∀ e, p e → bound (θ.val e) θ.dom

/-- Every variable in the requested support is mapped. -/
@[expose] def Sub.covers (θ : Sub) (xs : List Nat) : Prop := ∀ x ∈ xs, x ∈ θ.dom

/-- Pointwise extension of substitutions. -/
@[expose] def Sub.le (θ θ' : Sub) : Prop :=
  ∀ x, x ∈ θ.dom → x ∈ θ'.dom ∧ ∀ e, θ'.val e x = θ.val e x

/-- An extension is reflexive. -/
theorem Sub.refl (θ : Sub) : θ.le θ := fun _ h => ⟨h, fun _ => rfl⟩

/-- Extensions compose. -/
theorem Sub.trans {a b c : Sub} (h : a.le b) (k : b.le c) : a.le c := by
  intro x hx
  obtain ⟨hb, hv⟩ := h x hx
  obtain ⟨hc, hw⟩ := k x hb
  exact ⟨hc, fun e => (hw e).trans (hv e)⟩

/-- Reusing an earlier match after additional outs have been bound. -/
theorem Sub.stable {a b : Sub} {q : Simple} (l : a.le b) (c : a.covers q.vars)
    (e : Env) : q.eval (b.val e) = q.eval (a.val e) := by
  have eq : ∀ x ∈ q.vars, b.val e x = a.val e x := fun x h => (l x (c x h)).2 e
  have hb : bound (b.val e) q.vars = bound (a.val e) q.vars := by
    apply propext
    constructor <;> intro h x hx
    · rw [← eq x hx]
      exact h x hx
    · rw [eq x hx]
      exact h x hx
  have hr : restrict (b.val e) q.vars = restrict (a.val e) q.vars := by
    funext x
    by_cases hx : x ∈ q.vars
    · simp [restrict, hx, eq x hx]
    · simp [restrict, hx]
  unfold Term.eval
  rw [hr]
  split <;> split <;> first | rfl | solve | (rw [hb] at *; contradiction)

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
