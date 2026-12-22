/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Outcomes
import Comparison.Layout
import Papers.symbolic_execution_formally_explained.AllocationExample

/-! Scope of the bridges and separate native boundary cases. The FAC §4 heap
example lies outside the compared fragment. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

/-- Example 4 needs both subtraction and a Skip arm. Each is independently
outside the literal translations, even if arithmetic is desugared elsewhere. -/
theorem no_sub (e : King1976.Expr) (a b : While.Term) : iExpr e ≠ While.sub a b := by
  cases e <;> intro h <;> cases h

theorem no_skip (a : Code) : iCode a ≠ While.skip := by
  cases a <;> intro h <;> injection h with tag <;> cases tag

theorem abs_outside (a : Code) : iCode a ≠ While.absProgram := by
  cases a with
  | branch g yes no =>
    intro h
    injection h with _ arms
    exact no_skip no (congrFun arms (1 : Fin 2))
  | _ => intro h; injection h with tag; cases tag

/-- Empty FAC code is already halted. Skip records one unchanged store. -/
theorem skip_vs_empty (v : ConcreteStore) :
    Observed ifm ⟨While.skip, v⟩ [v] .halted ∧
    Observed fac ⟨[], v⟩ [] .halted ∧ ¬ Observed fac ⟨[], v⟩ [v] .halted := by
  refine ⟨observed_cons.mpr ⟨_, ⟨fun i => Fin.elim0 i, rfl⟩, rfl, observed_nil.mpr rfl⟩,
    observed_nil.mpr rfl, ?_⟩
  rw [observed_cons]
  rintro ⟨_, step, _⟩
  cases step

/-- The same translated assignment has two distinct raw iFM successors,
exactly one feasible at each input, and a single King and FAC successor. -/
theorem assignment_fanout (x : Nat) (e : King1976.Expr) :
    let leaf := applySymbolic While.spec (.assign x (iExpr e)) Fin.elim0
      .var (top While.lang) Fin.elim0
    leaf true ≠ leaf false ∧
    (∀ z, SStep While.spec (initial (iCode (.assign x e))) z ↔
      z = leaf true ∨ z = leaf false) ∧
    (∀ (v : ConcreteStore) (b : Bool), Feasible (L := While.lang) v (leaf b) ↔ b = true) ∧
    (symbolicStep (compile (.assign x e)) (.init 1)).length = 1 ∧
    ∃ z, Basic.SStep (Basic.initial (fCode (.assign x e))) z ∧
      ∀ u, Basic.SStep (Basic.initial (fCode (.assign x e))) u → u = z := by
  intro leaf
  have feasible (v : ConcreteStore) (b : Bool) :
      Feasible (L := While.lang) v (leaf b) ↔ true = b := by
    unfold leaf
    erw [feasible_rule]
    exact ⟨fun h => h.2.1, fun h => ⟨rfl, h, fun i => Fin.elim0 i⟩⟩
  refine ⟨?_, ?_, fun v b => (feasible v b).trans eq_comm, ?_, ?_⟩
  · intro eq
    have h := (feasible (fun _ => 0) true).mpr rfl
    rw [eq] at h
    exact Bool.noConfusion ((feasible _ false).mp h)
  · intro z
    constructor
    · intro h
      unfold SStep at h
      simp only [initial, iCode, While.assign, symbolic] at h
      obtain ⟨out, b, _, rfl⟩ := h
      have empty : out = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [empty]
      cases b
      · exact .inr rfl
      · exact .inl rfl
    · have step (b : Bool) :
          SStep While.spec (initial (iCode (.assign x e))) (leaf b) :=
        ⟨Fin.elim0, b, fun i => Fin.elim0 i, rfl⟩
      rintro (rfl | rfl)
      · exact step true
      · exact step false
  · simp [symbolicStep, compile, emit, write, SymConfig.init]
  · refine ⟨_, .assign, ?_⟩
    intro z h
    cases h
    rfl

theorem missing_label (p : King1976.Program) (x : ConcreteConfig) (missing : p x.label = none) :
    ¬ (king p).terminal x ∧ ¬ ∃ y, KStep p x y := by
  simp [king, KStep, concreteStep, missing]

/-- A reachable top-level ✓ is a normal result. Its incoming condition is feasible
but the outgoing disjunction in iFM Proposition 1 has no disjuncts. -/
theorem terminal_coverage (v : ConcreteStore) (x : Nat) (e : King1976.Expr) :
    ∃ z, SStep While.spec (initial (iCode (.assign x e))) z ∧ Feasible (L := While.lang) v z ∧
      realize (L := While.lang) v z = ⟨.stop, write v x (e.evalConcrete v)⟩ ∧
      ifm.terminal (realize (L := While.lang) v z) ∧ ¬ ∃ b, Outgoing While.spec z b := by
  obtain ⟨z, edge, ok, eq⟩ := step_complete
    (feasible_initial (iCode (.assign x e)) v) (writeI v x e)
  have terminal : ifm.terminal (realize (L := While.lang) v z) := by rw [eq]; rfl
  refine ⟨z, edge, ok, eq, terminal, ?_⟩
  rintro ⟨_, y, step, _⟩
  have en : Enabled z.prog := symbolic_enabled step
  change z.prog = .stop at terminal
  rw [terminal] at en
  exact en

/-- A nested ✓ is a different case. The parent is neither terminal nor enabled.
It is outside the source fragment (`enabled`). -/
theorem stuck_sequence (v : ConcreteStore) :
    let p := While.seq While.skip .stop
    Feasible (L := While.lang) v (initial p) ∧ ¬ ifm.terminal (start p v) ∧
      (∀ z, ¬ SStep While.spec (initial p) z) ∧ (∀ c, ¬ CStep While.spec (start p v) c) := by
  intro p
  have h := nested_boundary While.spec v .seq (While.pair While.skip .stop) (1 : Fin 2) rfl
  refine ⟨h.1, ?_, h.2⟩
  change p = .stop → False
  intro e
  unfold p While.seq at e
  cases e

namespace Fault
open Papers.symbolic_execution_formally_explained.Heap

def guard : Term := .neg (.eq (.var 2) (.read (.var 3) 0))

def beforeTest (n : Nat) : Heap.State :=
  (emptyHeap.alloc 4 (0, n)).setVar 2 (.ref (0, n))

/-- For every choice of fresh identity, allocation and assignment really run.
The variable is defined and nil. Dereferencing it produces ⊥, which propagates
through negation. The remaining trace is nonempty and cannot take a step. -/
theorem reaches_fault (n : Nat) :
    let s := beforeTest n
    Star Step (emptyHeap, faultTrace) (s, [.test guard]) ∧
    (Term.var 3).eval s = some .nil ∧ (Term.read (.var 3) 0).eval s = none ∧
    guard.eval s = none ∧ ¬ ∃ y, Step (s, [.test guard]) y := by
  intro s
  refine ⟨.tail (.tail (.refl _) (.take (.alloc 4 0 n (by simp [emptyHeap]))))
    (.take (.assign (.var rfl))), rfl, rfl, rfl, ?_⟩
  rintro ⟨_, step⟩
  cases step with
  | take act =>
    cases act with
    | test ok => cases ok

/-- FAC Theorem 4.5's reverse direction would need a successful execution here.
The printed precondition holds even though the concrete test faults. -/
theorem printed_boundary :
    Heap.Path .printed faultTrace (faultCondition .printed) ∧
    Holds emptyHeap (faultCondition .printed) ∧
    ¬ Finishes emptyHeap faultTrace ∧ ¬ Holds emptyHeap (faultCondition .checked) :=
  ⟨fault_path _, rfl, fault_blocked, checked_rejects⟩

end Fault

/-- A loop can run for arbitrarily many steps without a result. This program
exercises both the back edge and repeated stores in all three interpretations. -/
def spinning : Code := .loop .true (.assign 0 (.var 0))

theorem spin (v : ConcreteStore) (n : Nat) :
    let xs := List.replicate n v
    SymbolicPath (kingSym (compile spinning) v) (.init 1) xs .running ∧
    SymbolicPath (ifmSym v) (initial (iCode spinning)) xs .running ∧
    SymbolicPath (facSym v) (Basic.initial (fCode spinning)) xs .running := by
  intro xs
  let p := compile spinning
  have test : KStep p ⟨v, 1⟩ ⟨v, 2⟩ := rfl
  have body : KStep p ⟨v, 2⟩ ⟨v, 1⟩ := by
    change some (ConcreteConfig.mk (write v 0 (v 0)) 1) = _
    have id : write v 0 (v 0) = v := by
      funext y
      by_cases h : y = 0 <;> simp [write, h]
    rw [id]
  have runs : Observed (king p) ⟨v, 1⟩ xs .running ∧ Observed (king p) ⟨v, 2⟩ xs .running := by
    unfold xs
    induction n with
    | zero => exact ⟨observed_nil.mpr ⟨_, test⟩, observed_nil.mpr ⟨_, body⟩⟩
    | succ n ih =>
      rw [List.replicate_succ]
      exact ⟨observed_cons.mpr ⟨_, test, rfl, ih.2⟩, observed_cons.mpr ⟨_, body, rfl, ih.1⟩⟩
  have k := (realize_path (kingSym p v) (s := .init 1) rfl xs .running).mpr runs.1
  have h := symbolic_agreement (compiled spinning).1 (compiled spinning).2 v xs .running
  exact ⟨k, h.1.mp k, h.2.mp k⟩

end Comparison
