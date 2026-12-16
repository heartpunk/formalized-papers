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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Language
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Separation

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

open CSE

/-- Substitute each program variable with its symbolic value. -/
@[expose] noncomputable def compile (S : SStore) : Expr → SVal
  | .lit v => fun _ => some v
  | .var x => fun ε => (S x).bind (· ε)
  | .binary f a b => fun ε => do
    let u ← compile S a ε
    let v ← compile S b ε
    f.apply u v

/-- Pointwise interpretation of a symbolic store. -/
@[expose] def storeAt (S : SStore) (ε : Env) : Store :=
  fun x => (S x).bind (· ε)

/-- Evaluation commutes with substitution, including on failures. -/
theorem compile_correct (S : SStore) (e : Expr) (ε : Env) :
    compile S e ε = e.eval (storeAt S ε) := by
  induction e with
  | lit | var => rfl
  | binary _ _ _ ih ik => simp only [compile, Expr.eval, ih, ik]

/-- A negative cell has no symbolic value expression. A live cell's expression must evaluate. -/
@[expose] def cellAt (ε : Env) : Option SVal → Option Cell
  | none => some .freed
  | some v => (v ε).map Cell.live

/-- A symbolic explicit heap binding as a resource of §5.1. -/
@[expose] def heapChunk (z : SVal × Option SVal) : Chunk :=
  fun ε => do
    let .nat n ← z.1 ε | none
    return .cell n (← cellAt ε z.2)

/-- Embed a core state in the extended semantics. The optional extra resources remain folded. -/
@[expose] def extendState (S : SState) (r : Res) : Sym :=
  ⟨fun ε => some (storeAt S.sto ε), S.heap.map heapChunk ++ r, S.pc⟩

/-- The store well-definedness condition of C.1, outside the path domain left unconstrained. -/
@[expose] def definedStore (S : SState) : Prop :=
  ∀ ε, S.pc ε → ∀ x v, S.sto x = some v → ∃ w, v ε = some w

/-- Meaning of just the explicit heap. -/
@[expose] def heapAt (H : SHeap) (ε : Env) (h : Heap) : Prop :=
  models opaquePreds ε (H.map heapChunk) h

/-- Core representation in terms of the extended state embedding. -/
theorem core_iff {S : SState} {ε : Env} {s : State} :
    (extendState S []).holds opaquePreds ε s ↔
      S.pc ε ∧ storeAt S.sto ε = s.sto ∧ heapAt S.heap ε s.heap := by
  simp only [Sym.holds, extendState, List.append_nil, Option.some.injEq, heapAt]

variable {H : SHeap} {ε : Env} {h : Heap} {a : SVal} {w : Option SVal}
  {n : Nat} {c : Cell}

/-- Splitting an interpreted heap at its first symbolic binding exposes a disjoint union. -/
theorem heap_head (hm : heapAt ((a, w) :: H) ε h) :
    ∃ k v tail, a ε = some (.nat k) ∧ cellAt ε w = some v ∧
      Join (single k v) tail h ∧ heapAt H ε tail := by
  change star (meaning opaquePreds (heapChunk (a, w) ε)) (heapAt H ε) h at hm
  obtain ⟨l, r, j, hl, hr⟩ := hm
  cases ha : a ε with
  | none => simp [heapChunk, ha, meaning] at hl
  | some t =>
    cases t with
    | nat k =>
      cases hw : cellAt ε w with
      | none => simp [heapChunk, ha, hw, meaning] at hl
      | some v =>
        simp [heapChunk, ha, hw, meaning, Piece.mean] at hl
        subst l
        exact ⟨k, v, r, rfl, rfl, j, hr⟩
    | _ => simp [heapChunk, ha, meaning] at hl

/-- Interpret membership of any symbolic binding at a fixed model. -/
theorem heap_member (hm : heapAt H ε h) (hz : (a, w) ∈ H) :
    ∃ k v, a ε = some (.nat k) ∧ cellAt ε w = some v ∧ h k = some v := by
  induction H generalizing h with
  | nil => contradiction
  | cons z H ih =>
    obtain ⟨b, t⟩ := z
    obtain ⟨k, v, tail, ha, hw, j, ht⟩ := heap_head hm
    rcases List.mem_cons.mp hz with he | hin
    · cases he
      refine ⟨k, v, ha, hw, ?_⟩
      rcases j k with ⟨hf, _⟩ | ⟨_, hh⟩
      · simp [single] at hf
      · simpa [single] using hh
    · obtain ⟨m, u, hb, hu, hv⟩ := ih ht hin
      refine ⟨m, u, hb, hu, ?_⟩
      rcases j m with ⟨_, hh⟩ | ⟨hf, _⟩
      · exact hh.trans hv
      · rw [hv] at hf
        contradiction

/-- Every concrete heap cell is explained by some symbolic address. -/
theorem heap_covers (hm : heapAt H ε h) (hn : h n = some c) :
    ∃ a w, (a, w) ∈ H ∧ a ε = some (.nat n) ∧ cellAt ε w = some c := by
  induction H generalizing h with
  | nil =>
    change h = empty at hm
    subst h
    contradiction
  | cons z H ih =>
    obtain ⟨a, w⟩ := z
    obtain ⟨k, v, tail, ha, hw, j, ht⟩ := heap_head hm
    rcases j n with ⟨_, hh⟩ | ⟨_, hh⟩
    · obtain ⟨a', w', hz, ha', hw'⟩ := ih ht (hh.symm.trans hn)
      exact ⟨a', w', List.mem_cons_of_mem _ hz, ha', hw'⟩
    · have hc := hh.symm.trans hn
      by_cases eq : n = k
      · subst n
        simp [single] at hc
        subst c
        exact ⟨a, w, List.mem_cons_self, ha, hw⟩
      · simp [single, eq] at hc

/-- A symbolic address outside the domain is exactly an absent concrete cell. -/
theorem outside_iff (hm : heapAt H ε h) :
    (∀ a w, (a, w) ∈ H → a ε ≠ some (.nat n)) ↔ h n = none := by
  constructor
  · intro hall
    cases hn : h n with
    | none => rfl
    | some c =>
      obtain ⟨a, w, hz, ha, _⟩ := heap_covers hm hn
      exact False.elim (hall a w hz ha)
  · intro hn a w hz ha
    obtain ⟨k, v, hk, _, hv⟩ := heap_member hm hz
    have e : k = n := Val.nat.inj (Option.some.inj (hk.symm.trans ha))
    subst k
    rw [hn] at hv
    contradiction

/-- At a fixed valuation the explicit component is functional. -/
theorem heap_unique {h' : Heap} (hm : heapAt H ε h) (hn : heapAt H ε h') : h = h' := by
  funext n
  cases hv : h n with
  | none => exact ((outside_iff hn).mp ((outside_iff hm).mpr hv)).symm
  | some c =>
    obtain ⟨a, w, hz, ha, hw⟩ := heap_covers hm hv
    obtain ⟨k, v, hk, hu, hh⟩ := heap_member hn hz
    have e : k = n := Val.nat.inj (Option.some.inj (hk.symm.trans ha))
    subst k
    exact hw.symm.trans (hu.trans hh.symm)

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
