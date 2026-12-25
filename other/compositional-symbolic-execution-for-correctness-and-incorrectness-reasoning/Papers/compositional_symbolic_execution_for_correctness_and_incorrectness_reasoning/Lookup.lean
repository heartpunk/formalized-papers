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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.HeapView

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

open CSE

/-- The alternatives of Fig. 3 plus the type and negative-cell clauses in B.2. -/
inductive ReadCase where
  | hit (a v : SVal)
  | eval
  | badType
  | absent
  | freed (a : SVal)

/-- Only bindings that occur in the explicit heap may be selected by lookup. -/
@[expose] def ReadCase.available (H : SHeap) : ReadCase → Prop
  | .hit a v => (a, some v) ∈ H
  | .freed a => (a, none) ∈ H
  | _ => True

/-- Guard refinement. The alias branches compare symbolic values at the same valuation. -/
@[expose] def ReadCase.guard (H : SHeap) (r : SVal) (ε : Env) : ReadCase → Prop
  | .hit a _ | .freed a => ∃ n, r ε = some (.nat n) ∧ a ε = some (.nat n)
  | .eval => r ε = none
  | .badType => ∃ v, r ε = some v ∧ ∀ n, v ≠ .nat n
  | .absent => ∃ n, r ε = some (.nat n) ∧ ∀ a w, (a, w) ∈ H → a ε ≠ some (.nat n)

/-- Only absence is a missing-resource error. -/
@[expose] def ReadCase.outcome : ReadCase → Outcome
  | .hit .. => .ok
  | .absent => .miss
  | _ => .err

/-- Update the destination for a hit, and err in every error case. -/
@[expose] def ReadCase.dest (x : String) : ReadCase → String
  | .hit .. => x
  | _ => "err"

/-- RHS of the symbolic assignment, including the four different diagnostic payloads. -/
@[expose] def ReadCase.value (e : Expr) (r : SVal) : ReadCase → SVal
  | .hit _ v => v
  | .eval => fun _ => some (evalError e)
  | .badType => fun ε => (r ε).map fun v => typeError e v "Nat"
  | .freed _ => fun ε => (r ε).map fun v => .list [.str "UseAfterFree", .str e.text, v]
  | .absent => fun ε => (r ε).map fun v => .list [.str "MissingCell", .str e.text, v]

/-- Symbolic lookup writes exactly one expression, retains the heap and strengthens the PC. -/
@[expose] noncomputable def ReadCase.post (b : ReadCase) (S : SState) (x : String)
    (e : Expr) : SState where
  sto y := if y = b.dest x then some (b.value e (compile S.sto e)) else S.sto y
  res := S.heap
  pc ε := S.pc ε ∧ b.guard S.heap (compile S.sto e) ε

/-- Fig. 3's SAT check is performed per candidate, independently of which valuation is
later used to interpret its result. -/
@[expose] def Lookup (S : SState) (x : String) (e : Expr) (o : Outcome) (T : SState) : Prop :=
  ∃ b : ReadCase, b.available S.heap ∧ o = b.outcome ∧ T = b.post S x e ∧ sat T.pc

variable {S : SState} {e : Expr} {x : String} {ε : Env} {h : Heap} {b : ReadCase}

/-- Writing a symbolic RHS that evaluates to v is interpreted as writing v. -/
theorem write_iff {v : Val} (hval : b.value e (compile S.sto e) ε = some v) :
    storeAt (b.post S x e).sto ε =
      (put ⟨storeAt S.sto ε, h⟩ (b.dest x) v).sto := by
  funext y
  by_cases he : y = b.dest x
  · simp [storeAt, ReadCase.post, he, put, hval]
  · simp [storeAt, ReadCase.post, he, put]

/-- An alias branch coincides with concrete lookup at every model satisfying its guard. -/
theorem lookup_replay (ha : b.available S.heap)
    (hg : b.guard S.heap (compile S.sto e) ε) (hh : heapAt S.heap ε h) :
    access ⟨storeAt S.sto ε, h⟩ e "MissingCell" (fun _ v =>
      (.ok, put ⟨storeAt S.sto ε, h⟩ x v)) =
      (b.outcome, ⟨storeAt (b.post S x e).sto ε, h⟩) := by
  cases b with
  | hit a v =>
    obtain ⟨n, hr, hv⟩ := hg
    obtain ⟨k, c, hk, hc, hn⟩ := heap_member (a := a) (w := some v) hh ha
    have : k = n := Val.nat.inj (Option.some.inj (hk.symm.trans hv))
    subst k
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hval : (ReadCase.hit a v).value e (compile S.sto e) ε = some u := hu
    rw [write_iff (h := h) hval]
    rw [compile_correct] at hr
    simp [access, hr, hn, ReadCase.outcome, ReadCase.dest, put]
    rfl
  | eval =>
    have hval : ReadCase.eval.value e (compile S.sto e) ε = some (evalError e) := rfl
    rw [write_iff (h := h) hval]
    change compile S.sto e ε = none at hg
    rw [compile_correct] at hg
    simp [access, hg, ReadCase.outcome, ReadCase.dest, fail, put]
    rfl
  | badType =>
    obtain ⟨v, hv, hne⟩ := hg
    have hval : ReadCase.badType.value e (compile S.sto e) ε =
        some (typeError e v "Nat") := by simp [ReadCase.value, hv]
    rw [write_iff (h := h) hval]
    rw [compile_correct] at hv
    cases v with
    | nat n => exact False.elim (hne n rfl)
    | _ =>
      simp [access, hv, ReadCase.outcome, ReadCase.dest, fail, put]
      rfl
  | absent =>
    obtain ⟨n, hr, hn⟩ := hg
    have he := (outside_iff hh).mp hn
    have hval : ReadCase.absent.value e (compile S.sto e) ε =
        some (.list [.str "MissingCell", .str e.text, .nat n]) := by
      simp [ReadCase.value, hr]
    rw [write_iff (h := h) hval]
    rw [compile_correct] at hr
    simp [access, hr, he, ReadCase.outcome, ReadCase.dest, put]
    rfl
  | freed a =>
    obtain ⟨n, hr, hv⟩ := hg
    obtain ⟨k, c, hk, hc, hn⟩ := heap_member (a := a) (w := none) hh ha
    have : k = n := Val.nat.inj (Option.some.inj (hk.symm.trans hv))
    subst k
    have : Cell.freed = c := Option.some.inj hc
    subst c
    have hval : (ReadCase.freed a).value e (compile S.sto e) ε =
        some (.list [.str "UseAfterFree", .str e.text, .nat n]) := by
      simp [ReadCase.value, hr]
    rw [write_iff (h := h) hval]
    rw [compile_correct] at hr
    simp [access, hr, hn, ReadCase.outcome, ReadCase.dest, fail, put]
    rfl

/-- A concrete interpretation of the explicit heap always selects a symbolic branch. -/
theorem lookup_cover (r : SVal) (hh : heapAt S.heap ε h) :
    ∃ b : ReadCase, b.available S.heap ∧ b.guard S.heap r ε := by
  cases hr : r ε with
  | none => exact ⟨.eval, trivial, hr⟩
  | some v =>
    cases v with
    | nat n =>
      cases he : h n with
      | none => exact ⟨.absent, trivial, n, hr, (outside_iff hh).mpr he⟩
      | some c =>
        obtain ⟨a, w, hz, ha, _⟩ := heap_covers hh he
        cases w with
        | none => exact ⟨.freed a, hz, n, hr, ha⟩
        | some v => exact ⟨.hit a v, hz, n, hr, ha⟩
    | _ => exact ⟨.badType, trivial, _, hr, fun _ h => by contradiction⟩

/-- Core OX for the explicitly split lookup table. No extension is required. -/
theorem lookup_ox {s t : State} {o : Outcome} {γ : Context} {p : Policy}
    (hm : (extendState S []).holds opaquePreds ε s)
    (hr : Run p γ (.atom (.lookup x e)) s o t) :
    ∃ T, Lookup S x e o T ∧ (extendState T []).holds opaquePreds ε t := by
  obtain ⟨hp, hs, hh⟩ := core_iff.mp hm
  obtain ⟨b, ha, hg⟩ := lookup_cover (S := S) (compile S.sto e) hh
  obtain ⟨u, h⟩ := s
  dsimp only at hs
  subst u
  cases hr with
  | atom step =>
    have he := (lookup_replay (x := x) ha hg hh).symm.trans (Option.some.inj step)
    cases he
    exact ⟨b.post S x e, ⟨b, ha, rfl, rfl, ε, hp, hg⟩, core_iff.mpr ⟨⟨hp, hg⟩, rfl, hh⟩⟩

/-- Core UX for the explicitly split lookup table, recovering the original store. -/
theorem lookup_ux {T : SState} {o : Outcome} {t : State} (p : Policy) (γ : Context)
    (ht : Lookup S x e o T) (hm : (extendState T []).holds opaquePreds ε t) :
    ∃ s, (extendState S []).holds opaquePreds ε s ∧ Run p γ (.atom (.lookup x e)) s o t := by
  obtain ⟨b, ha, rfl, rfl, _⟩ := ht
  obtain ⟨⟨hp, hg⟩, hs, hh⟩ := core_iff.mp hm
  obtain ⟨u, h⟩ := t
  dsimp only at hs
  subst u
  exact ⟨⟨storeAt S.sto ε, h⟩, core_iff.mpr ⟨hp, rfl, hh⟩,
    .atom (w := .null) (congrArg some (lookup_replay (x := x) ha hg hh))⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
