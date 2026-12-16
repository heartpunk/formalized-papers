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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Lookup

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

open CSE

/-! Relate the explicit heap of §4.1 to the partial state functions used for
collecting paths. No matching assumption about command execution is required. -/

variable {S : SState} {ε δ : Env} {s t : State} {n : Nat}

/-- Observations before heap interpretation. In particular we retain each address,
its value or negative-cell marker, and failures of expression evaluation. -/
@[expose] def fields (S : SState) (ε : Env) : Store × List (Option Piece) :=
  (storeAt S.sto ε, S.heap.map fun z => heapChunk z ε)

/-- Free names are confined to the first n positions. Adding fresh bindings cannot
change earlier defined entries or invalidate a true path condition. Denotations are
arbitrary Lean functions, so these properties of first-order terms are explicit. -/
@[expose] def Scoped (S : SState) (n : Nat) : Prop :=
  (∀ ε δ : Env, ε.take n = δ.take n → (S.pc ε ↔ S.pc δ) ∧ fields S ε = fields S δ) ∧
  ∀ ε δ, Extends ε δ → S.pc ε → S.pc δ ∧ fields S ε = fields S δ

private theorem same_heap (H : SHeap)
    (h : (H.map fun z => heapChunk z ε) = (H.map fun z => heapChunk z δ)) :
    heapAt H ε = heapAt H δ := by
  induction H with
  | nil => rfl
  | cons z H ih =>
    obtain ⟨a, b⟩ := List.cons.inj h
    change star (meaning opaquePreds (heapChunk z ε)) (heapAt H ε) =
      star (meaning opaquePreds (heapChunk z δ)) (heapAt H δ)
    change heapChunk z ε = heapChunk z δ at a
    rw [a, ih b]

private theorem same_input (pc : S.pc ε → S.pc δ) (h : fields S ε = fields S δ)
    (model : (extendState S []).holds opaquePreds ε s) :
    (extendState S []).holds opaquePreds δ s := by
  obtain ⟨valid, sto, heap⟩ := core_iff.mp model
  obtain ⟨a, b⟩ := Prod.mk.inj h
  exact core_iff.mpr ⟨pc valid, a.symm.trans sto, same_heap _ b ▸ heap⟩

/-- Read the unique interpretation, if any. Uniqueness relies on the absence of
folded predicates and is deliberately restricted to the explicit heap. -/
@[expose] noncomputable def interpret (S : SState) (ε : Env) : Option State :=
  open Classical in
  if h : ∃ s, (extendState S []).holds opaquePreds ε s then some h.choose else none

/-- Decoding recovers exactly the models from the explicit representation. -/
theorem interpret_iff : interpret S ε = some s ↔ (extendState S []).holds opaquePreds ε s := by
  unfold interpret
  split
  · rename_i h
    constructor
    · intro e
      cases Option.some.inj e
      exact h.choose_spec
    · intro hs
      have a := core_iff.mp h.choose_spec
      have b := core_iff.mp hs
      have eq : ∀ x y : State, x.sto = y.sto → x.heap = y.heap → x = y := by
        rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl
        rfl
      exact congrArg some (eq _ _ (a.2.1.symm.trans b.2.1) (heap_unique a.2.2 b.2.2))
  · rename_i h
    exact iff_of_false (by intro he; cases he) (fun hs => h ⟨_, hs⟩)

/-- Embed the explicit core state in the path semantics. -/
@[expose] noncomputable def asPath (h : Scoped S n) : Path where
  run := interpret S
  bound := n
  stable {ε δ s} ext hs := by
    have hm := interpret_iff.mp hs
    obtain ⟨hp, he⟩ := h.2 ε δ ext hm.1
    exact interpret_iff.mpr (same_input (fun _ => hp) he hm)
  support {ε δ} e := by
    obtain ⟨hp, he⟩ := h.1 ε δ e
    cases a : interpret S ε with
    | some s => exact (interpret_iff.mpr (same_input hp.mp he (interpret_iff.mp a))).symm
    | none =>
      cases b : interpret S δ with
      | none => rfl
      | some s =>
        have c := interpret_iff.mpr (same_input hp.mpr he.symm (interpret_iff.mp b))
        rw [a] at c
        contradiction

/-- Representation theorem at every valuation, also for unsatisfiable sources. -/
theorem asPath_iff (h : Scoped S n) : (asPath h).run ε = some s ↔
    (extendState S []).holds opaquePreds ε s := interpret_iff

/-- The two representations agree on the full set of output models of Fig. 3 at
each fixed valuation. No fresh name or extension is needed. The split rules and
outcome-indexed traces may group branches differently. -/
theorem lookup_iff (h : Scoped S n) (γ : Context) (x : String) (e : Expr) (o : Outcome) :
    (∃ T, Lookup S x e o T ∧ (extendState T []).holds opaquePreds ε t) ↔
    ∃ Q, Trace .repaired γ (.atom (.lookup x e)) (asPath h) o Q ∧ Q.run ε = some t := by
  constructor
  · rintro ⟨T, branch, out⟩
    obtain ⟨u, model, run⟩ := lookup_ux .repaired γ branch out
    cases run with
    | atom step =>
      let q := (asPath h).lift fun z => transfer .repaired (.lookup x e) o z .null
      have result : q.run ε = some t :=
        Path.lift_iff.mpr ⟨u, (asPath_iff h).mpr model, transfer_iff.mpr step⟩
      exact ⟨q, .fixed rfl ⟨ε, t, result⟩, result⟩
  · rintro ⟨Q, trace, out⟩
    obtain ⟨u, model, run⟩ := ux_simulation trace out
    exact lookup_ox ((asPath_iff h).mp model) run

/-- A finite heap described by optional slots. Vacant slots use no resource.
A negative cell, in contrast, still occupies its address. -/
@[expose] def describes : List (Option (Nat × Cell)) → Heap → Prop
  | [], h => h = empty
  | none :: rest, h => describes rest h
  | some (k, c) :: rest, h => ∃ u, Join (single k c) u h ∧ describes rest u

/-- A uniform bound on the number of cells of any one model of a path. The
addresses may depend on the valuation and need not be bounded integers. -/
@[expose] def Bounded (P : Path) (n : Nat) : Prop :=
  ∀ ε s, P.run ε = some s →
    ∃ slots : Fin n → Option (Nat × Cell), describes (List.ofFn slots) s.heap

private theorem unique_slots {l : List (Option (Nat × Cell))} {h k : Heap}
    (a : describes l h) (b : describes l k) : h = k := by
  induction l generalizing h k with
  | nil => exact Eq.trans a (Eq.symm b)
  | cons x xs ih =>
    match x with
    | none => exact ih a b
    | some (n, c) =>
      obtain ⟨u, hu, ha⟩ := a
      obtain ⟨v, hv, hb⟩ := b
      cases ih ha hb
      funext j
      rcases hu j with ⟨hu, h⟩ | ⟨hu, h⟩ <;>
        rcases hv j with ⟨hv, k⟩ | ⟨hv, k⟩ <;> simp_all only

private def chunk : Option (Nat × Cell) → Piece
  | none => .pure
  | some (k, c) => .cell k c

private theorem slots_mean (d : Preds) (l : List (Option (Nat × Cell))) :
    sep (fun z => (chunk z).mean d) l = describes l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sep, ih]
    match x with
    | none => exact emp_star _
    | some (k, c) =>
      funext h
      apply propext
      constructor
      · rintro ⟨_, u, j, rfl, ok⟩
        exact ⟨u, j, ok⟩
      · rintro ⟨u, j, ok⟩
        exact ⟨_, u, j, rfl, ok⟩

private theorem slots_model (d : Preds) (e : Env)
    (slots : Env → Fin n → Option (Nat × Cell)) :
    models d e (List.ofFn fun i => fun z => some (chunk (slots z i))) =
      describes (List.ofFn (slots e)) := by
  rw [← slots_mean d]
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun z i => slots z i.succ)
    rw [List.ofFn_succ, List.ofFn_succ]
    exact congrArg (star (meaning d (some (chunk (slots e 0))))) ih

/-- Each finite-shape core path has a representation by extended resources.
The proof chooses an enumeration for each heap. It never needs to choose an
interpretation for a folded predicate or identify two distinct output heaps. -/
theorem represent (d : Preds) (P : Path) (h : Bounded P n) :
    ∃ t : Sym, ∀ e σ, P.run e = some σ ↔ t.holds d e σ := by
  have slotsAt : ∀ e, ∃ slots : Fin n → Option (Nat × Cell),
      ∀ s, P.run e = some s → describes (List.ofFn slots) s.heap := by
    intro e
    cases he : P.run e with
    | none => exact ⟨fun _ => none, fun _ he' => by cases he'⟩
    | some s =>
      obtain ⟨slots, ok⟩ := h e s he
      exact ⟨slots, fun t ht => by cases ht; exact ok⟩
  let slots := fun e => (slotsAt e).choose
  let res : Res := List.ofFn fun i => fun z => some (chunk (slots z i))
  refine ⟨⟨fun e => (P.run e).map State.sto, res, fun e => ∃ s, P.run e = some s⟩, ?_⟩
  intro e σ
  change _ ↔ (∃ s, P.run e = some s) ∧ (P.run e).map State.sto = some σ.sto ∧
    models d e res σ.heap
  unfold res
  rw [slots_model]
  constructor
  · exact fun he => ⟨⟨_, he⟩, by rw [he]; rfl, (slotsAt e).choose_spec σ he⟩
  · rintro ⟨⟨s, he⟩, hs, hh⟩
    rw [he] at hs ⊢
    have a := Option.some.inj hs
    have b := unique_slots ((slotsAt e).choose_spec s he) hh
    exact congrArg some (show s = σ from by cases s; cases σ; cases a; cases b; rfl)

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
