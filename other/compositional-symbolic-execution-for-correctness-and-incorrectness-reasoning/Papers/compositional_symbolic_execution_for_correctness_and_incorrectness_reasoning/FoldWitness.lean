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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Composition

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace FoldExample

/-- A variable may denote any natural number. -/
@[expose] def pc : PC := fun e => ∃ n, e[0]? = some (.nat n)

/-- The input substitution has one entry for x. -/
@[expose] def arg : Sub := ⟨[0], fun e i => if i = 0 then e[0]? else none⟩

/-- Both predicates are strictly exact. q(x) is x = 0 and p(x) is q(x) ∨ x = 1.
Equality is a linear pure assertion, hence requires emp. -/
@[expose] def meaningQP : Preds := fun p xs outs h =>
  h = empty ∧ outs = [] ∧
    ((p = "q" ∧ xs = [.nat 0]) ∨ (p = "p" ∧ (xs = [.nat 0] ∨ xs = [.nat 1])))

/-- A token at a particular substitution. -/
@[expose] def token (p : String) (θ : Sub) : Chunk :=
  fun e => (θ.val e 0).map fun v => .pred p [v] []

/-- The program variable x denotes the first symbol. -/
@[expose] def store (z : Env) : Store := fun y => if y = "x" then z[0]? else none

/-- Evaluate the actual argument of fold p(x) in its input store (extended B.5). -/
@[expose] noncomputable def actual (s : Sym) : Sub :=
  ⟨[0], fun z i => if i = 0 then (s.sto z).bind (Core.Expr.eval · (.var "x")) else none⟩

/-- One folded q, with the same symbolic parameter used by fold p. -/
@[expose] def before : Sym := ⟨fun z => some (store z), [token "q" arg], pc⟩

/-- Evaluation yields the substitution used by consumption and is defined
on every input path, including the valuation rejected by the folded q. -/
theorem actual_arg :
    actual before = arg ∧ ∀ z, before.pc z → ∃ n, (actual before).val z 0 = some (.nat n) :=
  ⟨rfl, fun _ h => h⟩

/-- First disjunct q(x). -/
@[expose] def qBody : Simple :=
  ⟨[0], fun θ => (θ 0).map fun v => .pred "q" [v] []⟩

/-- Second disjunct x = 1. -/
@[expose] def oneBody : Simple :=
  ⟨[0], fun θ => match θ 0 with | some (.nat 1) => some .pure | _ => none⟩

/-- A nonrecursive predicate definition. -/
@[expose] def defP : Definition := ⟨[[qBody], [oneBody]], token "p"⟩

/-- The two disjuncts are exactly the models of the packed instance. -/
theorem body_iff (ρ : Sub) (z : Env) (h : Heap) :
    anyOf meaningQP (ρ.val z) defP.branches h ↔ meaning meaningQP (defP.packed ρ z) h := by
  have one (q : Simple) :
      allOf meaningQP (ρ.val z) [q] = interp meaningQP (ρ.val z) q := star_emp _
  simp only [anyOf, defP, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, one, interp, qBody, oneBody, Term.eval,
    restrict, ↓reduceIte, token]
  cases eq : ρ.val z 0 with
  | none =>
    have hb : ¬bound (ρ.val z) [0] := by
      intro h
      obtain ⟨v, hv⟩ := h 0 List.mem_cons_self
      rw [eq] at hv
      contradiction
    simp [hb, meaning]
  | some v =>
    have hb : bound (ρ.val z) [0] := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨v, eq⟩
    simp only [hb, ↓reduceIte]
    cases v with
    | nat n =>
      cases n with
      | zero => simp [meaning, Piece.mean, meaningQP]
      | succ n =>
        cases n <;> simp [meaning, Piece.mean, meaningQP, emp]
    | _ => simp [meaning, Piece.mean, meaningQP]

/-- Even for different heaps the alternatives cannot overlap at the same input.
Compare the disjointness assumption at SFold in Glorious, Semantics.hs. -/
theorem disjoint_cases (θ : Logic) (h k : Heap) :
    ¬ (allOf meaningQP θ [qBody] h ∧ allOf meaningQP θ [oneBody] k) := by
  have one (q : Simple) : allOf meaningQP θ [q] = interp meaningQP θ q := star_emp _
  simp only [one, interp, qBody, oneBody, Term.eval, restrict]
  by_cases hb : bound θ [0]
  · obtain ⟨v, eq⟩ := hb 0 List.mem_cons_self
    simp only [hb, ↓reduceIte, eq]
    cases v with
    | nat n =>
      cases n with
      | zero => simp [meaning]
      | succ n => simp [meaning, Piece.mean, meaningQP]
    | _ => simp [meaning, Piece.mean, meaningQP]
  · simp [hb, meaning]

/-- There is no ambiguity in the heap, even though a branch may be inconsistent. -/
theorem exactP (ρ : Sub) (e : Env) : Exact (meaning meaningQP (defP.packed ρ e)) := by
  intro h k hh hk
  change meaning meaningQP (token "p" ρ e) _ at hh hk
  unfold token at hh hk
  cases eq : ρ.val e 0 with
  | none => rw [eq] at hh; contradiction
  | some v =>
    rw [eq] at hh hk
    exact hh.1.trans hk.1.symm

/-- One-step plan for q(x) with a known input and no outputs. -/
@[expose] def instr : Instr :=
  ⟨qBody, fun θ => (θ 0).map (fun v => .pred "q" [v]), []⟩

/-- A concrete execution of the implementation of §6 for the first branch. -/
@[expose] def afterConsume : Sym :=
  let p := fun z => before.pc z ∧ ready instr arg z
  let b := branch instr arg p (token "q" arg)
  ⟨before.sto, [], fun z => b z ∧ checkOut instr arg (token "q" arg) z⟩

/-- Learning no new outputs leaves the substitution unchanged. -/
theorem unchanged : instr.learn arg (token "q" arg) = arg := by
  unfold Instr.learn
  congr 1
  funext e n
  by_cases hn : n = 0
  · simp [arg, hn]
  · simp [arg, hn, instr]


/-- The output path constraint still allows x = 1. -/
theorem passes : afterConsume.pc [.nat 1] := by
  refine ⟨⟨⟨⟨1, rfl⟩, ⟨.pred "q" [.nat 1], rfl⟩⟩, .pred "q" [.nat 1] [], rfl, rfl⟩, ?_⟩
  unfold checkOut
  rw [unchanged]
  have hb : bound (arg.val [.nat 1]) instr.target.vars := by
    intro x hx
    simp only [instr, qBody, List.mem_singleton] at hx
    subst x
    exact ⟨.nat 1, rfl⟩
  unfold Term.eval
  simp only [hb, ↓reduceIte]
  rfl

/-- The q branch is selected without inspecting its definition, as in consPred. -/
theorem consumes : Consume .ux [instr] arg before arg afterConsume := by
  refine .next ?_ .done
  have h := passes
  have run : Step .ux instr arg before (instr.learn arg (token "q" arg)) afterConsume :=
    .matched (.ux ⟨_, h.1.1⟩) (.spatial (List.Perm.refl _)) ⟨_, h.1⟩ (.ux ⟨_, h⟩)
  rw [unchanged] at run
  exact run

/-- This is a planned, well-formed consumption satisfying the full Figure 4 contract. -/
theorem consumption_laws :
    ConsumptionContract meaningQP .ux [qBody] arg before
      (Consume .ux [instr] arg before) (Abort [instr] arg before) := by
  apply theorem6_consume (List.Perm.refl _)
  · simp [planned, instr, Instr.names, arg, qBody]
  · refine ⟨⟨[.nat 0], 0, rfl⟩, ?_⟩
    rintro z ⟨n, hn⟩
    refine ⟨⟨_, rfl⟩, empty, ?_⟩
    change models opaquePreds z [token "q" arg] empty
    rw [models_one]
    have hv : token "q" arg z = some (.pred "q" [.nat n] []) := by simp [token, arg, hn]
    rw [hv]
    rfl
  · rintro z ⟨n, hn⟩ x hx
    have hm : x = 0 := List.mem_singleton.mp hx
    subst x
    exact ⟨.nat n, hn⟩

/-- Specialize the operation to the plan used here. Other requests do not use this
plan. Only the selected branch is needed to form the fold derivation. -/
@[expose] def cons : ConsumeOp := fun m q θ s ρ t =>
  ∃ l, q.Perm (targets l) ∧ planned θ.dom l ∧ Consume m l θ s ρ t

/-- Counterexample to the UX fold implication (Theorem 3) under path-only input Wf.
The starting state has a model at x = 0. At x = 1, only the result has a model.
Both predicates are strictly exact and the final model needs just one unfolding. -/
theorem theorem3_fold_gap :
    (∃ σ, before.holds meaningQP [.nat 0] σ) ∧
    ∃ t σ, Fold defP cons .ux arg before t ∧ t.holds meaningQP [.nat 1] σ ∧
      ¬∃ σ', before.holds meaningQP [.nat 1] σ' := by
  constructor
  · refine ⟨⟨store [.nat 0], empty⟩, ⟨0, rfl⟩, rfl, ?_⟩
    rw [show before.res = [token "q" arg] from rfl, models_one]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have ok : cons .ux [qBody] arg before arg afterConsume :=
      ⟨[instr], List.Perm.refl _, by simp [planned, instr, Instr.names, arg, qBody], consumes⟩
    refine ⟨_, ⟨store [.nat 1], empty⟩, .step (List.mem_cons_self) ok,
      ⟨passes, rfl, empty, empty, left_unit _, ?_, rfl⟩, ?_⟩
    · exact ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · rintro ⟨σ, _, _, hm⟩
      rw [show before.res = [token "q" arg] from rfl, models_one] at hm
      change meaningQP "q" [.nat 1] [] σ.heap at hm
      simp [meaningQP] at hm

/-- The fold gap refutes the full UX formula, independently of the unused operations.
The empty specification context is valid and the only folded predicate is exact. -/
theorem printed_ux_fails (abort : AbortOp) (prod : ProduceOp) :
    ¬ Full.Printed.Theorem3UX (Core.noFunctions, fun _ _ => [], meaningQP, cons, abort, prod)
      (.fold defP actual) := by
  intro sound
  obtain ⟨t, σ, step, model, missing⟩ := theorem3_fold_gap.2
  obtain ⟨u, hu, _⟩ := sound exactP (by intro f q h; cases h) before .ok t [.nat 1] σ
    (.fold (by rw [actual_arg.1]; exact step)) (by decide) model
  exact missing ⟨u, hu⟩

open Core

/-- A.2 and B.2 also separate the OX conclusion at the full inline-block boundary.
Every possible symbolic input path reads the same empty state. -/
theorem printed_ox_fails (ops : Ops) :
    ¬ Full.Printed.Theorem3OX (noFunctions, fun _ _ => [], meaningQP, ops)
      (.inlineBlock freeZero) := by
  let s : Sym := ⟨fun _ => some emptyState.sto, [], fun _ => True⟩
  have hs : ∀ e, s.holds meaningQP e emptyState := fun _ => ⟨trivial, rfl, rfl⟩
  intro sound
  have safe : ∀ t, ¬ Full.Printed.Exec (noFunctions, fun _ _ => [], meaningQP, ops)
      .ox (.inlineBlock freeZero) s .abort t := by
    intro t run
    cases run with
    | block pre path _ =>
      cases path with
      | fixed _ sat =>
        obtain ⟨e, u, h⟩ := sat
        simp only [Path.lift, (pre e _).mpr (hs e)] at h
        change (none : Option State) = some u at h
        contradiction
      | choice hc _ _ => contradiction
  obtain ⟨t, δ, run, _, model⟩ := sound (by intro f q h; cases h) s safe [] _ _ _
    (hs []) free_concrete
  cases run with
  | block pre path post =>
    have h := (post δ _).mpr model
    cases path with
    | fixed _ _ =>
      simp only [Path.lift, (pre δ _).mpr (hs δ)] at h
      change some (missingZero "MissingNegCell") = some (missingZero "MissingCell") at h
      exact tags_differ (Option.some.inj h).symm
    | choice hc _ _ => contradiction

end FoldExample

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
