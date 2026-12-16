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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Predicates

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

/-- One folded q, with the same symbolic parameter used by fold p. -/
@[expose] def before : Sym := ⟨fun _ => some (fun _ => none), [token "q" arg], pc⟩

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
  · refine ⟨⟨fun _ => none, empty⟩, ⟨0, rfl⟩, rfl, ?_⟩
    rw [show before.res = [token "q" arg] from rfl, models_one]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have ok : cons .ux [qBody] arg before arg afterConsume :=
      ⟨[instr], List.Perm.refl _, by simp [planned, instr, Instr.names, arg, qBody], consumes⟩
    refine ⟨_, ⟨fun _ => none, empty⟩, .step (List.mem_cons_self) ok,
      ⟨passes, rfl, empty, empty, left_unit _, ?_, rfl⟩, ?_⟩
    · exact ⟨rfl, rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · rintro ⟨σ, _, _, hm⟩
      rw [show before.res = [token "q" arg] from rfl, models_one] at hm
      change meaningQP "q" [.nat 1] [] σ.heap at hm
      simp [meaningQP] at hm

end FoldExample

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
