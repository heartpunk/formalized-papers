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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.arxiv_2611_28916.UXCheck

public section

namespace Papers.arxiv_2611_28916.Check.Replay

open Enc Front

variable {D : Decl} {F : String → SMT.Definition} {R : Type} {B : SMT.Reals R}
  {q : Query} {gs : String → SMT.Ground R} {A : Model} {T : Ctx} {e : Expr}

/-- Ground assignment after guard normalization and restriction, as in WithEquations. -/
@[expose] noncomputable def target (B : SMT.Reals R) (D : Decl) (q : Query)
    (gs : String → SMT.Ground R) : Valuation :=
  restrict q.types q.names (SMT.values B D q.types gs) .absent

/-- The relation under the two existential quantifiers of WithEquations. -/
@[expose] def Solution (B : SMT.Reals R) (D : Decl) (F : String → SMT.Definition)
    (q : Query) (A : Model) (gs : String → SMT.Ground R) : Prop :=
  SMT.Generated D F A ∧ SMT.GroundGuards B D q.types q.names gs ∧
    Passes D A (target B D q gs) q.terms ∧
    Term.run D A (target B D q gs) q.terms.body = .rep (.bool true)

/-- Guarded variables have only the first two forms. An extra value is
unusable and the agreement theorem below excludes it at every name. -/
@[expose] def read (η : Valuation) : Env := fun x =>
  match η x with
  | .rep v => some v
  | .absent | .extra _ => none

/-- Pointwise decoding needs no selection of a source environment. -/
theorem decode {η : Valuation} {names : List String} (g : Guards D T names η)
    (ext : Extension D T names η) :
    Models D T (read η) ∧ Legal D (read η) ∧ ∀ x, Enc.Equiv (read η x) (η x) := by
  have each : ∀ x, SMT.Guard D (T x) (η x) := by
    intro x
    cases h : T x with
    | some t => rw [← h]; exact g x (.inr ⟨t, h⟩)
    | none =>
      by_cases hx : x ∈ names
      · rw [← h]; exact g x (.inl hx)
      · exact ext x (by simp [Declared, hx, h])
  have same : ∀ x v, Enc.Equiv v (η x) → read η x = v := by
    intro x v eq
    unfold read
    rw [show η x = embed v from eq]
    cases v <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, eq, h, _⟩ := each x
    rw [same x v eq]
    exact h
  · intro x
    obtain ⟨v, eq, _, h⟩ := each x
    rw [same x v eq]
    exact h
  · intro x
    obtain ⟨v, eq, _⟩ := each x
    rw [same x v eq]
    exact eq

/-- Every satisfying model of the actual emitted packet decodes to a source
solution. The function dependencies follow from compilation of the definitions. -/
theorem expression (v : Data.Valid (Source.source D F)) (wf : Data.WellFormed (Source.source D F))
    (ar : Source.Arity D F) (sent : translate (Data.backend v) T e = some q)
    (answer : Solution B (Data.backend v) F q A gs) :
    let η := target B (Data.backend v) q gs
    Models (Data.backend v) T (read η) ∧ Legal (Data.backend v) (read η) ∧
      (∀ x, Enc.Equiv (read η x) (η x)) ∧ Holds (Data.backend v) (read η) e := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨gen, guards, ok⟩ := answer
  obtain ⟨g, ext⟩ := restricted ((SMT.ground_guards_iff B gs).mp guards)
  obtain ⟨ht, hl, eq⟩ := decode g ext
  exact ⟨ht, hl, eq, (Enc.bool_iff (Data.good v wf) (Source.satisfies v wf ar gen)
    ht hl eq hp).mpr ok⟩

/-- Recover the bindings in their original order, failing on an undefined entry. -/
@[expose] def bindings : List (String × Option V) → Option (List (String × V))
  | [] => some []
  | (_, none) :: _ => none
  | (x, some v) :: xs => (bindings xs).map ((x, v) :: ·)

/-- Recover allocated cells without inventing a value at an undefined address. -/
@[expose] def cells : Rows → Option Heap
  | [] => some []
  | (some (.nat n), some v) :: xs => (cells xs).map ((n, v) :: ·)
  | _ => none

theorem bindings_read {xs s} (h : StoreAt D xs s) : bindings xs = some s := by
  induction h with
  | empty => rfl
  | add _ _ ih => rw [bindings, ih]; rfl

theorem cells_read {xs μ} (h : Represents D xs μ) : cells xs = some μ := by
  induction h with
  | empty => rfl
  | add _ _ _ ih => rw [cells, ih]; rfl

variable {P : Type} {state : State Cells P} {own : MemoryRel P Heap} {join : Join Heap}

/-- Reconstruct concrete store and heap from one assignment to the linear state.
Hidden predicates are deliberately unsupported, just as in stateSat UX. -/
@[expose] noncomputable def materialize (D : Decl) (θ : Env) (s : State Cells P) :
    Option Fresh.Raw := do
  match s.preds with
  | [] => return (← bindings (storeValues D θ s.store), ← cells (rowsAt D θ s.mem))
  | _ => none

/-- Complete reconstruction at a single decoded model of the state formula. -/
theorem state_model {θ : Env} (nil : state.preds = []) (ht : Models D state.types θ)
    (hl : Legal D θ) (h : Holds D θ (formula (linear D) state)) :
    ∃ t, materialize D θ state = some t ∧ RepresentsState D (linear D) own join state θ t := by
  obtain ⟨pc, rest⟩ := conjunction.mp h
  obtain ⟨store, heap⟩ := conjunction.mp rest
  obtain ⟨b, hb⟩ := (storePC_iff _).mp store
  obtain ⟨μ, hμ⟩ := (heapPC_iff _).mp heap
  refine ⟨(b, μ), ?_, hl, ht, pc, hb, μ, hμ, ?_⟩
  · simp [materialize, nil, bindings_read hb, cells_read hμ]
  · rw [nil]; exact .nil

variable {γ : Impl Env Fresh.Raw} {d : Resources Fresh.Raw} {Γ : Specs Env Fresh.Raw}
  {Λ : Lemmas Env Fresh.Raw} {c : Cmd Env Fresh.Raw} {p u : Path Env Fresh.Raw}
  {k : Outcome} {solve : Query → Answer}

/-- Trace a positive UX check back to the very packet sent to the solver.
In particular neither static rejection nor an encoding failure can reach SAT. -/
theorem issued (hd : Good D) (sound : Reliable D (checkSat D solve))
    (yes : stateSat (checkSat D solve) (linear D) .ux state = .sat) :
    state.preds = [] ∧ ¬ Reject D state.types (formula (linear D) state) ∧
      ∃ q, translate D state.types (formula (linear D) state) = some q ∧
        q.sorted D ∧ solve q = .sat := by
  have nil : state.preds = [] := by
    cases h : state.preds with
    | nil => rfl
    | cons a as => simp [stateSat, h] at yes
  simp only [stateSat, nil] at yes
  obtain ⟨_, _, ht, _⟩ := (sound _ _).ux yes
  have ctx : ContextWF D state.types := by
    intro x t hx
    obtain ⟨_, _, hw⟩ := ht x t hx
    exact hw.wf
  unfold checkSat decideQuery at yes
  split at yes
  · contradiction
  next ok =>
    cases sent : translate D state.types (formula (linear D) state) with
    | none => simp [sent] at yes
    | some q =>
      refine ⟨nil, ok, q, rfl, ?_, by simpa [sent] using yes⟩
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp sent
      exact ⟨ctx, sorted_as hd ctx (by trivial : Wf D .bool) ha⟩

/-- Run the source program at the exact decoded valuation of a supplied
solution. This direction needs neither a compliant solver nor a semantic oracle. -/
theorem replay (v : Data.Valid (Source.source D F)) (wf : Data.WellFormed (Source.source D F))
    (ar : Source.Arity D F) (valid : UX.Valid γ Γ) (lemmas : ValidLemmas Λ)
    (step : UX.Step d Γ Λ c p k u)
    (view : Front.Entails (RepresentsState (Data.backend v) (linear (Data.backend v))
      own join state) u) (nil : state.preds = [])
    (sent : translate (Data.backend v) state.types (formula (linear (Data.backend v)) state) =
      some q)
    (answer : Solution B (Data.backend v) F q A gs) :
    let θ := read (target B (Data.backend v) q gs)
    ∃ s t, materialize (Data.backend v) θ state = some t ∧ p θ s ∧
      RepresentsState (Data.backend v) (linear (Data.backend v)) own join state θ t ∧
      u θ t ∧ Run γ none s c k t := by
  obtain ⟨ht, hl, _, h⟩ := expression v wf ar sent answer
  obtain ⟨t, recovered, ht⟩ := state_model (own := own) (join := join) nil ht hl h
  have out := view _ _ ht
  obtain ⟨s, input, run⟩ := UX.sound valid lemmas step out
  exact ⟨s, t, recovered, input, ht, out, run⟩

/-- A compliant solver need only answer SAT. A solution then exists, and
*each* solution to this same packet reconstructs its own execution. -/
theorem checked (v : Data.Valid (Source.source D F)) (wf : Data.WellFormed (Source.source D F))
    (ar : Source.Arity D F) (ty : SMT.ConsistentDefinitions (Data.backend v) F)
    (solver : Compliant (Query.sorted (Data.backend v)) (WithEquations B (Data.backend v) F) solve)
    (valid : UX.Valid γ Γ) (lemmas : ValidLemmas Λ) (step : UX.Step d Γ Λ c p k u)
    (view : Front.Entails (RepresentsState (Data.backend v) (linear (Data.backend v))
      own join state) u)
    (yes : stateSat (checkSat (Data.backend v) solve) (linear (Data.backend v)) .ux state =
      .sat) :
    let b := Data.backend v
    state.preds = [] ∧ ¬ Reject b state.types (formula (linear b) state) ∧
      ∃ q, translate b state.types (formula (linear b) state) = some q ∧ q.sorted b ∧
        solve q = .sat ∧ (∃ A gs, Solution B b F q A gs) ∧
        ∀ A gs, Solution B b F q A gs →
          let θ := read (target B b q gs)
          ∃ s t, materialize b θ state = some t ∧ p θ s ∧
            RepresentsState b (linear b) own join state θ t ∧ u θ t ∧ Run γ none s c k t := by
  have hd := Data.good v wf
  have reliable := with_equations hd (Source.denotes v ar) ty (Source.wellFounded v ar) solver
  obtain ⟨nil, ok, q, sent, sorted, pos⟩ := issued hd reliable yes
  exact ⟨nil, ok, q, sent, sorted, pos, solver.yes sorted pos,
    fun _ _ => replay v wf ar valid lemmas step view nil sent⟩

/-- Conversely, realize an individual source model in the generated equations.
The decoded assignment retains precisely the declared part of the environment,
including typed names absent from the expression. -/
theorem realize (B : SMT.Reals R) (v : Data.Valid (Source.source D F))
    (wf : Data.WellFormed (Source.source D F)) (ar : Source.Arity D F)
    (ty : SMT.ConsistentDefinitions (Data.backend v) F)
    (sent : translate (Data.backend v) T e = some q)
    {θ : Env} (ht : Models (Data.backend v) T θ) (hl : Legal (Data.backend v) θ)
    (h : Holds (Data.backend v) θ e) :
    ∃ A gs, Solution B (Data.backend v) F q A gs ∧
      read (target B (Data.backend v) q gs) = restrict T (fv e) θ none := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨A, theory, gen⟩ := Source.model v wf ar ty
  obtain ⟨gs, guards, agree⟩ := SMT.lift_valuation B (from_source ht hl (fv e)).1
  let η := restrict T (fv e) (SMT.values B (Data.backend v) T gs) .absent
  have same : read η = restrict T (fv e) θ none := by
    funext x
    unfold read η
    rw [agree]
    by_cases present : Declared T (fv e) x
    · simp only [restrict, ite_eq_left present, valuation]
      cases θ x <;> rfl
    · simp [restrict, present]
  have value : Enc.eval (Data.backend v) (read η) e = some (.bool true) := by
    rw [same]
    exact (eval_agree (fun x hx => ite_eq_left (show Declared T (fv e) x from .inl hx))).trans h
  obtain ⟨g, ext⟩ := restricted ((SMT.ground_guards_iff B gs).mp guards)
  obtain ⟨ht', hl', eq⟩ := decode g ext
  exact ⟨A, gs, ⟨gen, guards, (Enc.bool_iff (Data.good v wf) theory.1 ht' hl' eq hp).mp value⟩,
    same⟩

end Papers.arxiv_2611_28916.Check.Replay
