module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Forward

/-! # Static receiver safety for mixed stores, pp. 628 and 633
The article abstracts from typing information. We check just the condition used
by Lemma 4.3. A marked slot must contain nil or a reference. Other slots are
unrestricted. Class membership and scalar signatures are separate questions.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Heap.ReceiverCheck

variable (vars fields : Nat → Bool)

/-- Reference requirements on variables and live field cells. -/
@[expose] def Fits (s : State) : Prop :=
  (∀ x, vars x = true → ∀ d, s.vars x ≠ .data d) ∧
  ∀ o, o ∈ s.live → ∀ f, fields f = true → ∀ d, s.fields o f ≠ .data d

/-- Every receiver needs reference sort. A conditional checks both arms even
if its guard is a constant. Primitive results are always scalar. -/
@[expose] def check : Term → Bool → Bool
  | .nil, _ => true
  | .var x, r => !r || vars x
  | .read a f, r => check a true && (!r || fields f)
  | .bool _, r => !r
  | .neg a, r => !r && check a false
  | .app p a, r => !r && decide (∀ i : Fin p.arity, check (a i) false = true)
  | .eq a b, r | .conj a b, r => !r && check a false && check b false
  | .ite g a b, r => check g false && check a r && check b r

/-- Check the operands and the requirement of the written slot. Freshly
allocated references and nil-initialized fields satisfy either requirement. -/
@[expose] def accepts : Action → Bool
  | .alloc _ _ => true
  | .test b => check vars fields b false
  | .assign (.var x) e => check vars fields e (vars x)
  | .assign (.field a f) e => check vars fields a true && check vars fields e (fields f)

private theorem safe {s : State} (hs : Consistent s) (fit : Fits vars fields s)
    (t : Term) (r : Bool) (h : check vars fields t r = true) :
    Receivers s t ∧ (r = true → ∀ d, t.eval s ≠ some (.data d)) := by
  induction t generalizing r with
  | nil => exact ⟨trivial, fun _ _ he => by cases he⟩
  | var x =>
    refine ⟨trivial, ?_⟩
    rintro rfl d he
    exact fit.1 x (by simpa [check] using h) d (Option.some.inj he)
  | read a f ih =>
    simp only [check, Bool.and_eq_true] at h
    have ha := ih true h.1
    refine ⟨⟨ha.2 rfl, ha.1⟩, ?_⟩
    rintro rfl d he
    rw [Term.eval] at he
    cases e : a.eval s with
    | none => simp [e] at he
    | some v =>
      rw [e] at he
      cases v with
      | ref o =>
        exact fit.2 o (eval_valid hs a e o rfl) f (by simpa using h.2) d (Option.some.inj he)
      | _ => cases he
  | bool => cases r <;> simp_all [check, Receivers]
  | neg a ih =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨(ih false h.2).1, fun e => by simp [e] at h⟩
  | app p args ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨fun i => (ih i false (h.2 i)).1, fun e => by simp [e] at h⟩
  | eq a b ia ib | conj a b ia ib =>
    simp only [check, Bool.and_eq_true] at h
    exact ⟨⟨(ia false h.1.2).1, (ib false h.2).1⟩, fun e => by simp [e] at h⟩
  | ite g a b ig ia ib =>
    simp only [check, Bool.and_eq_true] at h
    have ha := ia r h.1.2
    have hb := ib r h.2
    refine ⟨⟨(ig false h.1.1).1, ha.1, hb.1⟩, ?_⟩
    intro hr d he
    rw [Term.eval] at he
    cases eg : g.eval s <;> cases ea : a.eval s <;> cases eb : b.eval s <;>
      simp only [eg, ea, eb, select] at he <;> try contradiction
    split at he
    · exact ha.2 hr d (ea.trans he)
    · exact hb.2 hr d (eb.trans he)

theorem sorted {ρ : List Action} {s : State} (hs : Consistent s) (fit : Fits vars fields s)
    (h : ρ.all (accepts vars fields) = true) : Sorted s ρ := by
  induction ρ generalizing s with
  | nil => trivial
  | cons a tail ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have next := fun {u : State} (hu : Consistent u) (r : Fits vars fields u) => ih hu r h.2
    have ok := h.1
    cases a with
    | test b =>
      refine ⟨(safe vars fields hs fit b false ok).1, fun u act => ?_⟩
      cases act
      exact next hs fit
    | alloc x c =>
      refine ⟨trivial, fun u act => ?_⟩
      cases act with
      | alloc _ _ n _ =>
        refine next (alloc_consistent hs _ _) ⟨?_, ?_⟩
        · intro y hy d
          simp only [State.alloc]
          split
          · intro he; cases he
          · exact fit.1 y hy d
        · intro o ho f hf d
          rcases List.mem_cons.mp ho with rfl | old
          · simp [State.alloc]
          · simp only [State.alloc]
            split
            · intro he; cases he
            · exact fit.2 o old f hf d
    | assign loc e =>
      cases loc with
      | var x =>
        have rhs := safe vars fields hs fit e (vars x) ok
        refine ⟨⟨trivial, rhs.1⟩, fun u act => ?_⟩
        cases act with
        | assign step =>
          refine next (assign_consistent step hs) ?_
          cases step with
          | var ev =>
            refine ⟨fun y hy d => ?_, fit.2⟩
            simp only [State.setVar]
            split
            · next eq => exact fun k => rhs.2 (eq ▸ hy) d (ev.trans (congrArg some k))
            · exact fit.1 y hy d
      | field a f =>
        rw [accepts, Bool.and_eq_true] at ok
        have recvr := safe vars fields hs fit a true ok.1
        have rhs := safe vars fields hs fit e (fields f) ok.2
        refine ⟨⟨⟨recvr.2 rfl, recvr.1⟩, rhs.1⟩, fun u act => ?_⟩
        cases act with
        | assign step =>
          refine next (assign_consistent step hs) ?_
          cases step with
          | field _ ev =>
            refine ⟨fit.1, fun o ho g hg d => ?_⟩
            simp only [State.setField]
            split
            · next eq => exact fun k => rhs.2 (eq.2 ▸ hg) d (ev.trans (congrArg some k))
            · exact fit.2 o ho g hg d

/-- Static check to concrete termination, for the separate checked variant. -/
theorem correct {s : State} {ρ : List Action} {r : Term} (hs : Consistent s)
    (fit : Fits vars fields s) (types : ρ.all (accepts vars fields) = true)
    (path : Forward.run .checked ρ = some r) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s r :=
  Forward.checked hs (sorted vars fields hs fit types) path

end Papers.symbolic_execution_formally_explained.Heap.ReceiverCheck
