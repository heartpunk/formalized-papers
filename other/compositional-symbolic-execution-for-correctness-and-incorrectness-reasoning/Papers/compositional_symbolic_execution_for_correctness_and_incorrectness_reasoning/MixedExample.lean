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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Mixed
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Planner

@[expose] public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Mixed.Example

open Core

/-- A closed source procedure which removes a cell before reporting an error. -/
def destroy : Impl :=
  ⟨[], [], .seq (.atom (.free (.lit (.nat 0)))) (.atom (.error (.lit .null))), .lit .null⟩

/-- The one-function implementation. -/
def code : Core.Context := fun name => if name = "destroy" then some destroy else none

/-- The diagnostic is visible to the caller. -/
def diagnostic : Val := .list [.str "Error", .null]

/-- The input owns a live cell. -/
def live : Heap := single 0 (.live (.nat 7))

/-- The body ends with the freed cell still in its footprint. -/
def dead : Heap := single 0 .freed

/-- The same interface can be used in either mode. The external error
post checks both the freed cell and the exported diagnostic. -/
def spec : Spec where
  args := []
  pre := [(Planner.Atom.cell (.lit (.nat 0)) (.lit (.nat 7))).simple]
  post o := if o = .err then
    [[(Planner.Atom.freed (.lit (.nat 0))).simple,
      (Planner.Atom.test (.equal (.var 0) (.lit diagnostic))).simple]]
    else []
  witnesses _ := []
  result := 0

/-- The context has one alternative in each mode. -/
def specifications : CSE.Context := fun name _ => if name = "destroy" then [spec] else []

private theorem eval (a : Planner.Atom) (σ : Logic) :
    a.simple.eval σ = PlanSearch.strict (Planner.instruction .glorious [] a) σ :=
  (PlanSearch.strict_eq (Planner.instruction .glorious [] a) σ).symm

/-- The precondition describes exactly one heap. -/
theorem pre (θ : Logic) (h : Heap) : allOf opaquePreds θ spec.pre h ↔ h = live := by
  simp only [allOf, spec, sep, star_emp, interp, eval]
  rfl

private theorem test_eval (θ : Logic) (v : Val) :
    (Planner.Atom.test (.equal (.var 0) (.lit diagnostic))).simple.eval
      (spec.bind .err θ [v]) = if v = diagnostic then some .pure else none := by
  rw [eval]
  change (if some (decide (v = diagnostic)) = some true then some Piece.pure else none) = _
  simp

/-- The external assertion fixes the entire output, with no hidden frame. -/
theorem post (θ : Logic) (o : Outcome) (v : Val) (h : Heap) :
    spec.ensures opaquePreds θ o v h ↔ o = .err ∧ v = diagnostic ∧ h = dead := by
  cases o with
  | ok | miss | abort => simp [Spec.ensures, spec, anyOf]
  | err =>
    have postEq : spec.post .err =
        [[(Planner.Atom.freed (.lit (.nat 0))).simple,
          (Planner.Atom.test (.equal (.var 0) (.lit diagnostic))).simple]] := rfl
    simp only [Spec.ensures, show spec.witnesses .err = [] from rfl,
      List.length_eq_zero_iff, List.length_nil, anyOf, postEq, List.mem_singleton,
      exists_eq_left, allOf, sep, star_emp, interp]
    rw [test_eval]
    by_cases hv : v = diagnostic
    · subst v
      rw [ite_eq_left rfl, eval]
      simp only [meaning, Piece.mean, star_emp, true_and]
      rfl
    · rw [ite_eq_right hv]
      simp [meaning, star, hv]

private theorem free_eq (s : Store) (w : Val) :
    (Atom.free (.lit (.nat 0))).step .repaired ⟨s, live⟩ w =
      some (.ok, ⟨s, dead⟩) := by
  have eq : (setCell ⟨s, live⟩ 0 .freed).heap = dead := by
    funext n
    by_cases h : n = 0 <;> simp [h, setCell, live, dead, single]
  exact congrArg (fun h => some (Outcome.ok, State.mk s h)) eq

/-- Every execution of the body gives the same error and modified heap. -/
theorem body {p : Policy} {s : Store} {o : Outcome} {z : State} :
    Run p code destroy.body ⟨s, live⟩ o z ↔
      o = .err ∧ z = put ⟨s, dead⟩ "err" diagnostic := by
  constructor
  · intro run
    cases run with
    | next free report =>
      cases free with
      | atom hf =>
        rw [free_eq] at hf
        cases hf
        cases report with
        | atom hr =>
          change some (Outcome.err, put ⟨s, dead⟩ "err" diagnostic) = some _ at hr
          cases hr
          exact ⟨rfl, rfl⟩
    | stop ne free =>
      cases free with
      | atom hf =>
        rw [free_eq] at hf
        cases hf
        contradiction
  · rintro ⟨rfl, rfl⟩
    exact .next (t := ⟨s, dead⟩) (.atom (free_eq s .null)) (.atom (w := .null) rfl)

/-- Internal validity for success and error, in both modes and both policies. -/
theorem valid (p : Policy) (m : Mode) : Valid p code destroy opaquePreds spec m := by
  cases m with
  | ox =>
    apply ox_iff.mpr
    intro θ h o z _ hp run
    obtain rfl := (pre θ h).mp hp
    obtain ⟨rfl, rfl⟩ := body.mp run
    exact .inr ⟨rfl, diagnostic, rfl, (post ..).mpr ⟨rfl, rfl, rfl⟩⟩
  | ux =>
    apply ux_iff.mpr
    intro θ o v k _ hp
    obtain ⟨rfl, rfl, rfl⟩ := (post ..).mp hp
    refine ⟨live, _, ?_, (pre ..).mpr rfl, body.mpr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    intro x hx
    cases hx

/-- A nonempty finite mixed environment, with actual implementations. -/
theorem environment (p : Policy) : Environment p code opaquePreds specifications := by
  constructor
  · refine ⟨["destroy"], ?_⟩
    intro name g h
    unfold code at h
    split at h
    · cases h
      simp_all [Impl.wellScoped, destroy, Cmd.pv, Atom.pv, Expr.pv]
    · contradiction
  · intro name m q h
    unfold specifications at h
    split at h
    · rename_i eq
      subst name
      obtain rfl := List.mem_singleton.mp h
      refine ⟨destroy, rfl, rfl, .nil, ?_, valid p m⟩
      constructor
      · intro h; cases h
      · intro o done
        rcases done with rfl | rfl <;>
          simp [spec, Planner.Atom.simple, Planner.term, Planner.Expr.vars, negative, pureA]
    · cases h

/-- An engine using these contexts. The choice of symbolic operations is immaterial. -/
def setup (ops : Ops) : Full.Engine := (code, specifications, opaquePreds, ops)

/-- For this call A.2's printed failure propagation always restores the live heap. -/
theorem printed {u : Store} {o : Outcome} {z : State} :
    Run .printed code (.call "x" "destroy" []) ⟨u, live⟩ o z ↔
      o = .err ∧ z = ⟨install "x" .err diagnostic u, live⟩ := by
  have init : enter code "destroy" [] ⟨u, live⟩ = .ok (destroy, ⟨fun _ => none, live⟩) := rfl
  have out : leave .printed "x" destroy ⟨u, live⟩ .err
      (put ⟨fun _ => none, dead⟩ "err" diagnostic) =
        (.err, ⟨install "x" .err diagnostic u, live⟩) := by
    change (Outcome.err, State.mk _ _) = _
    congr 2
    funext x
    by_cases hx : x = "err" <;> simp [hx, install, put]
  constructor
  · intro run
    cases run with
    | badCall err => rw [init] at err; contradiction
    | call he step hl =>
      rw [init] at he
      cases he
      obtain ⟨rfl, rfl⟩ := body.mp step
      rw [out] at hl
      cases hl
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .call init (body.mpr ⟨rfl, rfl⟩) out

private theorem distinct : live ≠ dead := by
  intro eq
  have h := congrFun eq 0
  contradiction

/-- D.1 body validity does not imply either framed call premise under the
printed A.2 convention. The repaired policy gives both premises. -/
theorem gap (ops : Ops) :
    Environment .printed code opaquePreds specifications ∧
    (∀ m, ¬Full.Printed.Valid (setup ops) m) ∧
    (∀ m, Full.Valid (setup ops) m) := by
  refine ⟨environment _, ?_, engine (environment _)⟩
  intro m validCall
  let θ : Logic := fun _ => none
  let u : Store := fun _ => none
  have params : spec.params θ u := by intro a h; cases h
  have mem : spec ∈ specifications "destroy" m := List.mem_cons_self
  have assumed := validCall "destroy" spec mem "x"
  cases m with
  | ox =>
    have run := (printed (u := u)).mpr ⟨rfl, rfl⟩
    obtain ⟨_, v, k, _, split, hp⟩ := assumed θ u live empty live _ _ params
      ((pre ..).mpr rfl) (right_unit live) run
    exact distinct (split.symm.drop.trans ((post ..).mp hp).2.2)
  | ux =>
    obtain ⟨h, a, hp, split, run⟩ := assumed θ u .err diagnostic dead empty dead params
      (.inr rfl) ((post ..).mpr ⟨rfl, rfl, rfl⟩) (left_unit dead)
    have eq := split.symm.drop.trans ((pre ..).mp hp)
    subst a
    exact distinct (congrArg State.heap (printed.mp run).2).symm

end Mixed.Example
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
