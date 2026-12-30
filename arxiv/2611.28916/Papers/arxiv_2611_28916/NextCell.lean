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

public import Papers.arxiv_2611_28916.Plan

public section

namespace Papers.arxiv_2611_28916.Check.NextCell

open Enc Front Fresh

/-! ## A generated logical function used as the address in a matching plan

Choose the allocator path where the fresh address is next(i). Both the
matching condition and the reproduced heap refer to the emitted definition.
This is a new example, not a claim of completeness for the allocator.
-/

/-- One logical function. The initial call field is replaced by source evaluation. -/
@[expose] def decl : Decl :=
  { language with func := fun name => if name = "next" then some ([.nat], .nat) else none }

/-- Source syntax compiled for both evaluation and equation generation. -/
@[expose] def defs : String → SMT.Definition :=
  fun _ => ⟨["x"], .lit (.bool true), .bin .add (.var "x") (.lit (.nat 1))⟩

/-- The only function the source compiler installs. -/
@[expose] noncomputable def successor := Source.function decl (defs "next") [.nat] .nat

theorem only {f impl} (h : Source.source decl defs f = some impl) :
    f = "next" ∧ impl = successor := by
  by_cases eq : f = "next"
  · subst f
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [Source.source, decl, eq] at h

theorem arity : Source.Arity decl defs := by
  intro f ts t h
  unfold decl at h
  simp only at h
  split at h
  · cases h; rfl
  · contradiction

theorem wf : Data.WellFormed (Source.source decl defs) := by
  constructor
  · intro d; simp [decl, language]
  · intro _ _ _ h; contradiction
  · intro _ _ h
    rw [(only h).2]
    change ["x"].Nodup
    simp
  · intro f
    by_cases eq : f = "next"
    · subst f; rfl
    · simp [Source.source, decl, eq]
  · intro _ _ h
    rw [(only h).2]
    refine ⟨trivial, ?_⟩
    change ∀ t ∈ [Ty.nat], Wf decl t
    simp [Wf]

private theorem actual (n : Nat) :
    successor.actual [⟨.nat n, .dyn .nat⟩] =
      .done (some ⟨.nat (n + 1), .dyn .nat⟩) := by
  have one : HasType decl (.nat 1) .dyn := .dyn .nat
  have plus : HasType decl (.nat (n + 1)) .dyn := .dyn .nat
  change Source.compile decl _ (.bin .add (.var "x") (.lit (.nat 1))) (Source.finish decl) = _
  simp only [Source.compile, ite_eq_left one]
  change Source.finish decl (some (.nat (n + 1))) = _
  simp [Source.finish, Data.checked, plus]

theorem valid : Data.Valid (Source.source decl defs) := by
  intro f impl h xs args
  rw [(only h).2] at args ⊢
  change Args decl _ [.nat] at args
  refine ⟨?_, ?_⟩
  · change ∃ r, Data.Eval _ (Source.compile decl _ (.lit (.bool true))
      (Source.finish decl)) r
    rw [Source.compile]
    exact ⟨_, .done⟩
  · intro _
    cases xs with
    | nil => cases args
    | cons x xs =>
      cases args with
      | cons hx tail =>
        cases xs with
        | cons => cases tail
        | nil =>
          obtain ⟨x, h⟩ := x
          change HasType decl x .nat at hx
          cases hx with
          | @nat n =>
            rw [actual]
            exact ⟨_, .done, .nat⟩

/-- The backend is induced by the checked program, including the arithmetic call. -/
@[expose] noncomputable def lang := Data.backend valid

theorem typed : SMT.ConsistentDefinitions lang defs := by
  intro f ts t h
  change (if f = "next" then some ([Ty.nat], Ty.nat) else none) = some (ts, t) at h
  split at h
  next eq =>
    cases h
    refine ⟨.lit .bool (by intro h; cases h), ?_⟩
    exact .bin trivial trivial (.known (t := .nat) (u := .nat) rfl trivial (.inl rfl))
      (.lit .nat (by intro h; cases h)) (.inl rfl) (.inl rfl)
  next => contradiction

theorem next_call (n : Nat) : lang.call "next" [.nat n] = some (.nat (n + 1)) := by
  have h := Source.denotes valid arity "next" [.nat] .nat rfl [.nat n] (.cons .nat .nil)
  have pos : HasType lang (.bool true) .dyn := .dyn .bool
  have one : HasType lang (.nat 1) .dyn := .dyn .nat
  have ok : (lang.call "next" [.nat n]).isSome = true :=
    h.1.mp (by change eval lang _ (.lit (.bool true)) = _; rw [Enc.eval, ite_eq_left pos])
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.mp ok
  have body := h.2 v e
  change Enc.eval lang _ (.bin .add (.var "x") (.lit (.nat 1))) = some v at body
  rw [Enc.eval, Enc.eval, Enc.eval, ite_eq_left one] at body
  exact e.trans body.symm

/-- A symbolic application, not a precomputed numeral. -/
@[expose] def address : Expr := .app "next" [.var "i"]

/-- The points-to item consumes the allocator's null-initialized cell. -/
@[expose] def need : Cells := [(address, .lit .null)]

/-- The exact guard computed by the matching plan. -/
@[expose] def condition : Expr :=
  .bin .and (.bin .eq address (.var "p"))
    (.bin .and (.bin .eq (.lit .null) (.lit .null)) (.lit (.bool true)))

/-- The result of consuming the single resource by assumption. -/
@[expose] def frame := Plan.assumePure condition { uxAfter with mem := [] }

/-- Re-produce the resource at the computed address, retaining the equalities. -/
@[expose] def restored := Plan.put need frame

theorem matched : Plan.takeUX need uxAfter = some frame := rfl

theorem covered : Front.Entails (Plan.pathOf lang restored) path :=
  fun θ t h => ux_view θ t (Plan.restore matched θ t h)

theorem address_eval {θ : Env} {n : Nat} (hi : θ "i" = some (.nat n)) :
    Enc.eval lang θ address = some (.nat (n + 1)) := by
  have args : Args lang [.nat n] [.nat] := .cons .nat .nil
  have declared : lang.func "next" = some ([.nat], .nat) := rfl
  simp [address, Enc.eval, declared, hi, args, next_call]

/-- A model of the re-produced heap can only select the successor address. -/
theorem selected {θ : Env} {t} (model : Plan.pathOf lang restored θ t) :
    ∃ n, θ "i" = some (.nat n) ∧ t = output n (n + 1) := by
  obtain ⟨n, ptr, hi, rfl⟩ := Fresh.path_iff.mp (covered _ _ model)
  have h := Replay.cells_read (Plan.path_iff.mp model).2.2.2.2
  have hn : HasType lang .null .dyn := .dyn .null
  change Replay.cells (rowsAt lang θ [(address, .lit .null)]) = some [(ptr, .null)] at h
  simp only [rowsAt, List.map, address_eval hi, Enc.eval, ite_eq_left hn] at h
  have eq : n + 1 = ptr := by
    change some [(n + 1, V.null)] = some [(ptr, .null)] at h
    simpa using h
  exact ⟨n, hi, eq ▸ rfl⟩

private theorem guard_true {θ : Env} {n : Nat} (hi : θ "i" = some (.nat n))
    (hp : θ "p" = some (.nat (n + 1))) : Holds lang θ condition := by
  have hn : HasType lang .null .dyn := .dyn .null
  have ht : HasType lang (.bool true) .dyn := .dyn .bool
  refine conjunction.mpr ⟨?_, conjunction.mpr ⟨?_, ?_⟩⟩
  · unfold Holds
    rw [Enc.eval, address_eval hi, Enc.eval, hp]
    simp [Binary.eval]
  · simp [Holds, Enc.eval, hn, Binary.eval]
  · simp [Holds, Enc.eval, ht]

/-- Every input has a matching state, even though a different fresh address
could have been chosen by the same allocator. -/
theorem inhabited (n : Nat) :
    Plan.pathOf lang restored (extendInput n (n + 1)) (output n (n + 1)) := by
  have hi : extendInput n (n + 1) "i" = some (.nat n) := rfl
  have hp : extendInput n (n + 1) "p" = some (.nat (n + 1)) := rfl
  refine Plan.path_iff.mpr ⟨?_, fun _ _ h => by contradiction, ?_, ?_, ?_⟩
  · intro x v hv
    unfold extendInput at hv
    split at hv
    · cases hv; exact .dyn .nat
    · split at hv
      · cases hv; exact .dyn .nat
      · contradiction
  · refine conjunction.mpr ⟨guard_true hi hp, conjunction.mpr ⟨?_, ?_⟩⟩
    · exact membership.mpr ⟨_, by rw [Enc.eval]; exact hi, .nat⟩
    · exact membership.mpr ⟨_, by rw [Enc.eval]; exact hp, .nat⟩
  · change StoreAt lang (storeValues lang _ after.store) _
    simp only [after, storeValues, List.map, Enc.eval]
    exact .add (.add .empty (.dyn .nat)) (.dyn .nat)
  · have hn : HasType lang .null .dyn := .dyn .null
    change Represents lang (rowsAt lang _ [(address, .lit .null)]) _
    simp only [rowsAt, List.map, address_eval hi, Enc.eval, ite_eq_left hn]
    exact .add .empty (by simp) (.dyn .null)

private theorem both {x y} (a : Typed lang restored.types x .bool)
    (b : Typed lang restored.types y .bool) :
    Typed lang restored.types (.bin .and x y) .bool :=
  .bin trivial trivial a b (.inl rfl) (.inl rfl)

private theorem yes : Typed lang restored.types (.lit (.bool true)) .bool :=
  .lit .bool (by intro h; cases h)

private theorem null_typed : Typed lang restored.types (.lit .null) .null :=
  .lit .null (by intro h; cases h)

private theorem var_nat (x : String) : Typed lang restored.types (.var x) .nat :=
  .unknown rfl trivial

theorem address_typed : Typed lang restored.types address .nat := by
  exact .app [(.var "i", .nat, .nat)] rfl
    (by intro a ha; cases List.mem_singleton.mp ha; exact var_nat _)
    (by intro a ha; cases List.mem_singleton.mp ha; exact .inl rfl)

theorem condition_typed : Typed lang restored.types condition .bool := by
  have eq {x y t} (a : Typed lang restored.types x t) (b : Typed lang restored.types y t) :
      Typed lang restored.types (.bin .eq x y) .bool :=
    .bin trivial trivial a b (.inr (.inl rfl)) (.inr (.inl rfl))
  exact both (eq address_typed (var_nat "p")) (both (eq null_typed null_typed) yes)

theorem formula_typed : Typed lang restored.types (formula (linear lang) restored) .bool := by
  have var (x : String) (t : Ty) : Typed lang restored.types (.test (.var x) t) .bool :=
    .test (var_nat _)
  exact both (both condition_typed (both (var "i" .nat) (var "p" .nat)))
    (both (both (var "p" .dyn) (both (var "i" .dyn) yes))
      (both (.test address_typed) (both (.test null_typed) (both yes yes))))

theorem positive (n : Nat) :
    Holds lang (extendInput n (n + 1)) (formula (linear lang) restored) := by
  obtain ⟨_, _, pc, store, heap⟩ := Plan.path_iff.mp (inhabited n)
  exact conjunction.mpr ⟨pc, conjunction.mpr ⟨(storePC_iff _).mpr ⟨_, store⟩,
    (heapPC_iff _).mpr ⟨_, heap⟩⟩⟩

variable {R : Type}

/-- This query actually reaches the generated-equation oracle and returns SAT. -/
theorem sat (B : SMT.Reals R) :
    stateSat (checkSat lang (solver B lang defs)) (linear lang) .ux restored = .sat := by
  rw [show checkSat lang (solver B lang defs) = test lang from same_check B valid wf arity typed]
  obtain ⟨hl, ht, _⟩ := inhabited 0
  exact (oracle_iff (Data.good valid wf) formula_typed).mpr ⟨_, hl, ht, positive 0⟩

/-- Run the allocator at the computed address in every model. Conversely
the same generated packet has a solution for every natural-number input. -/
theorem generated (B : SMT.Reals R) :
    let impl : Impl Env Raw :=
      fun name => if name = "make" then some (.prim Limits.newCell) else none
    ∃ q, translate lang restored.types (formula (linear lang) restored) = some q ∧
      q.sorted lang ∧ solver B lang defs q = .sat ∧
      (∀ n : Nat, ∃ A gs, Replay.Solution B lang defs q A gs ∧
        Replay.read (Replay.target B lang q gs) "i" = some (.nat n)) ∧
      ∀ A gs, Replay.Solution B lang defs q A gs →
        let θ := Replay.read (Replay.target B lang q gs)
        ∃ n, θ "i" = some (.nat n) ∧
          Replay.materialize lang θ restored = some (output n (n + 1)) ∧
          Run impl none (input n) (client (exactGuard Env Raw)) .ok (output n (n + 1)) := by
  intro impl
  obtain ⟨_, _, q, sent, sorted, pos, _, execute⟩ := Replay.checked valid wf arity typed
    (oracle_compliant _ _) (ux_valid (γ := impl) rfl) (fun _ h => h.elim)
    (ux_step (exactGuard Env Raw)) covered (sat B)
  refine ⟨q, sent, sorted, pos, ?_, ?_⟩
  · intro n
    obtain ⟨hl, ht, _⟩ := inhabited n
    obtain ⟨A, gs, sol, same⟩ := Replay.realize B valid wf arity typed sent ht hl (positive n)
    have declared : Declared restored.types (fv (formula (linear lang) restored)) "i" :=
      .inl (by simp [formula, fv, restored, Plan.put, frame, Plan.assumePure, condition, address])
    refine ⟨A, gs, sol, ?_⟩
    exact (congrFun same "i").trans (ite_eq_left declared)
  · intro A gs sol
    obtain ⟨s, t, result, initial, model, _, run⟩ := execute A gs sol
    obtain ⟨n, hi, rfl⟩ := selected model
    obtain ⟨m, hm, rfl⟩ := entry_iff.mp initial
    cases hi.symm.trans hm
    exact ⟨n, hi, result, run⟩

/-- A separate path selected by arithmetic on the program values. Its path
condition does not contain the logical function or the matching plan. -/
@[expose] def constrained : Plan.View :=
  Plan.assumePure (.bin .eq (.var "p") (.bin .add (.var "i") (.lit (.nat 1)))) uxAfter

theorem pc_typed : Typed lang constrained.types constrained.pc .bool := by
  have plus : Typed lang restored.types (.bin .add (.var "i") (.lit (.nat 1))) .nat :=
    .bin trivial trivial (var_nat _) (.lit .nat (by intro h; cases h)) (.inl rfl) (.inl rfl)
  exact both (.bin trivial trivial (var_nat _) plus (.inr (.inl rfl)) (.inr (.inl rfl)))
    (both (.test (var_nat _)) (.test (var_nat _)))

theorem pc_implies {θ} (h : Holds lang θ constrained.pc) : Holds lang θ condition := by
  obtain ⟨eq, pc⟩ := conjunction.mp h
  obtain ⟨v, hv, hv'⟩ := membership.mp (conjunction.mp pc).1
  cases hv' with
  | @nat n =>
    change Enc.eval lang θ (.var "i") = some (.nat n) at hv
    rw [Enc.eval] at hv
    have e := Plan.equal_values eq
    have one : HasType lang (.nat 1) .dyn := .dyn .nat
    rw [Enc.eval, Enc.eval, Enc.eval, Enc.eval, hv, ite_eq_left one] at e
    exact guard_true hv e

/-- Counterexample checks for the OX plan both issue sorted packets. -/
@[expose] def refuted (B : SMT.Reals R) (e : Expr) : Prop :=
  let query := Expr.bin .and constrained.pc (.un .neg e)
  ∃ q, translate lang constrained.types query = some q ∧ q.sorted lang ∧
    ¬ Reject lang constrained.types query ∧ solver B lang defs q = .unsat ∧
    checkSat lang (solver B lang defs) constrained.types query = .unsat

private theorem issue (B : SMT.Reals R) {e} (ty : Typed lang constrained.types e .bool)
    (imp : ∀ θ, Holds lang θ constrained.pc → Holds lang θ e) : refuted B e := by
  let query := Expr.bin .and constrained.pc (.un .neg e)
  have good := Data.good valid wf
  have ty' : Typed lang constrained.types query .bool :=
    both pc_typed (.un trivial ty (.inl rfl))
  have bad : ¬ Sat lang constrained.types query := by
    rintro ⟨θ, _, _, h⟩
    obtain ⟨pc, neq⟩ := conjunction.mp h
    cases (imp θ pc).symm.trans (negation.mp neq)
  obtain ⟨p, hp⟩ := Enc.total ty'
  have no := mt (Source.query_iff (B := B) valid wf arity typed hp).mpr bad
  have ctx : ContextWF lang constrained.types := fun _ _ h => by contradiction
  let q : Query := ⟨constrained.types, fv query, p⟩
  have sent : translate lang constrained.types query = some q := by simp [translate, hp, q]
  have unsat : solver B lang defs q = .unsat := by
    unfold solver oracle
    exact ite_eq_right no
  have ok : ¬ Reject lang constrained.types query :=
    fun h => h.elim (fun ill => Fresh.not_ill ill) (fun badCtx => badCtx ctx)
  refine ⟨q, sent, ⟨ctx, sorted_as good ctx (by trivial : Wf lang .bool) hp⟩, ok, unsat, ?_⟩
  change checkSat _ _ _ query = _
  simpa only [checkSat, decideQuery, ite_eq_right ok, sent] using unsat

/-- Matching this single cell using implication consumes the entire heap.
Both entailment queries evaluate the declared logical function. -/
theorem closed (B : SMT.Reals R) (guard : Guard Env Raw) :
    refuted B (.test condition .bool) ∧ refuted B condition ∧
    Plan.takeOX (checkSat lang (solver B lang defs)) need constrained =
      some { constrained with mem := [] } ∧
    Discharged resources guard (Plan.pathOf lang constrained) (Plan.chunk lang need) := by
  have first := issue B (.test condition_typed) (fun _ h =>
    membership.mpr ⟨_, pc_implies h, .bool⟩)
  have second := issue B condition_typed (fun _ h => pc_implies h)
  refine ⟨first, second, ?_⟩
  obtain ⟨_, _, _, _, _, ht⟩ := first
  obtain ⟨_, _, _, _, _, hv⟩ := second
  have step : Plan.takeOX (checkSat lang (solver B lang defs)) need constrained =
      some { constrained with mem := [] } := by
    have plan : Plan.compile need constrained.mem = some (condition, []) := rfl
    simp only [Plan.takeOX, plan, Option.bind_some]
    exact ite_eq_left (And.intro ht hv)
  have ok : Reliable lang (checkSat lang (solver B lang defs)) :=
    with_equations (Data.good valid wf) (Source.denotes valid arity) typed
      (Source.wellFounded valid arity) (oracle_compliant _ _)
  exact ⟨step, Plan.discharge ok step rfl guard⟩

/-- The OX proof applies to a reachable path for each input. -/
theorem reachable (n : Nat) :
    Plan.pathOf lang constrained (extendInput n (n + 1)) (output n (n + 1)) ∧
      Run (fun name => if name = "make" then some (.prim Limits.newCell) else none)
        none (input n) (client (exactGuard Env Raw)) .ok (output n (n + 1)) := by
  have h := inhabited n
  constructor
  · apply Plan.pure_iff.mpr
    refine ⟨?_, Plan.restore matched _ _ h⟩
    have one : HasType lang (.nat 1) .dyn := .dyn .nat
    have hi : extendInput n (n + 1) "i" = some (.nat n) := rfl
    have hp : extendInput n (n + 1) "p" = some (.nat (n + 1)) := rfl
    simp [Holds, Enc.eval, hi, hp, one, Binary.eval]
  · let impl : Impl Env Raw :=
      fun name => if name = "make" then some (.prim Limits.newCell) else none
    obtain ⟨s, pre, run⟩ := UX.sound (ux_valid (γ := impl) rfl) (fun _ h => h.elim)
      (ux_step (exactGuard Env Raw)) (covered _ _ h)
    obtain ⟨m, hm, rfl⟩ := entry_iff.mp pre
    change some (V.nat n) = some (.nat m) at hm
    cases hm
    exact run

/-- The unrestricted allocator may choose zero for input zero. No reliable
implication checker can match the successor cell on the original path. -/
theorem no_unconditional_match {check : Checker} (ok : Reliable lang check) :
    Plan.takeOX check need uxAfter = none := by
  have model : Plan.pathOf lang uxAfter (extendInput 0 0) (output 0 0) := by
    refine Plan.path_iff.mpr ⟨?_, fun _ _ h => by contradiction, ?_, ?_, ?_⟩
    · intro x v hv
      unfold extendInput at hv
      split at hv
      · cases hv; exact .dyn .nat
      · split at hv
        · cases hv; exact .dyn .nat
        · contradiction
    · apply conjunction.mpr
      exact ⟨membership.mpr ⟨.nat 0, by rw [Enc.eval]; rfl, .nat⟩,
        membership.mpr ⟨.nat 0, by rw [Enc.eval]; rfl, .nat⟩⟩
    · simp only [uxAfter, after, storeValues, List.map, Enc.eval]
      exact .add (.add .empty (.dyn .nat)) (.dyn .nat)
    · have hn : HasType lang .null .dyn := .dyn .null
      simp only [uxAfter, after, rowsAt, List.map, Enc.eval, ite_eq_left hn]
      exact .add .empty (by simp) (.dyn .null)
  cases h : Plan.takeOX check need uxAfter with
  | none => rfl
  | some out =>
    obtain ⟨x, f, j, hx⟩ := Plan.available ok h _ _ model
    have hi : extendInput 0 0 "i" = some (.nat 0) := rfl
    have hn : HasType lang .null .dyn := .dyn .null
    have actual := Replay.cells_read hx
    simp only [need, rowsAt, List.map, address_eval hi, Enc.eval, ite_eq_left hn] at actual
    have eq : [(1, V.null)] = x.2 := Option.some.inj actual
    have heap := j.2.2.1
    rw [← eq] at heap
    cases heap

end Papers.arxiv_2611_28916.Check.NextCell
