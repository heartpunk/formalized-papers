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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.Fresh

public section

namespace Papers.arxiv_2611_28916.Check.Fresh
open Enc Limits

variable {D : Decl}

/-- The existing semantic solver, applied to the actual output of translate. -/
@[expose] noncomputable def test (D : Decl) := checkSat D (oracle (Query.sat D))

theorem sound (hd : Good D) : Reliable D (test D) :=
  reliable hd (oracle_compliant _ _)

private theorem unsat (hd : Good D) {T e} (typed : Typed D T e .bool)
    (no : ¬ Sat D T e) : test D T e = .unsat := by
  obtain ⟨p, hp⟩ := Enc.total typed
  have bad := mt (encoded_iff (encoding hd) hp).mpr no
  unfold test checkSat decideQuery
  split
  · rfl
  · simp [translate, hp, oracle, bad]

private theorem not_ill {T op e f t} (h : Ill D T (.bin op e f) t) : False := by
  generalize he : Expr.bin op e f = b at h
  induction h <;> first | contradiction | exact ‹_ → False› he

/-- Both counterexample formulas go through translation and reach a solver query. -/
theorem reaches {x} (tx : Typed D after.types x .bool) :
    ¬ Reject D after.types (.bin .and after.pc (.un .neg x)) ∧
    ∃ q, translate D after.types (.bin .and after.pc (.un .neg x)) = some q := by
  constructor
  · rintro (h | h)
    · exact not_ill h
    · exact h (fun _ _ e => by contradiction)
  · have a : Typed D after.types after.pc .bool :=
      .test (.unknown (t := .nat) rfl trivial)
    have h : Typed D after.types (.bin .and after.pc (.un .neg x)) .bool :=
      .bin trivial trivial a (.un trivial tx (.inl rfl)) (.inl rfl) (.inl rfl)
    obtain ⟨_, hp⟩ := Enc.total h
    exact ⟨_, by unfold translate; rw [hp]; rfl⟩

private theorem prove_test (hd : Good D) {x} (tx : Typed D after.types x .bool)
    (yes : ∀ θ, Holds D θ after.pc → Holds D θ x) :
    test D after.types (.bin .and after.pc (.un .neg x)) = .unsat := by
  have a : Typed D after.types after.pc .bool :=
    .test (.unknown (t := .nat) rfl trivial)
  have t : Typed D after.types (.bin .and after.pc (.un .neg x)) .bool :=
    .bin trivial trivial a (.un trivial tx (.inl rfl)) (.inl rfl) (.inl rfl)
  apply unsat hd t
  rintro ⟨θ, _, _, h⟩
  obtain ⟨pc, hn⟩ := conjunction.mp h
  cases (yes θ pc).symm.trans (negation.mp hn)

/-- The path condition implies a defined return, even without implicit heap facts. -/
theorem queries (hd : Good D) : entails (test D) after (.test (.var "p") .dyn) := by
  have tx : Typed D after.types (.test (.var "p") .dyn) .bool :=
    .test (.unknown (t := .nat) rfl trivial)
  have yes : ∀ θ, Holds D θ after.pc → Holds D θ (.test (.var "p") .dyn) := by
    intro θ h
    obtain ⟨v, e, hv⟩ := membership.mp h
    exact membership.mpr ⟨v, e, .dyn hv⟩
  exact ⟨prove_test hd (.test tx) (fun θ h => membership.mpr ⟨_, yes θ h, .bool⟩),
    prove_test hd tx yes⟩

theorem retained (hd : Good D) {u} (keep : (guard (sound hd)).keep u) : Front.Sat u := by
  apply Classical.byContradiction
  intro empty
  let s : State Cells Empty := ⟨[], by decide, [], [], .lit (.bool false), fun _ => none⟩
  apply (keep s (fun θ b h => (empty ⟨θ, b, h⟩).elim)).1
  apply unsat hd (.lit .bool (by intro h; cases h))
  rintro ⟨θ, _, _, h⟩
  have ht : HasType D (.bool false) .dyn := .dyn .bool
  simp [Holds, eval, ht] at h

theorem discharge (g : Front.Guard Env Raw) :
    Front.Discharged resources g path (spec.post .ok) := by
  constructor
  · intro θ b h
    obtain ⟨n, p, _, rfl⟩ := path_iff.mp h
    obtain ⟨f, _, j⟩ := resources.intro (output n p)
    exact ⟨_, f, j, rfl, .nat p, rfl, rfl, p, rfl, rfl⟩
  · rintro _ θ f ⟨s, b, h, ⟨_, _, eq, _⟩, _, _, _, _, p0, _, cell⟩
    obtain ⟨n, p, _, rfl⟩ := path_iff.mp h
    have len := congrArg List.length eq
    change f.2 = []
    change b.2 = [(p0, V.null)] at cell
    simp [output, cell] at len
    exact len

/-- Return evaluation is syntax-directed lookup in the constructed output store. -/
@[expose] def returns : Returns Heap := fun _ x => after.store.lookup "r" = some x

theorem checked (hd : Good D) :
    Front.Verified engine (guard (sound hd)) spec (.prim newCell) (fun b => sig.ret b.1) := by
  apply verified (src := before) (returns := returns)
  intro k flag u run keep
  obtain ⟨θ, b, h⟩ := retained hd keep
  cases run with
  | miss => exact h.2.elim
  | prim _ =>
    obtain ⟨_, _, _, rfl, _⟩ := h
    refine ⟨rfl, ⟨.var "p", rfl⟩, ?_⟩
    intro y hy
    have eq : Expr.var "p" = y := Option.some.inj hy
    subst y
    exact ⟨⟨after, present D, queries hd⟩, discharge _⟩

/-- Actual recursive verification followed by projection away from the two locals. -/
theorem external (hd : Good D) {γ : Front.Impl Env Raw} {sigs : String → Option (Signature Heap)}
    (body : γ "make" = some (.prim newCell)) (decl : sigs "make" = some sig) :
    External γ sigs "make" contract true := by
  have valid := Front.recursive_verification (Γ := fun _ => False) (γ := γ)
    (fun _ h => h.elim) body (e := engine) (f := spec) rfl
    (fun _ h => False.elim h) (checked hd)
  exact success_external valid (Or.inr rfl) decl (by decide) rfl

theorem two_results (hd : Good D) (n : Nat) :
    let θ := extendInput n 37
    path θ (output n 0) ∧ path θ (output n 1) ∧
      stateSat (test D) (linear D) .ox after ≠ .unsat ∧
      entails (test D) after (.test (.var "p") .dyn) := by
  have h : path (extendInput n 37) (output n 0) := path_iff.mpr ⟨n, 0, rfl, rfl⟩
  exact ⟨h, path_iff.mpr ⟨n, 1, rfl, rfl⟩,
    (present D).queries (sound hd) ((guard (sound hd)).sound h), queries hd⟩

end Papers.arxiv_2611_28916.Check.Fresh
