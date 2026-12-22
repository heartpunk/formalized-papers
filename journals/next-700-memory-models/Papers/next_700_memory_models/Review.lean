module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Obligations

public section

namespace Papers.next_700_memory_models.Supported

open Linear

/-- The review's simplification of the checked contract. -/
@[expose] def weak : Spec := {loadSpec with post := fun _ _ _ _ => .top}

/-- Semantic validity alone accepts spatial truth regardless of the returned heap. -/
theorem weak_valid : ValidSpecAt .artifact model program load weak := by
  refine ⟨rfl, ?_⟩
  intro θ i z vs len ev
  refine ⟨?_, fun bad => (bad rfl).elim⟩
  intro _ a k q b pre run
  obtain ⟨ok, v, e, _⟩ := ((verified_load program).2 θ i z vs len ev).1
    (by decide) a k q b pre run
  exact ⟨ok, v, e, fun _ _ => trivial⟩

/-- This context passes the old test, but the artifact prohibits A_Always. -/
theorem rejected :
    ValidAt .artifact model program (base.insert "load" weak) ∧
    ¬ Installed model program (base.insert "load" weak) := by
  constructor
  · refine ⟨valid.1.1, ?_, valid.1.2.2⟩
    intro n S h
    by_cases e : n = "load"
    · subst n
      simp [Context.insert, base] at h
      subst S
      exact ⟨load, rfl, weak_valid⟩
    · simp [Context.insert, base, e] at h
  · intro h
    have bad := h.2 "load" weak (by simp [Context.insert]) [] .empty .ok (.var "new") (.inl rfl)
    cases bad

private theorem applicable (o : Oracle) :
    Applicable (base.insert "load" weak) .ox o "load" weak := by
  exact ⟨by simp [choose, Context.insert, base, Nat.mod_one], .inl rfl⟩

/-- The weakened spec still admits and consumes the precondition. There is no
modeled symbolic result although the same concrete call succeeds. -/
theorem top_stuck (o : Oracle) :
    Run .artifact model program [("y", .null)] allocated (.call "y" "load" []) .ok
      [("y", .nat 7), ("y", .null)] allocated ∧
    ∀ k p u, Steps .artifact model (base.insert "load" weak) .ox o caller
      (.call "y" "load" []) k p u → ¬ SAT model u := by
  refine ⟨(call (fun _ => none) [("y", .null)] rfl o).1, ?_⟩
  intro k p u step sat
  have uniq : ∀ S, Applicable (base.insert "load" weak) .ox o "load" S → S = weak :=
    fun _ h => Option.some.inj (h.1.symm.trans (applicable o).1)
  cases step with
  | call app _ _ _ _ made =>
    cases uniq _ app
    cases made
  | callAbort no => exact no ⟨_, applicable o⟩
  | callArity app bad =>
    cases uniq _ app
    exact bad rfl
  | callEval =>
    obtain ⟨_, _, _, r⟩ := sat
    cases invalid_iff.mp (satPC_cons.mp r.2.1).1
  | callFail app _ fail =>
    cases uniq _ app
    exact (consume_load (t := check caller (defined [])) (shift o) rfl rfl).1 _ _ _ fail sat

/-- The stuck call is in scope even under the domain and path-support tests. -/
theorem call_entry (θ : Env) :
    Models model θ [("y", .null)] allocated caller ∧ StateWF model caller ∧
    Init caller (.call "y" "load" []) ∧ Clean caller ∧
    "err" ∉ (Cmd.call "y" "load" []).pv := by
  have wf : StateWF model caller := by
    intro x h
    have empty : support model caller = [] := by decide
    rw [empty] at h; cases h
  refine ⟨state ?_ (by simp [caller, SatPC]) ?_ rfl, wf, ?_, rfl, by decide⟩
  · exact assign_model (s := []) (a := []) (e := .lit .null) (by simp [Realizes]) rfl
  · exact ⟨0, some (.nat 7), FMap.empty, rfl, .live rfl, model.comm (model.unit _), rfl⟩
  · intro x h
    simp [Cmd.pv] at h
    subst x; exact ⟨_, rfl⟩

/-- The old relation has no fold step in EX, even on a modeled empty entry. -/
theorem ex_gap (o : Oracle) :
    Models model (fun _ => none) [] model.emp ⟨[], [], [], []⟩ ∧
    Eval model program [] model.emp (.fold "p" []) .ok [] model.emp ∧
    ∀ k p u, ¬ Execute model contracts .ex o ⟨[], [], [], []⟩ (.fold "p" []) k p u := by
  refine ⟨state (by simp [Realizes]) (by simp [SatPC]) rfl rfl, .localStep .fold, ?_⟩
  intro k p u h
  cases h <;> contradiction

/-- In either non-OX mode both predicate commands have a satisfiable abort
whenever the incoming state is satisfiable. In particular OX safety in EX fails. -/
theorem predicate_aborts {t : Sym Symbolic} {m : Mode}
    (Γ : Context) (o : Oracle) (n : String) (es : List Expr) (bad : m ≠ .ox) (sat : SAT model t) :
    (∃ u, Steps .artifact model Γ m o t (.fold n es) .abort o u ∧ SAT model u) ∧
    (∃ u, Steps .artifact model Γ m o t (.unfold n es) .abort o u ∧ SAT model u) := by
  obtain ⟨θ, s, a, h⟩ := sat
  have writes : ∀ v : Val, SAT model (update t "err" (.lit v)) :=
    fun v => ⟨θ, fault s v, a, assign_model h.1 (e := .lit v) rfl,
      satPC_cons.mpr ⟨defined_iff.mpr (old_one h.1), h.2.1⟩, h.2.2⟩
  exact ⟨⟨_, .foldMode rfl bad, writes _⟩, ⟨_, .unfoldMode rfl bad, writes _⟩⟩

end Papers.next_700_memory_models.Supported
