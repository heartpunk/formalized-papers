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

public import Papers.next_700_memory_models.Linear
public import Papers.next_700_memory_models.Verification

public section

namespace Papers.next_700_memory_models.Obstructions

open Linear

/-- Review witness, PR 12. -/
@[expose] def cmd : Cmd := .action ["x"] "lookup" [.lit (.nat 0)]

/-- With the repeated-vector rule, a missing lookup has no concrete run at all. -/
theorem no_miss {γ : Impl} {s s' : Store Val} {a b : Heap} {xs es} :
    ¬ Eval lookupModel γ s a (.action xs "lookup" es) .miss s' b := by
  intro h
  cases h with
  | localStep r => cases r
  | nonOk _ step _ eq =>
    have e := eq rfl
    cases e
    cases step

theorem no_err {γ : Impl} {s s' : Store Val} {a b : Heap} :
    ¬ Eval lookupModel γ s a cmd .err s' b := by
  intro h
  cases h with
  | localStep r =>
    cases r with
    | evalErr bad => simp [vals, Expr.eval] at bad
  | length _ step len => cases step; exact len rfl
  | nonOk _ step _ eq =>
    have e := eq rfl
    cases e
    cases step

/-- The only runs on the empty heap would be successful hits, and there are none. -/
theorem stuck {γ : Impl} {s s' : Store Val} {b : Heap} {k : Outcome} :
    ¬ Eval lookupModel γ s FMap.empty cmd k s' b := by
  intro h
  cases h with
  | localStep r =>
    cases r with
    | evalErr bad => simp [vals, Expr.eval] at bad
  | act _ step _ => cases step with | hit hv => cases hv
  | length _ step _ => cases step with | hit hv => cases hv
  | nonOk _ step ne eq =>
    have e := eq rfl
    cases e
    cases step with | hit => exact ne rfl

/-- So every postcondition, including an unsatisfiable one, is SL-valid for a lookup
on the empty heap. The `k ≠ .miss` clause of `SL` never gets a chance to reject it. -/
theorem any_post (γ : Impl) (Q : Outcome → Assertion) :
    SL lookupModel γ (fun _ => .emp) cmd Q := by
  intro θ s a k q b hp run
  change a = FMap.empty at hp
  subst a
  exact (stuck run).elim

/-- The target is initialized, including in the negative control. -/
@[expose] def start : Sym Symbolic := ⟨[("x", .lit .null)], [], [], []⟩

/-- The engine premise of `bi_of_ux` is false for the linear model, in every context. -/
theorem linear_not_ux (γ : Impl) (Γ : Context) (m : Mode) :
    ¬ EngineUX lookupModel γ Γ m := by
  intro ux
  let u := actionError start [.lit (.nat 0)] [.lit (.str "MissingCell"), .lit (.nat 0)] []
    [absent (.lit (.nat 0)) []]
  have run : Execute lookupModel Γ m (fun _ => 0) start cmd .err (fun _ => 0) u :=
    .nonOk (k := .miss) SLookup.miss (by decide)
  have out : Models lookupModel (fun _ => none)
      [("err", .vec [.str "MissingCell", .nat 0]), ("x", .null)] FMap.empty u := by
    refine ⟨?_, ?_, FMap.empty, FMap.empty, lookupModel.unit _, rfl, rfl⟩
    · intro x e h
      change [("err", pack _), ("x", Expr.lit Val.null)].lookup x = some e at h
      by_cases eq : x = "err"
      · subst x
        cases h
        exact ⟨_, rfl, rfl⟩
      · by_cases a : x = "x"
        · subst x; cases h; exact ⟨_, rfl, rfl⟩
        · simp [List.lookup, beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr a] at h
    · refine satPC_cons.mpr ⟨defined_iff.mpr ⟨[.nat 0], rfl⟩,
        satPC_cons.mpr ⟨?_, by simp [start, SatPC]⟩⟩
      exact ⟨0, [], rfl, by simp⟩
  obtain ⟨_, _, bad, _⟩ := ux run (by simp [Allowed]) out
  exact no_err bad


variable {M H : Type}

/-- Codex's comment on this PR, rechecked at 91b7793: an empty symbolic store
realizes any concrete store, so `EngineOX` fails for every model. The Rocq
`soundness_ox` assumes `pv c ⊆ dom sσ.(sstate_sto)`, which rules this out. -/
theorem ox_false (D : Model M H) (γ : Impl) (Γ : Context) (m : Mode) : ¬ EngineOX D γ Γ m := by
  intro ox
  let t : Sym H := ⟨[], D.empty, [], []⟩
  have start : Models D (fun _ => none) [("y", .nat 0)] D.emp t :=
    ⟨(fun _ _ h => by simp [t] at h), (by simp [t, SatPC]),
      _, _, D.unit _, (D.modelsEmpty _ _).mpr rfl, rfl⟩
  have run : Eval D γ [("y", .nat 0)] D.emp (.assign "x" (.var "y")) .ok
      [("x", .nat 0), ("y", .nat 0)] D.emp := .localStep (.assign rfl)
  obtain ⟨o', u, θ', ex, _, hu⟩ := ox (o := fun _ => 0) run start (by
    intro k o' u ex _
    cases ex <;> simp [Allowed])
  cases ex with
  | assign =>
    obtain ⟨v, hv, _⟩ := hu.1 "x" (Expr.sub [] (.var "y")) (by simp [t, update])
    simp [Expr.sub, Expr.eval] at hv

end Papers.next_700_memory_models.Obstructions
