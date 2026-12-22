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

public import Papers.next_700_memory_models.Obstructions
public import Papers.next_700_memory_models.Repair
public import Papers.next_700_memory_models.VerifyDirect

public section

namespace Papers.next_700_memory_models.Supported

open Linear Obstructions

/-- A visible binding for the target x. -/
@[expose] def slot : Store Val := [("x", .null)]

/-- The actual concrete failure is observable, with x still present. -/
theorem miss (γ : Impl) : Run .artifact model γ slot FMap.empty cmd .miss
    (fault slot (.vec [.str "MissingCell", .nat 0])) FMap.empty :=
  .nonOk (i := [.nat 0]) rfl (Action.base (.miss rfl)) (by decide) (by simp)

theorem rejects (γ : Impl) (Q : Outcome → Assertion) :
    ¬ SLAt .artifact model γ (fun _ => .emp) cmd Q :=
  fun h => (h (fun _ => none) _ _ _ _ _ rfl (miss γ)).1 rfl

theorem freed (γ : Impl) : Run .artifact model γ slot (FMap.single 0 none) cmd .err
    (fault slot (.vec [.str "UseAfterFree", .nat 0])) (FMap.single 0 none) :=
  .nonOk (i := [.nat 0]) rfl (Action.freed rfl) (by decide) (by simp)

theorem type_error (γ : Impl) : Run .artifact model γ slot FMap.empty
    (.action ["x"] "lookup" [.lit .null]) .err (fault slot (.vec [.str "Type"])) FMap.empty :=
  .nonOk (i := [.null]) rfl (Action.typeFault (by intro n e; cases e)) (by decide) (by simp)

/-- Heap supplied by the fix. -/
@[expose] def allocated : Heap := FMap.single 0 (some (.nat 7))

theorem hit (γ : Impl) : Run .artifact model γ slot allocated cmd .ok
    (("x", .nat 7)::slot) allocated :=
  .act (xs := ["x"]) (u := [.nat 7]) (i := [.nat 0]) rfl (Action.base (.hit rfl)) rfl

/-- Cell required for the failed access. -/
@[expose] def add : Atom := ⟨"cell", [.lit (.nat 0)], [.lit (.nat 7)]⟩

/-- This fix only handles the particular diagnostic on address zero. -/
@[expose] def fixZero (v : Sym Symbolic) (a : Asrt) :=
  v.store.lookup "err" = some (pack [.lit (.str "MissingCell"), .lit (.nat 0)]) ∧
    a = .res add

/-- The state returned by the abort-free missing lookup. -/
@[expose] def failed :=
  failure .artifact start [.lit (.nat 0)] [.lit (.str "MissingCell"), .lit (.nat 0)]
    [] [absent (.lit (.nat 0)) []]

/-- Retry with the original bindings and the failed path condition. -/
@[expose] def restored : Sym Symbolic := {start with mem := cell, pc := [] ++ add.dom ++ failed.pc}

/-- Successful output of the retry, including all guards. -/
@[expose] def finished :=
  successState restored ["x"] [.lit (.nat 0)] [.lit (.nat 7)] cell
    [matchesArgs [.lit (.nat 0)] [.lit (.nat 0)]]

theorem retry (Γ : Context) (o : Oracle) :
    BiAt .artifact model Γ fixZero o start cmd .ok o finished (.star (.res add) .emp) := by
  have first : Steps .artifact model Γ .ux o start cmd .miss o failed :=
    .nonOk (k := .miss) (SymAction.base .miss) (by decide)
  have make : Produce model (.res add) {start with pc := failed.pc} restored :=
    .res (Give.cell ⟨by simp [start], List.Perm.refl _⟩)
  have last : Steps .artifact model Γ .ux o restored cmd .ok o finished :=
    .act (SymAction.base (.hit (by simp [restored, cell]))) rfl
  exact .retry trivial first (.inl rfl) ⟨rfl, rfl⟩ make (.done trivial last (.inl rfl))

theorem feasible (θ : Env) : Models model θ (("x", .nat 7)::slot) allocated finished := by
  have pre : Realizes θ slot start.store :=
    assign_model (s := []) (a := []) (e := .lit .null) (by simp [Realizes]) rfl
  refine state (assign_model (e := .lit (.nat 7)) pre rfl) ?_
    ⟨0, some (.nat 7), FMap.empty, rfl, .live rfl, model.comm (model.unit _), rfl⟩ rfl
  refine satPC_cons.mpr ⟨defined_iff.mpr ⟨[.null, .nat 0, .nat 7], rfl⟩, ?_⟩
  refine satPC_cons.mpr ⟨matches_iff.mpr ⟨[.nat 0], rfl, rfl⟩, ?_⟩
  refine (satPC_append (p := add.dom) (q := failed.pc)).mpr ⟨?_, ?_⟩
  · exact atom_dom_iff.mpr ⟨⟨[.nat 0], rfl⟩, ⟨[.nat 7], rfl⟩⟩
  refine satPC_cons.mpr ⟨defined_iff.mpr ⟨[.nat 0], rfl⟩, ?_⟩
  exact (satPC_one (p := absent (.lit (.nat 0)) [])).mpr ⟨0, [], rfl, by simp⟩

theorem start_init : Init start cmd := by
  intro x h
  simp [cmd, Cmd.pv, Expr.vars] at h
  subst x
  exact ⟨_, rfl⟩

/-- A real miss-to-success retry supplies a nonempty anti-frame. -/
theorem repaired (γ : Impl) (Γ : Context) (o : Oracle) (θ : Env) :
    ∃ s q, Run .artifact model γ s allocated cmd .ok q allocated ∧
      s.lookup "x" = some .null ∧ q.lookup "x" = some (.nat 7) ∧
      Holds model θ (.star (.res add) .emp) allocated ∧ allocated ≠ model.emp := by
  obtain ⟨s, x, f, w, q, h, hf, j, step, eq⟩ := bi_sound γ (retry Γ o)
    trivial start_init (by simp [cmd, Cmd.pv, Expr.vars]) rfl (feasible θ)
  obtain ⟨_, e, hs⟩ := h.1 "x" (.lit .null) rfl
  cases e
  have ex := empty_frame h rfl rfl
  subst x
  obtain ⟨a, b, join, ⟨vi, vu, hi, hu, res⟩, hb⟩ := hf
  change b = model.emp at hb
  subst b
  cases model.unique join (model.comm (model.unit _))
  cases model.unique j (model.unit _)
  change some [Val.nat 0] = some vi at hi
  change some [Val.nat 7] = some vu at hu
  cases hi; cases hu
  obtain ⟨n, v, en, ev, ea⟩ := cell_inv res rfl
  cases en; cases ev; cases ea
  refine ⟨s, q, step, ?_, congrFun eq "x", ?_, ?_⟩
  · exact hs
  · exact ⟨allocated, _, model.comm (model.unit _), ⟨_, _, rfl, rfl, res⟩, rfl⟩
  · intro bad
    cases congrArg (fun μ : Heap => μ.get 0) bad

end Papers.next_700_memory_models.Supported
