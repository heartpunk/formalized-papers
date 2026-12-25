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

public import Papers.next_700_memory_models.Retry
public import Papers.next_700_memory_models.Support

public section

namespace Papers.next_700_memory_models.Supported

open Linear

/-- Empty specification context before verification. -/
@[expose] def base : Context := ⟨fun _ => [], fun _ => []⟩

/-- A genuine finite implementation. -/
@[expose] def program : Impl := fun n => if n = "load" then some load else none

/-- The context installed by the checker. -/
@[expose] def contracts := base.insert "load" loadSpec

theorem install {γ Γ n f S Q o} (ctx : Installed model γ Γ) (fn : γ n = some f)
    (frag : Direct f.body) (scope : WellScoped model S Q) (form : PostSyntax S)
    (cert : VerifyOXAt .artifact model Γ f S Q o) :
    Installed model γ (Γ.insert n S) := by
  refine ⟨extend ctx.1 fn frag scope cert, ?_⟩
  intro r T h
  by_cases eq : r = n
  · subst r
    simp [Context.insert] at h
    exact h.elim (fun e => e.symm ▸ form) (ctx.2 _ _)
  · simp [Context.insert, eq] at h
    exact ctx.2 _ _ h

theorem valid : Installed model program contracts := by
  have wf : ImplWF program := by
    constructor
    · exact ⟨["load"], by intro n f h; simp [program] at h; simp [h]⟩
    · intro n f h
      simp [program] at h
      rw [← h.2]
      exact load_wf
  have empty : ValidAt .artifact model program base := by
    simp [ValidAt, wf, base, model, unfiltered]
  exact install (n := "load") ⟨empty, by simp [base]⟩ rfl (f := load) trivial scope
    (fun _ _ _ _ _ => .res)
    (certificate base (fun _ => 0))

/-- Caller with a pre-existing variable and a cell at address zero. -/
@[expose] def caller : Sym Symbolic := ⟨[("y", .lit .null)], cell, [], []⟩

/-- Symbolic state after removing the precondition and checking the expected value. -/
@[expose] def residualCall : Sym Symbolic :=
  ⟨caller.store, [], [], [matchesArgs [.lit (.nat 7)] [.lit (.nat 7)],
    matchesArgs [.lit (.nat 0)] [.lit (.nat 0)], defined []]⟩

/-- No guard variables occur in the old state. The caller may rebind the new name. -/
@[expose] def bindResult (θ : Env) : Env :=
  fun x => if x = "new" then some (.nat 7) else θ x

theorem consume_pre (o : Oracle) :
    Consume model .ox (loadSpec.pre []) o (check caller (defined [])) true o
      residualCall (.values [.lit (.nat 7)]) := by
  have get : model.consumeRes .ox o "cell" [.lit (.nat 0)] cell true
      ⟨o, [.lit (.nat 7)], [], [], [matchesArgs [.lit (.nat 0)] [.lit (.nat 0)]]⟩ :=
    ⟨.found (.cell ⟨by simp, List.Perm.refl _⟩), by simp⟩
  have read := ConsumeOne.success (D := model) (m := .ox) (o := o)
    (r := "cell") (i := [.lit (.nat 0)]) (t := check caller (defined []))
    (q := ⟨o, [.lit (.nat 7)], [], [], [matchesArgs [.lit (.nat 0)] [.lit (.nat 0)]]⟩)
    get (fun _ _ _ _ => by simp [SatPC])
  exact Consume.res (f := fun _ => [.lit (.nat 7)]) read
    (fun _ _ _ _ _ => satPC_one.mpr (matches_iff.mpr ⟨[.nat 7], rfl, rfl⟩))

theorem residual_model (θ : Env) (s : Store Val) (hs : s.lookup "y" = some .null) :
    Models model (bindResult θ) s model.emp (check residualCall (defined [.var "new"])) := by
  refine state ?_ ?_ rfl rfl
  · intro x e h
    change [("y", Expr.lit Val.null)].lookup x = some e at h
    by_cases a : x = "y"
    · subst x; cases h; exact ⟨_, rfl, hs⟩
    · simp [List.lookup, beq_eq_false_iff_ne.mpr a] at h
  · refine satPC_cons.mpr ⟨defined_iff.mpr ⟨[.nat 7], rfl⟩, ?_⟩
    refine satPC_cons.mpr ⟨matches_iff.mpr ⟨[.nat 7], rfl, rfl⟩, ?_⟩
    exact satPC_cons.mpr ⟨matches_iff.mpr ⟨[.nat 0], rfl, rfl⟩,
      satPC_one.mpr (defined_iff.mpr ⟨[], rfl⟩)⟩

/-- Consume the verified contract, use validity on the body run and produce the
postcondition under a shared extension. Only the projected return reaches the caller. -/
theorem call (θ : Env) (s : Store Val) (hs : s.lookup "y" = some .null) (o : Oracle) :
    let c := Cmd.call "y" "load" []
    let q := ("y", Val.nat 7)::s
    Run .artifact model program s allocated c .ok q allocated ∧
      ∃ p u η, Steps .artifact model contracts .ox o caller c .ok p u ∧
        Agree (support model caller) θ η ∧ Models model η q allocated u := by
  have body : Run .artifact model program (load.enter []) allocated load.body .ok
      (("x", .nat 7)::slot) allocated := hit program
  have pre : Holds model (bindResult θ) ((loadSpec.pre []).inst (.values [.lit (.nat 7)]))
      allocated := ⟨[.nat 0], [.nat 7], rfl, rfl, Resource.cell⟩
  obtain ⟨f, fn, cert⟩ := valid.1.2.1 "load" loadSpec (by simp [contracts, Context.insert])
  change some load = some f at fn
  cases fn
  obtain ⟨_, v, he, post⟩ := (cert.2 (bindResult θ) [] (.values [.lit (.nat 7)]) []
    rfl rfl).1 (by decide) _ _ _ _ pre body
  change some (Val.nat 7) = some v at he
  cases he
  have hp := post (.var "new") rfl
  obtain ⟨u, made, out⟩ := produce_ox give_ox .res hp (residual_model θ s hs)
    (model.comm (model.unit _))
  have read := consume_pre (shift o)
  have app : Applicable contracts .ox o "load" loadSpec := by
    refine ⟨?_, .inl rfl⟩
    simp [choose, contracts, Context.insert, base, Nat.mod_one]
  have fresh : "new" ∉ support model residualCall ++ support model caller ++ loadSpec.free :=
    by decide
  refine ⟨.call (f := load) (i := []) rfl rfl rfl body (.success rfl), _, _, bindResult θ,
    .call app rfl read fresh (.inl rfl) made, ?_, ?_⟩
  · have empty : support model caller = [] := by decide
    simp [Agree, empty]
  · exact ⟨assign_model out.1 (e := .var "new") rfl,
      satPC_cons.mpr ⟨defined_iff.mpr (old_one out.1), out.2.1⟩, out.2.2⟩

end Papers.next_700_memory_models.Supported
