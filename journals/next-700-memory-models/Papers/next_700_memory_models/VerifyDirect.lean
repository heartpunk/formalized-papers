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

public import Papers.next_700_memory_models.DirectOX
public import Papers.next_700_memory_models.BiAbduction

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {γ : Impl} {Γ : Context} {o : Oracle} {f : FunctionDef} {S : Spec} {Q : PostPlan}

/-- Verification without assuming an engine theorem. Initialization is derived
from the actual production derivation and the function's own syntax. -/
theorem verify (wf : f.WellFormed) (frag : Direct f.body)
    (scope : WellScoped model S Q) (cert : VerifyOXAt .artifact model Γ f S Q o) :
    ValidSpecAt .artifact model γ f S := by
  refine verify_body give_ox take_ox ?_ scope cert
  intro vs t θ a k q b pre len made run h _
  obtain ⟨p, u, exec, post⟩ := ox Γ .ox o run frag (initialized wf len made).1 h
  exact ⟨p, u, θ, exec, fun _ _ => rfl, post⟩

theorem extend {n} (valid : ValidAt .artifact model γ Γ) (fn : γ n = some f)
    (frag : Direct f.body) (scope : WellScoped model S Q)
    (cert : VerifyOXAt .artifact model Γ f S Q o) :
    ValidAt .artifact model γ (Γ.insert n S) := by
  refine ⟨valid.1, ?_, valid.2.2⟩
  intro r T h
  by_cases eq : r = n
  · subst r
    simp [Context.insert] at h
    rcases h with rfl | mem
    · exact ⟨f, fn, verify (valid.1.2 _ _ fn) frag scope cert⟩
    · exact valid.2.1 _ _ mem
  · simp [Context.insert, eq] at h
    exact valid.2.1 _ _ h

/-- The review's concrete instruction, now with an initialized local slot for the result. -/
@[expose] def load : FunctionDef :=
  ⟨[], .action ["x"] "lookup" [.lit (.nat 0)], .var "x"⟩

/-- Read an allocated cell containing 7, return its value and preserve the cell. -/
@[expose] def loadSpec : Spec where
  mode := .ox
  arity := 0
  pre _ := .res "cell" [.lit (.nat 0)] (fun _ => [.lit (.nat 7)])
  post _ _ _ e := .res ⟨"cell", [.lit (.nat 0)], [e]⟩
  free := []

/-- The returned value has to agree with the actual cell. -/
@[expose] def loadPlan : PostPlan :=
  ⟨fun _ _ e => .res "cell" [.lit (.nat 0)] (fun _ => [e]), fun _ _ => []⟩

theorem scope : WellScoped model loadSpec loadPlan := by
  intro i z
  constructor
  · intro e o t p u a r
    cases r
    rfl
  · intro θ η e d x _ eq
    simp only [loadSpec, Holds, Atom.sat, vals, List.mapM_cons, Expr.eval, eq, List.mapM_nil]

theorem load_wf : load.WellFormed := by simp [FunctionDef.WellFormed, load, Cmd.pv, Expr.vars]

/-- The one-cell input for the load contract. -/
@[expose] def cell : Symbolic := [(.lit (.nat 0), some (.lit (.nat 7)))]

private theorem read_ok {ok q} (o : Oracle)
    (r : model.consumeRes .ox o "cell" [.lit (.nat 0)] cell ok q) :
    ok = true ∧ q = ⟨o, [.lit (.nat 7)], [], [],
      [matchesArgs [.lit (.nat 0)] [.lit (.nat 0)]]⟩ := by
  obtain ⟨r, feasible⟩ := r
  generalize hs : "cell" = tag at r
  cases r with
  | negative mem => simp [cell] at mem
  | positive => cases (by decide : "cell" ≠ "freed") hs
  | length bad => cases bad rfl
  | unknown bad _ => exact (bad hs.symm).elim
  | missing =>
    obtain ⟨θ, h⟩ := feasible rfl
    have g := satPC_one.mp h
    simp [Condition.holds, absent, cell, Expr.eval] at g
    obtain ⟨_, _, ⟨rfl, rfl⟩, ne⟩ := g
    exact (ne (by simp)).elim
  | typeFault =>
    obtain ⟨θ, h⟩ := feasible rfl
    have g := satPC_one.mp h
    simp [Condition.holds, nonNat, Expr.eval] at g
  | found take =>
    cases take with
    | freed => cases (by decide : "cell" ≠ "freed") hs
    | cell add =>
      have eq := List.perm_singleton.mp add.2.symm
      simp at eq
      rcases eq with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

theorem consume_load {t : Sym Symbolic} (o : Oracle) (mem : t.mem = cell)
    (nil : t.preds = []) :
    let plan := Plan.res "cell" [.lit (.nat 0)] (fun _ => [.lit (.nat 7)])
    SafeConsume model .ox plan o t ∧
      ∀ p w a, Consume model .ox plan o t true p w a → SAT model w →
        w.mem = model.empty ∧ w.preds = [] := by
  have good : ∀ ok q, model.consumeRes .ox o "cell" [.lit (.nat 0)] t.mem ok q →
      ok = true ∧ q = ⟨o, [.lit (.nat 7)], [], [],
        [matchesArgs [.lit (.nat 0)] [.lit (.nat 0)]]⟩ := by
    rw [mem]; exact fun _ _ => read_ok o
  constructor
  · intro p w z step sat
    cases step with
    | resFail read =>
      cases read with
      | invalid bad _ =>
        exact bad (fun _ _ _ _ => satPC_one.mpr (defined_iff.mpr ⟨[.nat 0], rfl⟩))
      | abort r => cases (good _ _ r).1
      | guard r bad =>
        obtain ⟨_, rfl⟩ := good _ _ r
        exact bad (fun _ _ _ _ => by simp [SatPC])
    | resMismatch read bad =>
      cases read with
      | success r _ =>
        obtain ⟨_, rfl⟩ := good _ _ r
        exact bad (fun _ _ _ _ _ => satPC_one.mpr (matches_iff.mpr ⟨[.nat 7], rfl, rfl⟩))
  · intro p w z step _
    cases step with
    | res read _ =>
      cases read with
      | success r _ =>
        obtain ⟨_, rfl⟩ := good _ _ r
        exact ⟨rfl, nil⟩

private theorem load_paths {t u : Sym Symbolic} {p : Oracle} {k}
    (mem : t.mem = cell) (nil : t.preds = [])
    (run : Steps .artifact model Γ .ox o t load.body k p u) (sat : SAT model u) :
    k = .ok ∧ u.mem = cell ∧ u.preds = [] ∧ u.store.lookup "x" = some (.lit (.nat 7)) := by
  obtain ⟨θ, s, μ, r⟩ := sat
  have pc := r.2.1
  cases run with
  | act step _ =>
    cases step with
    | base b =>
      cases b with
      | hit m =>
        rw [mem] at m
        simp [cell] at m
        rcases m with ⟨rfl, rfl⟩
        exact ⟨rfl, mem, nil, rfl⟩
  | length step bad =>
    cases step with
    | base a => cases a; exact (bad rfl).elim
  | evalErr =>
    have e := invalid_iff.mp (satPC_cons.mp pc).1
    cases e
  | nonOk step bad =>
    have g := (satPC_append.mp (satPC_cons.mp pc).2).1
    cases step with
    | base a =>
      cases a with
      | hit => exact (bad rfl).elim
      | miss =>
        have cond := satPC_one.mp g
        simp [Condition.holds, absent, mem, cell, Expr.sub, Expr.eval] at cond
        obtain ⟨_, _, ⟨rfl, rfl⟩, ne⟩ := cond
        exact (ne (by simp)).elim
    | typeFault =>
      have cond := satPC_one.mp g
      simp [Condition.holds, nonNat, Expr.sub, Expr.eval] at cond
    | freed m => simp [mem, cell] at m

private theorem produced {t : Sym Symbolic} {s : Store Expr} {z}
    (made : Produce model ((loadSpec.pre []).inst z) ⟨s, [], [], []⟩ t)
    {θ : Env} (pc : SatPC θ t.pc) : t.mem = cell ∧ t.preds = [] := by
  cases z with
  | empty | pair =>
    cases made
    exact False.elim (satPC_cons.mp pc).1
  | values =>
    cases made with
    | res give =>
      generalize hs : "cell" = tag at give
      cases give with
      | cell add => exact ⟨List.perm_singleton.mp add.2, rfl⟩

theorem certificate (Γ : Context) (o : Oracle) :
    VerifyOXAt .artifact model Γ load loadSpec loadPlan o := by
  refine ⟨rfl, rfl, ?_⟩
  intro i z vs sz _
  have ei : i = [] := List.length_eq_zero_iff.mp sz
  subst i
  constructor
  · cases z <;> constructor
  intro t made
  refine ⟨by simp [loadPlan], ?_⟩
  intro k p u run sat
  obtain ⟨θ, _, _, h⟩ := sat
  obtain ⟨mem, nil⟩ := produced made (execute_pc run h.2.1)
  obtain ⟨rfl, mu, nu, get⟩ := load_paths mem nil run h.sat
  have ret : load.result.sub u.store = .lit (.nat 7) := by simp [load, Expr.sub, get]
  rw [ret]
  refine ⟨rfl, ?_, ?_, consume_load p mu nu⟩
  · intro x hx
    simp [load, Expr.vars] at hx
    subst x; exact ⟨_, get⟩
  · exact fun _ _ _ _ => satPC_one.mpr (defined_iff.mpr ⟨[.nat 7], rfl⟩)

theorem verified_load (γ : Impl) : ValidSpecAt .artifact model γ load loadSpec :=
  verify load_wf trivial scope (certificate ⟨fun _ => [], fun _ => []⟩ (fun _ => 0))

end Papers.next_700_memory_models.Supported
