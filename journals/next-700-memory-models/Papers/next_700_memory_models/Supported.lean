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

public import Papers.next_700_memory_models.ReadCell

public section

namespace Papers.next_700_memory_models.Supported

open Linear

/-- Extend the two displayed cases with both remaining lookup cases in D.1. -/
inductive Action (μ : Heap) : String → List Val → Outcome → Heap → List Val → Prop where
  | base {n i k b u} : Lookup μ n i k b u → Action μ n i k b u
  | typeFault {v} : (∀ n, v ≠ .nat n) →
      Action μ "lookup" [v] .err μ [.str "Type"]
  | freed {n} : μ.get n = some none →
      Action μ "lookup" [.nat n] .err μ [.str "UseAfterFree", .nat n]

/-- LSE_lookup family. No fresh logical names are generated. -/
inductive SymAction (h : Symbolic) :
    String → List Expr → Outcome → Symbolic → Path → List Expr → Prop where
  | base {n i k b p u} : SLookup h n i k b p u → SymAction h n i k b p u
  | typeFault {e} : SymAction h "lookup" [e] .err h [nonNat e] [.lit (.str "Type")]
  | freed {e k} : (k, none) ∈ h →
      SymAction h "lookup" [e] .err h [matchesArgs [e] [k]] [.lit (.str "UseAfterFree"), e]

/-- A lookup-only signature with both resources. No uninterpreted predicate bodies. -/
@[expose] def unfiltered : Model Heap Symbolic where
  toPCM := lookupModel.toPCM
  action := Action
  concrete h := by cases h with
                   | base a => cases a <;> decide
                   | typeFault | freed => decide
  resource := Resource
  pred _ _ _ _ := False
  empty := []
  models := Represents
  modelsEmpty _ _ := Iff.rfl
  lv := lookupModel.lv
  symbolic := SymAction
  stable h _ := by cases h with
                   | base a => cases a <;> rfl
                   | typeFault | freed => rfl
  consumeRes _ := ReadCell
  produceRes := Give

/-- A separate guard-aware interpretation. Exclude only aborts whose added
condition is unsatisfiable even in isolation. See CPInstantiation.v:479–485. -/
@[expose] def model : Model Heap Symbolic :=
  { unfiltered with
    consumeRes := fun _ o r i h ok q =>
      ReadCell o r i h ok q ∧ (ok = false → ∃ θ, SatPC θ q.added) }

/-- The unfiltered abort drops the guard at the enclosing rule. -/
theorem discarded {o : Oracle} {r : String} {e : Expr} {f} {t : Sym Symbolic}
    (h : SAT unfiltered t) : ¬ SafeConsume unfiltered .ox (.res r [e] f) o t := by
  intro safe
  exact safe _ _ _ (.resFail (.abort (ReadCell.missing (o := o)))) h

theorem frame_ox : FrameOX model := by
  intro a f w n i o b u j act
  cases act with
  | base r =>
    obtain ⟨_, _, _, h, post⟩ := Linear.frame_ox j r
    exact ⟨_, _, _, Action.base h, post⟩
  | typeFault h => exact ⟨_, _, _, Action.typeFault h, fun _ => ⟨rfl, rfl, j⟩⟩
  | @freed k hv =>
    rcases j k with ⟨ha, _⟩ | ⟨_, h⟩
    · exact ⟨_, _, _, Action.base (.miss ha), fun bad => (bad rfl).elim⟩
    · exact ⟨_, _, _, Action.freed (h.symm.trans hv), fun _ => ⟨rfl, rfl, j⟩⟩

theorem frame_ux : FrameUX model := by
  intro a n i o b u f w act ok j
  cases act with
  | base r =>
    obtain ⟨x, h, step⟩ := Linear.frame_ux r ok j
    exact ⟨_, h, Action.base step⟩
  | typeFault h => exact ⟨_, j, Action.typeFault h⟩
  | freed h => exact ⟨_, j, Action.freed (lookup_left j h)⟩

/-- The four cases cover the full one-argument signature. -/
theorem total (μ : Heap) (v : Val) : ∃ k u, Action μ "lookup" [v] k μ u := by
  by_cases h : ∃ n, v = .nat n
  · obtain ⟨n, rfl⟩ := h
    cases a : μ.get n with
    | none => exact ⟨_, _, .base (.miss a)⟩
    | some o =>
      cases o with
      | none => exact ⟨_, _, .freed a⟩
      | some v => exact ⟨_, _, .base (.hit a)⟩
  · exact ⟨_, _, .typeFault (fun n e => h ⟨n, e⟩)⟩

/-- This stronger OX statement keeps the entire environment unchanged. -/
theorem forward {θ a n vi k b vu h i} (act : Action a n vi k b vu)
    (rep : Represents θ a h) (hi : vals θ i = some vi) :
    ∃ h' p u, SymAction h n i k h' p u ∧ SatPC θ p ∧
      Represents θ b h' ∧ vals θ u = some vu := by
  cases act with
  | typeFault bad =>
    obtain ⟨e, rfl, he⟩ := vals_one hi
    exact ⟨_, _, _, .typeFault, satPC_one.mpr ⟨_, by simp [nonNat, he], bad⟩, rep, rfl⟩
  | freed hv =>
    obtain ⟨e, rfl, he⟩ := vals_one hi
    obtain ⟨l, z, mem, hl, hz⟩ := binding rep hv
    cases hz
    refine ⟨_, _, _, .freed mem, satPC_one.mpr
      (matches_iff.mpr ⟨_, vals_single.mpr he, vals_single.mpr hl⟩), rep, ?_⟩
    simp [vals, List.mapM_cons, Expr.eval, he]
  | base r =>
    cases r with
    | hit hv =>
      obtain ⟨e, rfl, he⟩ := vals_one hi
      obtain ⟨l, z, mem, hl, hz⟩ := binding rep hv
      cases hz with
      | live hu =>
        exact ⟨_, _, _, .base (.hit mem),
          satPC_one.mpr (matches_iff.mpr ⟨_, vals_single.mpr he, vals_single.mpr hl⟩),
          rep, vals_single.mpr hu⟩
    | miss hv =>
      obtain ⟨e, rfl, he⟩ := vals_one hi
      refine ⟨_, _, _, .base .miss, satPC_one.mpr
        ((absent_iff rep).mpr ⟨_, he, hv⟩), rep, ?_⟩
      simp [vals, List.mapM_cons, Expr.eval, he]

theorem action_ox : ActionOX model := by
  intro θ a n vi k b vu h i act rep hi _
  obtain ⟨_, _, _, step, pc, r, ev⟩ := forward act rep hi
  exact ⟨_, _, _, θ, step, fun _ _ => rfl, pc, r, ev⟩

theorem action_ux : ActionUX model := by
  intro θ h n i k h' p u vi b vu act ok hi hp rep hu
  cases act with
  | base a =>
    obtain ⟨_, r, step⟩ := Linear.lookup_ux a ok hi hp rep hu
    exact ⟨_, r, Action.base step⟩
  | typeFault =>
    obtain ⟨v, eq, bad⟩ := satPC_one.mp hp
    change [_] = _ at eq
    cases (hi.symm.trans (vals_single.mpr (List.cons.inj eq).1))
    cases hu
    exact ⟨_, rep, Action.typeFault bad⟩
  | freed mem =>
    obtain ⟨m, v, hk, hz, hv⟩ := entry rep mem
    cases hz
    obtain ⟨_, hi', hk'⟩ := matches_iff.mp (satPC_one.mp hp)
    have eq := hi'.trans (hk'.symm.trans (vals_single.mpr hk))
    cases hi.symm.trans eq
    simp [vals, List.mapM_cons, Expr.eval, vals_single.mp eq] at hu
    subst vu
    exact ⟨_, rep, Action.freed hv⟩

theorem take_ox : ConsumeResOX model := by
  intro m o r i h θ x vs _ safe rep ev
  rcases consume (r := r) (o := o) rep ev with ⟨q, a, p, b⟩ | ⟨q, us, a, b, s, e, cell, y, j, p⟩
  · cases safe false q ⟨a, fun _ => ⟨θ, p⟩⟩ (fun _ => ⟨_, p, b⟩)
  · exact ⟨_, _, ⟨s, by simp⟩, fun _ => ⟨_, _, e, cell, y, j, p⟩⟩

theorem take_ux : ConsumeResUX model := by
  intro m o r i h q θ vs us a b w step hi hu hp rep res j
  cases step.1 with
  | found s => exact Linear.take_ux (m := m) s hi hu hp rep res j

theorem give_ox : ProduceResOX model := Linear.give_ox
theorem give_ux : ProduceResUX model := Linear.give_ux

end Papers.next_700_memory_models.Supported
