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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Language

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

/-- Prefix extension of a finite valuation. Variables are numbered in order of allocation. -/
@[expose] def Extends (ε δ : Env) : Prop := ∃ xs, δ = ε ++ xs

/-- No extra bindings. -/
theorem Extends.refl (ε : Env) : Extends ε ε := ⟨[], (List.append_nil ε).symm⟩

/-- Chaining extensions retains all existing bindings. -/
theorem Extends.trans {ε δ η : Env} (h : Extends ε δ) (k : Extends δ η) :
    Extends ε η := by
  obtain ⟨xs, rfl⟩ := h
  obtain ⟨ys, rfl⟩ := k
  exact ⟨xs ++ ys, List.append_assoc ..⟩

/-- A previously interpreted variable keeps its value under every extension. -/
theorem Extends.read {ε δ : Env} {i : Nat} {v : Val} (h : Extends ε δ)
    (hv : ε[i]? = some v) : δ[i]? = some v := by
  obtain ⟨xs, rfl⟩ := h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
  exact (List.getElem?_append_left hi).trans hv

/-- A path carries a partial denotation, stable where defined, with a finite support bound.
At a valuation outside its domain the path condition is false or undefined. -/
structure Path where
  /-- Partial state denotation. -/
  run : Env → Option State
  /-- Number of initial names covering the free variables. -/
  bound : Nat
  /-- Extension preserves a defined result. -/
  stable : ∀ {ε δ s}, Extends ε δ → run ε = some s → run δ = some s
  /-- The prefix of this length determines evaluation. -/
  support : ∀ {ε δ : Env}, ε.take bound = δ.take bound → run ε = run δ

/-- Path satisfiability. -/
@[expose] def Path.sat (P : Path) : Prop := ∃ ε t, P.run ε = some t

/-- A ground configuration, with path condition true. -/
@[expose] def ground (s : State) : Path where
  run _ := some s
  bound := 0
  stable _ hs := hs
  support _ := rfl

/-- Equality of a longer prefix implies equality of the shorter one. -/
theorem subprefix {ε δ : Env} {i j : Nat}
    (h : ε.take j = δ.take j) (hij : i ≤ j) : ε.take i = δ.take i := by
  simpa only [List.take_take, Nat.min_eq_left hij] using congrArg (List.take i) h

/-- Lift a partial state transformer. Its definedness strengthens the path condition. -/
@[expose] def Path.lift (P : Path) (f : State → Option State) : Path where
  run ε := (P.run ε).bind f
  bound := P.bound
  stable h hs := by
    obtain ⟨s, hv, hf⟩ := Option.bind_eq_some_iff.mp hs
    exact Option.bind_eq_some_iff.mpr ⟨s, P.stable h hv, hf⟩
  support h := by rw [P.support h]

/-- Restore a saved caller, using the result of the callee at the same valuation. -/
@[expose] def Path.combine (P Q : Path) (f : State → State → Option State) : Path where
  run ε := (P.run ε).bind fun s => (Q.run ε).bind (f s)
  bound := max P.bound Q.bound
  stable h hs := by
    obtain ⟨s, hv, h'⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨t, hw, hf⟩ := Option.bind_eq_some_iff.mp h'
    exact Option.bind_eq_some_iff.mpr ⟨s, P.stable h hv,
      Option.bind_eq_some_iff.mpr ⟨t, Q.stable h hw, hf⟩⟩
  support h := by
    rw [P.support (subprefix h (Nat.le_max_left ..))]
    simp only [Q.support (subprefix h (Nat.le_max_right ..))]

/-- A branch with a freshly named choice parameter. -/
@[expose] def Path.fresh (P : Path) (i : Nat) (f : State → Val → Option State) : Path where
  run ε := (P.run ε).bind fun s => ε[i]?.bind (f s)
  bound := max P.bound (i + 1)
  stable h hs := by
    obtain ⟨s, hv, h'⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨w, hw, hf⟩ := Option.bind_eq_some_iff.mp h'
    exact Option.bind_eq_some_iff.mpr ⟨s, P.stable h hv,
      Option.bind_eq_some_iff.mpr ⟨w, h.read hw, hf⟩⟩
  support {ε δ} h := by
    have hi : i < max P.bound (i + 1) := Nat.le_max_right ..
    have hh : ε[i]? = δ[i]? := by
      rw [← List.getElem?_take_of_lt hi, h, List.getElem?_take_of_lt hi]
    rw [P.support (subprefix h (Nat.le_max_left ..)), hh]

/-- Characterization of the models of a lifted transformer. -/
theorem Path.lift_iff {P : Path} {f : State → Option State} {ε : Env} {t : State} :
    (P.lift f).run ε = some t ↔ ∃ s, P.run ε = some s ∧ f s = some t :=
  Option.bind_eq_some_iff

/-- Characterization of the models of the joint path. -/
theorem Path.combine_iff {P Q : Path} {f : State → State → Option State} {ε : Env}
    {t : State} : (P.combine Q f).run ε = some t ↔
      ∃ s u, P.run ε = some s ∧ Q.run ε = some u ∧ f s u = some t := by
  simp only [combine, Option.bind_eq_some_iff]
  exact ⟨fun ⟨s, hs, u, hu, h⟩ => ⟨s, u, hs, hu, h⟩,
    fun ⟨s, u, hs, hu, h⟩ => ⟨s, hs, u, hu, h⟩⟩

/-- Characterization of a branch that introduces a fresh name. -/
theorem Path.fresh_iff {P : Path} {f : State → Val → Option State} {ε : Env}
    {t : State} {i : Nat} : (P.fresh i f).run ε = some t ↔
      ∃ s w, P.run ε = some s ∧ ε[i]? = some w ∧ f s w = some t := by
  simp only [fresh, Option.bind_eq_some_iff]
  exact ⟨fun ⟨s, hs, w, hw, h⟩ => ⟨s, w, hs, hw, h⟩,
    fun ⟨s, w, hs, hw, h⟩ => ⟨s, hs, w, hw, h⟩⟩

/-- Freshness simultaneously avoids symbols of the old path and bindings in ε. -/
theorem choose_fresh (P : Path) (ε : Env) (v : Val) :
    ∃ i δ, P.bound ≤ i ∧ Extends ε δ ∧ δ[i]? = some v := by
  let i := max P.bound ε.length
  let xs := List.replicate (i - ε.length) Val.null
  refine ⟨i, (ε ++ xs) ++ [v], Nat.le_max_left ..,
    ⟨xs ++ [v], List.append_assoc ..⟩, ?_⟩
  have h : (ε ++ xs).length = i := by
    simp only [List.length_append, xs, List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_max_right ..)
  rw [List.getElem?_append_right (Nat.le_of_eq h), h, Nat.sub_self]
  rfl

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
