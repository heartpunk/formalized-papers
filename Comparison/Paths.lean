/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Steps

/-! Observations include every post-store, even repeated stores, plus the status at the cut.
No observation is manufactured for a missing instruction or any other stuck state. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

structure View (A : Type) where
  step : A → A → Prop
  store : A → ConcreteStore
  terminal : A → Prop

def king (p : King1976.Program) : View ConcreteConfig :=
  ⟨KStep p, ConcreteConfig.store, fun c => p c.label = some .halt⟩

def ifm : View IC := ⟨CStep While.spec, fun c => c.store, fun c => c.prog = .stop⟩

def fac : View FC := ⟨Basic.CStep, fun c => c.store, fun c => c.code = []⟩

inductive Status where
  | running
  | halted

variable {A : Type} {V : View A} {x y : A} {xs : List ConcreteStore} {b : Status}

def At (V : View A) (x : A) : Status → Prop
  | .running => ∃ y, V.step x y
  | .halted => V.terminal x

/-- `Path` only packages a list of edges of the indicated native relation. -/
def Observed (V : View A) (x : A) (xs : List ConcreteStore) (b : Status) : Prop :=
  ∃ ys, Path V.step x ys ∧ ys.map V.store = xs ∧ At V (ys.getLastD x) b

theorem observed_nil : Observed V x [] b ↔ At V x b := by
  constructor
  · rintro ⟨ys, _, he, last⟩
    cases ys
    · exact last
    · contradiction
  · exact fun h => ⟨[], .nil _, rfl, h⟩

theorem observed_cons {w : ConcreteStore} :
    Observed V x (w :: xs) b ↔ ∃ y, V.step x y ∧ V.store y = w ∧ Observed V y xs b := by
  constructor
  · rintro ⟨ys, path, eq, last⟩
    cases path with
    | nil => contradiction
    | cons step tail =>
      obtain ⟨rfl, e⟩ := List.cons.inj eq
      rw [List.getLastD_cons] at last
      exact ⟨_, step, rfl, _, tail, e, last⟩
  · rintro ⟨y, step, rfl, ys, path, rfl, last⟩
    exact ⟨_ :: ys, .cons step path, rfl, by rwa [List.getLastD_cons]⟩

private theorem fixed {w : ConcreteStore} (step : V.step x y)
    (det : ∀ {z}, V.step x z → y = z) :
    Observed V x (w :: xs) b ↔ V.store y = w ∧ Observed V y xs b := by
  rw [observed_cons]
  constructor
  · rintro ⟨z, edge, h⟩
    exact (det edge).symm ▸ h
  · exact fun h => ⟨_, step, h⟩

variable {p : King1976.Program} {k : Label} {u : ConcreteConfig} {i : IC} {f : FC}

theorem stores (h : Linked p k u i f) :
    (king p).store u = ifm.store i ∧ (king p).store u = fac.store f := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem endK {u : ConcreteConfig} (h : (king p).terminal u) : ¬ ∃ z, KStep p u z := by
  change p u.label = some .halt at h
  simp [KStep, concreteStep, h]

theorem endI {i : IC} (h : ifm.terminal i) : ¬ ∃ z, CStep While.spec i z := by
  change i.prog = .stop at h
  rintro ⟨_, en, _⟩
  rw [h] at en
  exact en

theorem endF {f : FC} (h : fac.terminal f) : ¬ ∃ z, Basic.CStep f z := by
  obtain ⟨q, v⟩ := f
  change q = [] at h
  subst q
  rintro ⟨_, e⟩
  cases e

theorem statuses (halt : p k = some .halt) (h : Linked p k u i f) (b : Status) :
    (At (king p) u b ↔ At ifm i b) ∧ (At (king p) u b ↔ At fac f b) := by
  cases h with
  | done v =>
    cases b
    · exact ⟨iff_of_false (endK halt) (endI rfl), iff_of_false (endK halt) (endF rfl)⟩
    · exact ⟨iff_of_true halt rfl, iff_of_true halt rfl⟩
  | active l v =>
    obtain ⟨_, _, _, a, c, d, _⟩ := advance l v
    cases b
    · exact ⟨iff_of_true ⟨_, a⟩ ⟨_, c⟩, iff_of_true ⟨_, a⟩ ⟨_, d⟩⟩
    · have k' := fun t => endK t ⟨_, a⟩
      exact ⟨iff_of_false k' (fun t => endI t ⟨_, c⟩),
        iff_of_false k' (fun t => endF t ⟨_, d⟩)⟩

private theorem finished {w : ConcreteStore} (h : ¬ ∃ z, V.step x z) :
    ¬ Observed V x (w :: xs) b := by
  rw [observed_cons]
  exact fun ⟨y, e, _⟩ => h ⟨y, e⟩

/-- In all directions. In particular the empty path and arbitrary finite loop prefixes
are covered, and a longer path cannot silently stutter at a final configuration. -/
theorem finite_agreement (halt : p k = some .halt) (h : Linked p k u i f)
    (xs : List ConcreteStore) (b : Status) :
    (Observed (king p) u xs b ↔ Observed ifm i xs b) ∧
    (Observed (king p) u xs b ↔ Observed fac f xs b) := by
  induction xs generalizing u i f with
  | nil => simp only [observed_nil]; exact statuses halt h b
  | cons w xs ih =>
    cases h with
    | done v =>
      have nk := finished (V := king p) (x := ⟨v,k⟩) (w := w) (xs := xs) (b := b) (endK halt)
      exact ⟨iff_of_false nk (finished (endI rfl)), iff_of_false nk (finished (endF rfl))⟩
    | active l v =>
      obtain ⟨u', i', f', a, c, d, h'⟩ := advance l v
      rw [fixed (V := king p) a (detK a), fixed (V := ifm) c (deterministic c),
        fixed (V := fac) d (detF d), ← (stores h').1, ← (stores h').2]
      exact ⟨and_congr_right' (ih h').1, and_congr_right' (ih h').2⟩

end Comparison
