/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Paths

/-! The three native symbolic relations are distinct. Relate each to the corresponding
observed paths using its own instantiation and its own test of input feasibility. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

variable {A S : Type}

/-- The valuation has already been fixed. Each instance needs both directions of
the local correspondence, including propagation from a feasible successor. -/
structure Interpretation (V : View A) (S : Type) where
  sym : S → S → Prop
  read : S → A
  valid : S → Prop
  project : ∀ {s t}, sym s t → valid t → valid s ∧ V.step (read s) (read t)
  lift : ∀ {s a}, valid s → V.step (read s) a → ∃ t, sym s t ∧ valid t ∧ read t = a

variable {V : View A} (J : Interpretation V S) {s : S}

theorem project_path {ys : List S} (path : Path J.sym s ys)
    (last : J.valid (ys.getLastD s)) :
    (∀ t ∈ s :: ys, J.valid t) ∧ Path V.step (J.read s) (ys.map J.read) := by
  induction path with
  | nil => exact ⟨by simpa using last, .nil _⟩
  | @cons x y ys edge _ ih =>
    rw [List.getLastD_cons] at last
    obtain ⟨good, tail⟩ := ih last
    obtain ⟨hx, step⟩ := J.project edge (good y (by simp))
    exact ⟨List.forall_mem_cons.mpr ⟨hx, good⟩, .cons step tail⟩

theorem lift_path {cs : List A} (ok : J.valid s) (path : Path V.step (J.read s) cs) :
    ∃ ys, Path J.sym s ys ∧ J.valid (ys.getLastD s) ∧ ys.map J.read = cs := by
  induction cs generalizing s with
  | nil => exact ⟨[], .nil _, ok, rfl⟩
  | cons c cs ih =>
    cases path with
    | cons step tail =>
      obtain ⟨y, edge, hy, rfl⟩ := J.lift ok step
      obtain ⟨ys, rest, good, rfl⟩ := ih hy tail
      exact ⟨y :: ys, .cons edge rest, by rwa [List.getLastD_cons], rfl⟩

/-- The last condition alone suffices. Status is tested on the last realized state.
A raw outgoing symbolic edge may have an unsatisfiable path condition. -/
def SymbolicPath (s : S) (xs : List ConcreteStore) (b : Status) : Prop :=
  ∃ ys, Path J.sym s ys ∧ J.valid (ys.getLastD s) ∧
    (ys.map J.read).map V.store = xs ∧ At V (J.read (ys.getLastD s)) b

theorem realize_path (ok : J.valid s) (xs : List ConcreteStore) (b : Status) :
    SymbolicPath J s xs b ↔ Observed V (J.read s) xs b := by
  constructor
  · rintro ⟨ys, path, good, eq, h⟩
    exact ⟨_, (project_path J path good).2, eq, by rwa [List.getLastD_map]⟩
  · rintro ⟨cs, path, eq, h⟩
    obtain ⟨ys, path', good, rfl⟩ := lift_path J ok path
    exact ⟨ys, path', good, eq, by rwa [List.getLastD_map] at h⟩

def kingSym (p : King1976.Program) (v : ConcreteStore) :
    Interpretation (king p) SymConfig where
  sym s t := t ∈ symbolicStep p s
  read := instantiate v
  valid s := s.pc.eval v = true
  project edge valid :=
    let h := King1976.step_exact _ _ _ v edge valid
    ⟨h.1, h.2.1⟩
  lift {s a} ok step := by
    obtain ⟨t, e, hs, ht, hl⟩ := symbolic_step_sound p s v _ a ⟨rfl, ok, rfl⟩ step
    exact ⟨t, e, ht, by simp [instantiate, hs, hl]⟩

def ifmSym (v : ConcreteStore) : Interpretation ifm (Symbolic While.lang) where
  sym := SStep While.spec
  read := realize v
  valid := Feasible v
  project := step_correct
  lift := step_complete

def facSym (v : ConcreteStore) : Interpretation fac (Basic.Symbolic ints Nat) where
  sym := Basic.SStep
  read := Basic.realize v
  valid s := s.pc.eval v = true
  project := Basic.step_correct
  lift ok step := by
    obtain ⟨y, e, h, eq⟩ := Basic.step_complete step ok
    exact ⟨y, e, h, eq.symm⟩

/-- At a fixed input, feasible symbolic runs agree on the realized post-stores and
status of each finite prefix. The raw symbolic trees can branch differently.
FAC step lemmas retain intermediate stores that the endpoint statements omit. -/
theorem symbolic_agreement {p : King1976.Program} {a : Code} {l k : Label}
    (layout : Layout p a l k) (halt : p k = some .halt)
    (v : ConcreteStore) (xs : List ConcreteStore) (b : Status) :
    (SymbolicPath (kingSym p v) (.init l) xs b ↔
      SymbolicPath (ifmSym v) (initial (iCode a)) xs b) ∧
    (SymbolicPath (kingSym p v) (.init l) xs b ↔
      SymbolicPath (facSym v) (Basic.initial (fCode a)) xs b) := by
  rw [realize_path (kingSym p v) (s := SymConfig.init l) rfl,
    realize_path (ifmSym v) (s := initial (iCode a)) rfl,
    realize_path (facSym v) (s := Basic.initial (fCode a)) rfl]
  exact finite_agreement halt (.active layout v) xs b

end Comparison
