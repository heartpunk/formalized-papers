/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.Symbolic

/-! Forget the intermediate observations to recover the three papers' terminal results. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

variable {A : Type} {R : A → A → Prop} {x y z : A}

private theorem snoc {ys : List A} (path : Path R x ys) (edge : R (ys.getLastD x) z) :
    Path R x (ys ++ [z]) := by
  induction path with
  | nil => exact .cons edge (.nil _)
  | cons e _ ih =>
    rw [List.getLastD_cons] at edge
    exact .cons e (ih edge)

theorem star_iff : Star R x y ↔ ∃ ys, Path R x ys ∧ ys.getLastD x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], .nil _, rfl⟩
    | @tail _ z _ step ih =>
      obtain ⟨ys, path, rfl⟩ := ih
      exact ⟨ys ++ [z], snoc path step, List.getLastD_concat⟩
  · rintro ⟨ys, path, rfl⟩
    suffices ∀ {a : A} {cs}, Path R a cs → Star R x a → Star R x (cs.getLastD a) from
      this path (.refl _)
    intro a cs run
    induction run with
    | nil => exact fun h => h
    | cons step _ ih =>
      rw [List.getLastD_cons]
      exact fun h => ih (.tail h step)

def Result (V : View A) (x : A) (w : ConcreteStore) : Prop :=
  ∃ xs, Observed V x xs .halted ∧ xs.getLastD (V.store x) = w

theorem result_iff {V : View A} {w : ConcreteStore} :
    Result V x w ↔ ∃ ys, Path V.step x ys ∧ V.terminal (ys.getLastD x) ∧
      V.store (ys.getLastD x) = w := by
  constructor
  · rintro ⟨_, ⟨ys, path, rfl, terminal⟩, eq⟩
    rw [List.getLastD_map] at eq
    exact ⟨ys, path, terminal, eq⟩
  · rintro ⟨ys, path, terminal, eq⟩
    exact ⟨_, ⟨ys, path, rfl, terminal⟩, by rwa [List.getLastD_map]⟩

variable {p : King1976.Program} {v w : ConcreteStore} {l k : Label} {a : Code}

private theorem king_run {u : ConcreteConfig} {ys : List ConcreteConfig} :
    (Path (KStep p) u ys ∧ p (ys.getLastD u).label = some .halt ∧ (ys.getLastD u).store = w) ↔
      ∃ z, Run p u ys z ∧ z.store = w := by
  induction ys generalizing u with
  | nil =>
    constructor
    · exact fun h => ⟨_, .halt h.2.1, h.2.2⟩
    · rintro ⟨_, h, eq⟩
      cases h with
      | halt hp => exact ⟨.nil _, hp, eq⟩
  | cons y ys ih =>
    rw [List.getLastD_cons]
    constructor
    · rintro ⟨h, last⟩
      cases h with
      | cons step path =>
        obtain ⟨z, tail, eq⟩ := ih.mp ⟨path, last⟩
        exact ⟨z, .step step tail, eq⟩
    · rintro ⟨_, h, eq⟩
      cases h with
      | step step tail =>
        obtain ⟨path, last⟩ := ih.mpr ⟨_, tail, eq⟩
        exact ⟨.cons step path, last⟩

def KingResult (p : King1976.Program) (l : Label) (v w : ConcreteStore) :=
  ∃ ts z, Leaf p (.init l) ts z ∧ z.pc.eval v = true ∧ (instantiate v z).store = w

theorem king_result : KingResult p l v w ↔ Result (king p) ⟨v, l⟩ w := by
  rw [result_iff]
  constructor
  · rintro ⟨ts, z, h, ok, eq⟩
    exact ⟨ts.map (instantiate v), king_run.mpr ⟨_, (h.realize v ok).2, eq⟩⟩
  · rintro ⟨ys, h⟩
    obtain ⟨u, run, hw⟩ := (king_run (p := p) (u := ⟨v, l⟩) (ys := ys) (w := w)).mp h
    obtain ⟨ts, z, path, ok, _, rfl⟩ := (commutativity l v ys u).mp run
    exact ⟨ts, z, path, ok, hw⟩

def FACResult (a : Code) (v w : ConcreteStore) :=
  ∃ σ φ, Star Basic.SStep (Basic.initial (fCode a)) ⟨[], σ, φ⟩ ∧
    φ.eval v = true ∧ w = Papers.symbolic_execution_formally_explained.after (L := ints) v σ

theorem fac_result : FACResult a v w ↔ Result fac ⟨fCode a, v⟩ w := by
  rw [result_iff]
  constructor
  · rintro ⟨σ, φ, path, good, rfl⟩
    obtain ⟨ys, run, he⟩ := star_iff.mp (Basic.correctness _ _ _ _ _ path good)
    exact ⟨ys, run, by rw [he]; exact ⟨rfl, rfl⟩⟩
  · rintro ⟨ys, run, hc, hw⟩
    apply Basic.completeness (fCode a) [] v w
    apply star_iff.mpr
    exact ⟨ys, run, congrArg₂FC hc hw⟩
where
  congrArg₂FC {c : FC} (hc : fac.terminal c) (hw : fac.store c = w) :
      c = ⟨[], w⟩ := by
    obtain ⟨q, s⟩ := c
    change q = [] at hc
    change s = w at hw
    rw [hc, hw]

def IFMResult (a : Code) (v w : ConcreteStore) :=
  ∃ ys, Path (SStep While.spec) (initial (iCode a)) ys ∧
    Feasible (L := While.lang) v (ys.getLastD (initial (iCode a))) ∧
    realize (L := While.lang) v (ys.getLastD (initial (iCode a))) = ⟨.stop, w⟩

theorem ifm_result : IFMResult a v w ↔ Result ifm ⟨iCode a, v⟩ w := by
  rw [result_iff]
  constructor
  · rintro ⟨ys, path, ok, eq⟩
    refine ⟨_, (correctness While.spec _ _ _ path ok).2.1, ?_⟩
    let read := realize (L := While.lang) v
    change ifm.terminal ((ys.map read).getLastD (read (initial (iCode a)))) ∧
      ifm.store ((ys.map read).getLastD (read (initial (iCode a)))) = w
    unfold read
    rw [List.getLastD_map, eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨cs, path, hc, hw⟩
    obtain ⟨ys, run, good, rfl, _⟩ := completeness While.spec (iCode a) v cs path
    refine ⟨ys, run, good _ List.getLastD_mem_cons, ?_⟩
    let read := realize (L := While.lang) v
    let z := (ys.map read).getLastD (read (initial (iCode a)))
    have h : z = ⟨.stop, w⟩ := by
      change z.prog = .stop at hc
      change z.store = w at hw
      exact (show z = ⟨z.prog, z.store⟩ from rfl).trans (by rw [hc, hw])
    unfold z at h
    rwa [List.getLastD_map] at h

/-- Only terminal outputs are compared here. There is no assertion of termination. -/
theorem terminal_agreement (layout : Layout p a l k) (halt : p k = some .halt)
    (v w : ConcreteStore) :
    (KingResult p l v w ↔ IFMResult a v w) ∧ (KingResult p l v w ↔ FACResult a v w) := by
  rw [king_result, ifm_result, fac_result]
  have eq := fun xs => finite_agreement halt (.active layout v) xs .halted
  exact ⟨exists_congr fun xs => and_congr_left' (eq xs).1,
    exists_congr fun xs => and_congr_left' (eq xs).2⟩

end Comparison
