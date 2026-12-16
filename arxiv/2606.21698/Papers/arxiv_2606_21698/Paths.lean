module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes Corollary 1
using the finite paths of Section 2. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Bisimulation

public section

namespace Papers.arxiv_2606_21698

/-- A path starting at `x` lists each successive configuration in order. The list length
counts transitions, and `xs.getLastD x` is the final configuration even for zero steps. -/
inductive Path {A : Type} (R : A → A → Prop) : A → List A → Prop where
  | nil (x : A) : Path R x []
  | cons {x y : A} {ys : List A} (step : R x y) (rest : Path R y ys) : Path R x (y :: ys)

variable {L : Language} {D : Specification L} {v : State L}

/-- Determinism fixes every configuration once the start and the number of steps are fixed. -/
theorem concrete_path_unique {c : Concrete L} {cs ds : List (Concrete L)}
    (hc : Path (CStep D) c cs) (hd : Path (CStep D) c ds) (len : cs.length = ds.length) :
    cs = ds := by
  induction hc generalizing ds with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons step _ ih =>
    cases hd with
    | nil => contradiction
    | cons next tail =>
      cases deterministic step next
      exact congrArg (List.cons _) (ih tail (Nat.succ.inj len))

/-- Propagate feasibility backwards from the last condition, realizing each symbolic step
at the same initial valuation. This also applies to paths beginning partway through a run. -/
theorem path_correct {x : Symbolic L} {xs : List (Symbolic L)}
    (run : Path (SStep D) x xs) (last : Feasible v (xs.getLastD x)) :
    (∀ z ∈ x :: xs, Feasible v z) ∧ Path (CStep D) (realize v x) (xs.map (realize v)) := by
  induction run with
  | nil x => exact ⟨by simpa using last, .nil _⟩
  | @cons x y ys step _ ih =>
    rw [List.getLastD_cons] at last
    obtain ⟨all, tail⟩ := ih last
    obtain ⟨hx, first⟩ := step_correct step (all y (by simp))
    exact ⟨List.forall_mem_cons.mpr ⟨hx, all⟩, .cons first tail⟩

/-- Starting from any feasible symbolic configuration, lift each concrete step while
preserving its program and store and satisfying every path condition. -/
theorem path_complete {x : Symbolic L} {cs : List (Concrete L)}
    (hx : Feasible v x) (run : Path (CStep D) (realize v x) cs) :
    ∃ xs, Path (SStep D) x xs ∧ (∀ z ∈ x :: xs, Feasible v z) ∧ xs.map (realize v) = cs := by
  induction cs generalizing x with
  | nil => exact ⟨[], .nil x, by simpa using hx, rfl⟩
  | cons c cs ih =>
    cases run with
    | cons step tail =>
      obtain ⟨y, first, hy, rfl⟩ := step_complete hx step
      obtain ⟨ys, rest, all, eq⟩ := ih hy tail
      exact ⟨y :: ys, .cons first rest, List.forall_mem_cons.mpr ⟨hx, all⟩,
        congrArg (List.cons (realize v y)) eq⟩

/-- Corollary 1, correctness. From identity and truth, satisfying the last path condition
selects the unique concrete path of this length, including all intermediate configurations. -/
theorem correctness (D : Specification L) (p : Program L) (v : State L)
    (xs : List (Symbolic L)) (run : Path (SStep D) (initial p) xs)
    (last : Feasible v (xs.getLastD (initial p))) :
    (∀ z ∈ initial p :: xs, Feasible v z) ∧
    Path (CStep D) (start p v) (xs.map (realize v)) ∧
    ∀ cs, Path (CStep D) (start p v) cs → cs.length = xs.length → cs = xs.map (realize v) := by
  obtain ⟨all, concrete⟩ := path_correct run last
  rw [realize_initial] at concrete
  exact ⟨all, concrete, fun _ h len =>
    concrete_path_unique h concrete (len.trans (List.length_map _).symm)⟩

/-- Corollary 1, completeness. Every concrete path has an equally long symbolic path from
identity and truth. The initial state satisfies every condition, including the first. -/
theorem completeness (D : Specification L) (p : Program L) (v : State L)
    (cs : List (Concrete L)) (run : Path (CStep D) (start p v) cs) :
    ∃ xs, Path (SStep D) (initial p) xs ∧ (∀ z ∈ initial p :: xs, Feasible v z) ∧
      xs.map (realize v) = cs ∧ xs.length = cs.length := by
  rw [← realize_initial] at run
  obtain ⟨xs, path, all, rfl⟩ := path_complete (feasible_initial p v) run
  exact ⟨xs, path, all, rfl, (List.length_map _).symm⟩

end Papers.arxiv_2606_21698
