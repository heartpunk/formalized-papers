module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation proves finite choice and
enumerates products of finite sets. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.arxiv_2606_21698

/-- Extend a tuple by placing a new value at index zero. -/
private def prepend {n : Nat} {A : Type} (a : A) (f : Fin n → A) : Fin (n + 1) → A :=
  Fin.cases (motive := fun _ => A) a f

/-- Choose one witness per coordinate of a finite tuple by induction on its length. -/
theorem choose_fin {n : Nat} {A : Type} (P : Fin n → A → Prop)
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin n → A, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨prepend a f, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact hf j

/-- Enumerate a finite Cartesian product by pairing every head with every possible tail. -/
theorem finite_product {n : Nat} {A : Type} (P : Fin n → A → Prop)
    (h : ∀ i, ∃ l : List A, ∀ a, a ∈ l ↔ P i a) :
    ∃ l : List (Fin n → A), ∀ f, f ∈ l ↔ ∀ i, P i (f i) := by
  induction n with
  | zero =>
    refine ⟨[Fin.elim0], fun f => ?_⟩
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro _
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨xs, hxs⟩ := h 0
    obtain ⟨fs, hfs⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨xs.flatMap (fun a => fs.map (prepend a)), fun f => ?_⟩
    simp only [List.mem_flatMap, List.mem_map, hxs, hfs]
    constructor
    · rintro ⟨a, ha, g, hg, rfl⟩ i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact hg j
    · intro hf
      refine ⟨f 0, hf 0, fun i => f i.succ, fun i => hf i.succ, ?_⟩
      funext i
      cases i using Fin.cases <;> rfl

end Papers.arxiv_2606_21698
