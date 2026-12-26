module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.Query

public section

namespace Papers.derivative_guided_symbolic_execution.Bounded

/-! HATch srlexec/deriv.ml:285–299 enumerates paths in breadth-first order.
The edge producer fixes both the allowed transitions and their order. Keep
the atom labels symbolic, including when many events fit the same atom. -/

variable {S L : Type}

/-- At each path endpoint choose one outgoing edge, retaining every alternative. -/
@[expose] def advance (edges : S → List (L × S)) (xs : List (List L × S)) :
    List (List L × S) :=
  xs.flatMap fun (p, s) => (edges s).map fun (a, u) => (p ++ [a], u)

/-- Once the frontier is empty, every further advance is empty. -/
theorem exhausted (edges : S → List (L × S)) : advance edges [] = [] := rfl

/-- The last frontier and the selected paths through a given depth. -/
@[expose] def levels (edges : S → List (L × S)) (start : S) (low : Nat) :
    Nat → List (List L × S) × List (List L × S)
  | 0 =>
    let seed := [([], start)]
    (seed, if low = 0 then seed else [])
  | n + 1 =>
    let (xs, ys) := levels edges start low n
    let zs := advance edges xs
    (zs, if low ≤ n + 1 then ys ++ zs else ys)

/-- Inclusive for both endpoints, including zero. A negative upper bound
returns no path, as in the signed command-line flag. -/
@[expose] def enumerate (edges : S → List (L × S)) (start : S) (low high : Int) :
    List (List L × S) :=
  if high < 0 then [] else (levels edges start low.toNat high.toNat).2

/-- The graph relation does not refer to a search budget. -/
inductive Walk (edges : S → List (L × S)) (start : S) : List L → S → Prop where
  | nil : Walk edges start [] start
  | snoc {p s a t} (prev : Walk edges start p s) (step : (a, t) ∈ edges s) :
      Walk edges start (p ++ [a]) t

variable {edges : S → List (L × S)} {start : S} {p : List L} {t : S}

/-- Each frontier is exactly one depth. -/
theorem frontier (low n : Nat) :
    (p, t) ∈ (levels edges start low n).1 ↔ Walk edges start p t ∧ p.length = n := by
  induction n generalizing p t with
  | zero =>
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨.nil, rfl⟩
    · rintro ⟨h, k⟩
      cases h with
      | nil => exact List.mem_singleton_self _
      | snoc => simp at k
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨⟨q, s⟩, hq, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨a, r⟩, hr, eq⟩ := List.mem_map.mp ha
      cases eq
      obtain ⟨w, len⟩ := ih.mp hq
      exact ⟨.snoc w hr, by simp [len]⟩
    · rintro ⟨h, k⟩
      cases h with
      | nil => cases k
      | @snoc q s a r w e =>
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_one,
          Nat.succ.injEq] at k
        exact List.mem_flatMap.mpr ⟨(q, s), ih.mpr ⟨w, k⟩,
          List.mem_map.mpr ⟨(a, t), e, rfl⟩⟩

/-- The accumulated output has neither a lower-bound nor an upper-bound off-by-one. -/
theorem selected (low n : Nat) :
    (p, t) ∈ (levels edges start low n).2 ↔
      Walk edges start p t ∧ low ≤ p.length ∧ p.length ≤ n := by
  induction n with
  | zero =>
    by_cases h : low = 0
    · rw [show (levels edges start low 0).2 = (levels edges start low 0).1 by
        simp [levels, h], frontier]
      simp [h]
    · simp only [levels, ite_eq_right h, List.not_mem_nil]
      constructor
      · intro k
        cases k
      · rintro ⟨_, l, u⟩
        omega
  | succ n ih =>
    have step : (levels edges start low (n + 1)).2 =
        if low ≤ n + 1 then (levels edges start low n).2 ++ (levels edges start low (n + 1)).1
        else (levels edges start low n).2 := rfl
    rw [step]
    split
    · rw [List.mem_append, ih, frontier]
      constructor
      · rintro (⟨w, h, k⟩ | ⟨w, k⟩) <;> exact ⟨w, by omega, by omega⟩
      · rintro ⟨w, h, k⟩
        by_cases small : p.length ≤ n
        · exact .inl ⟨w, h, small⟩
        · exact .inr ⟨w, by omega⟩
    · rw [ih]
      constructor <;> rintro ⟨w, h, k⟩ <;> exact ⟨w, h, by omega⟩

/-- Exact path membership for signed bounds. -/
theorem mem_iff (low high : Int) :
    (p, t) ∈ enumerate edges start low high ↔
      Walk edges start p t ∧ low ≤ (p.length : Int) ∧ (p.length : Int) ≤ high := by
  unfold enumerate
  split
  · rename_i neg
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, h⟩
      exact (Int.not_lt.mpr (Int.le_trans (Int.natCast_nonneg _) h) neg).elim
  · rename_i pos
    rw [selected, Int.le_toNat (Int.not_lt.mp pos)]
    cases low with
    | ofNat l => rw [Int.ofNat_eq_natCast, Int.ofNat_le, Int.toNat_natCast]
    | negSucc l =>
      simp only [Int.toNat_negSucc, Nat.zero_le,
        Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero l)) (Int.natCast_nonneg p.length)]

end Papers.derivative_guided_symbolic_execution.Bounded
