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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Regular

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## §§5–6. Symbolic traces, residuality and intersection -/

/-- A symbolic trace, modulo associativity and units of concatenation. -/
abbrev Path (W E : Type) := List (Lit W E)

variable {W E : Type}

/-- A concrete word matches its sequence of event qualifiers at a single valuation. -/
@[expose] def Accept : Path W E → W → List E → Prop
  | [], _, w => w = []
  | _ :: _, _, [] => False
  | l :: p, σ, e :: w => l σ e ∧ Accept p σ w

variable {p q : Path W E} {σ : W} {w : List E}

/-- All represented words have the same length, even under different valuations. -/
theorem Accept.length (h : Accept p σ w) : p.length = w.length := by
  induction p generalizing w with
  | nil => cases h; rfl
  | cons l p ih =>
    cases w with
    | nil => cases h
    | cons e w => exact congrArg Nat.succ (ih h.2)

/-- Symbolic concatenation denotes language concatenation. -/
theorem accept_append :
    Accept (p ++ q) σ w ↔ SeqLang (Accept p σ) (Accept q σ) w := by
  induction p generalizing w with
  | nil =>
    constructor
    · exact fun h => ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨a, b, rfl, ha, hb⟩
      cases ha
      exact hb
  | cons l p ih =>
    cases w with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨a, b, h, ha, hb⟩
        cases a with
        | nil => cases ha
        | cons => cases h
    | cons e w =>
      rw [List.cons_append, Accept, ih, SeqLang.uncons]
      simp [Accept, SeqLang, and_left_comm, and_comm, exists_and_left]

/-- Append two accepted words, preserving their valuation. -/
theorem Accept.append {u : List E} (h : Accept p σ w) (k : Accept q σ u) :
    Accept (p ++ q) σ (w ++ u) :=
  accept_append.mpr ⟨w, u, rfl, h, k⟩

/-- Pairwise conjunction, used only for compatible lengths. -/
@[expose] def intersect (p q : Path W E) : Path W E :=
  List.zipWith (fun l k σ e => l σ e ∧ k σ e) p q

/-- The premise of DAdmit or DAppend specifying its exact trace conjunction. -/
@[expose] def Conj (p q t : Path W E) : Prop :=
  ∀ σ w, Accept t σ w ↔ Accept p σ w ∧ Accept q σ w

/-- Section 6, last equations. Pairwise event conjunction computes trace conjunction. -/
theorem intersect_correct (h : p.length = q.length) : Conj p q (intersect p q) := by
  intro σ w
  induction p generalizing q w with
  | nil =>
    cases q <;> simp_all [Accept, intersect]
  | cons l p ih =>
    cases q with
    | nil => cases h
    | cons k q =>
      cases w with
      | nil => simp [intersect, Accept]
      | cons e w =>
        have eq := ih (q := q) (Nat.succ.inj h) w
        simp only [intersect, List.zipWith_cons_cons, Accept] at eq ⊢
        rw [eq]
        exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩,
          fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- Definition 5.1 specialized to a symbolic trace on the left. -/
@[expose] def Sub (p : Path W E) (r : RE W E) : Prop :=
  ∀ σ w, Accept p σ w → r.lang σ w

/-- Definition 4.2 for the derivative semantics. -/
@[expose] def Reachable (φ : W → Prop) (p : Path W E) : Prop :=
  ∃ σ w, φ σ ∧ Accept p σ w

/-- Definition 5.5. Equality of derivatives is equality of residual languages.
The relation does not prescribe the result at valuations where the path has no model. -/
@[expose] def Derivative (p : Path W E) (r t : RE W E) : Prop :=
  ∀ σ w, Accept p σ w → ∀ u, t.lang σ u ↔ r.lang σ (w ++ u)

/-- Definition 5.4. A prefix must have a uniform symbolic derivative. -/
@[expose] def IsPrefix (p : Path W E) (r : RE W E) : Prop :=
  ∃ t, Derivative p r t

namespace Derivative

variable {r s t : RE W E}

/-- Equivalence with Definition 5.5 phrased with concrete derivatives. -/
theorem quotients :
    Derivative p r t ↔
      ∀ σ w, Accept p σ w → ∀ u, t.lang σ u ↔ (RE.deriv σ w r).lang σ u := by
  simp only [Derivative, RE.deriv_correct]

/-- Empty prefix. -/
theorem eps (r : RE W E) : Derivative [] r r := by
  intro σ w h
  cases h
  exact fun _ => Iff.rfl

/-- Concatenated prefixes compose left quotients. -/
theorem append (d : Derivative p r s) (f : Derivative q s t) :
    Derivative (p ++ q) r t := by
  intro σ w h u
  obtain ⟨a, b, rfl, ha, hb⟩ := accept_append.mp h
  rw [f σ b hb, d σ a ha, List.append_assoc]

/-- Restricting the set of represented traces preserves the derivative. -/
theorem restrict (d : Derivative p r t) (h : ∀ σ w, Accept q σ w → Accept p σ w) :
    Derivative q r t :=
  fun σ w hw => d σ w (h σ w hw)

/-- Corollary 5.6. Residuality holds without a feasibility premise. -/
theorem residual (d : Derivative p r t) {u : List E} (h : Accept p σ w)
    (k : t.lang σ u) : r.lang σ (w ++ u) :=
  (d σ w h u).mp k

/-- All realizations of a prefix have the same acceptance bit. -/
theorem test (d : Derivative p r t) (h : Accept p σ w) :
    t.nu = true ↔ r.lang σ w := by
  rw [RE.nullable _ σ, d σ w h, List.append_nil]

/-- Corrected Corollary 5.8 with an explicit witness for the reverse directions. -/
theorem nullable_iff (d : Derivative p r t) (h : Accept p σ w) :
    (Sub p r ↔ t.nu = true) ∧ (Sub p r.neg ↔ ¬ t.nu = true) := by
  constructor
  · exact ⟨fun k => (d.test h).mpr (k _ _ h), fun k _ _ l => (d.test l).mp k⟩
  · exact ⟨fun k b => k _ _ h ((d.test h).mp b), fun k _ _ l b => k ((d.test l).mpr b)⟩

end Derivative

/-- Page 23. Length of a shortest prefix leading to the empty residual, when one exists. -/
@[expose] def DistToDead (r : RE W E) (n : Nat) : Prop :=
  (∃ p, Derivative p r .zero ∧ p.length = n) ∧
    ∀ q, Derivative q r .zero → n ≤ q.length

/-- Definition 5.5 constrains no residual on a path with no realization. -/
theorem Derivative.impossible (r t : RE W E) :
    Derivative [fun _ _ => False] r t := by
  intro σ w h
  cases w with
  | nil => cases h
  | cons => exact h.1.elim

namespace DistToDead

variable {r : RE W E}

/-- Page 50:23, using the unrestricted prefixes of Definitions 5.4–5.5.
The impossible literal gives a uniform upper bound even for a universal language. -/
theorem le_one {n : Nat} (d : DistToDead r n) : n ≤ 1 :=
  d.2 _ (Derivative.impossible r .zero)

/-- The empty prefix admits every valuation and leaves the language unchanged. -/
theorem zero_iff : DistToDead r 0 ↔ r.Equiv .zero := by
  constructor
  · rintro ⟨⟨p, d, h⟩, _⟩
    have e := List.eq_nil_of_length_eq_zero h
    subst p
    exact fun σ w => (d σ [] rfl w).symm
  · intro h
    refine ⟨⟨[], ?_, rfl⟩, fun _ _ => Nat.zero_le _⟩
    intro σ w hw u
    cases hw
    exact (h σ u).symm

/-- Characterize distance one without deciding emptiness of arbitrary predicates. -/
theorem one_iff : DistToDead r 1 ↔ ¬ r.Equiv .zero := by
  constructor
  · intro d h
    obtain ⟨⟨p, k, e⟩, _⟩ := zero_iff.mpr h
    have j := d.2 p k
    rw [e] at j
    exact Nat.not_succ_le_zero 0 j
  · intro h
    refine ⟨⟨_, Derivative.impossible r .zero, rfl⟩, ?_⟩
    intro q k
    cases q with
    | nil => exact (h (zero_iff.mp ⟨⟨[], k, rfl⟩, fun _ _ => Nat.zero_le _⟩)).elim
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)

/-- A concrete separation from graph search over realizable words. The universal
language has distance one, yet no reachable path can give it an empty residual. -/
theorem universal (σ : W) :
    DistToDead (RE.zero.neg : RE W E) 1 ∧
      ∀ p : Path W E, Reachable (fun _ => True) p → ¬ Derivative p RE.zero.neg .zero := by
  refine ⟨one_iff.mpr (fun h => (h σ []).mp (fun a => a)), ?_⟩
  rintro p ⟨τ, w, _, hw⟩ d
  exact (d τ w hw []).mpr (fun a => a)

end DistToDead

/-- A separate reading of the p. 23 minimum. Require a concrete realization
both for the witness and for every competing path. The residual must still
be empty for every realization, as in Definition 5.5. -/
@[expose] def ReachableDistToDead (r : RE W E) (n : Nat) : Prop :=
  (∃ p, Reachable (fun _ => True) p ∧ Derivative p r .zero ∧ p.length = n) ∧
    ∀ q, Reachable (fun _ => True) q → Derivative q r .zero → n ≤ q.length

namespace ReachableDistToDead

/-- For a universal language the restricted minimum does not exist. -/
theorem universal (n : Nat) : ¬ ReachableDistToDead (RE.zero.neg : RE W E) n := by
  rintro ⟨⟨p, ⟨σ, w, _, h⟩, d, _⟩, _⟩
  exact (DistToDead.universal σ).2 p ⟨σ, w, trivial, h⟩ d

/-- A language accepting precisely one event can be completed after zero
or one events. Two events kill it. This exceeds the printed upper bound. -/
theorem two (σ : W) (e : E) : ReachableDistToDead (RE.anyEvent : RE W E) 2 := by
  let p : Path W E := [fun _ _ => True, fun _ _ => True]
  refine ⟨⟨p, ⟨σ, [e, e], trivial, trivial, trivial, rfl⟩, ?_, rfl⟩, ?_⟩
  · intro τ w h u
    cases w with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | nil => exact h.2.elim
      | cons =>
        refine ⟨False.elim, ?_⟩
        rintro ⟨_, eq, _⟩
        cases eq
  · rintro q ⟨τ, w, _, h⟩ d
    rw [h.length]
    cases w with
    | nil => exact False.elim ((d τ [] h [e]).mpr ⟨e, rfl, trivial⟩)
    | cons x xs =>
      cases xs with
      | nil => exact False.elim ((d τ [x] h []).mpr ⟨x, rfl, trivial⟩)
      | cons => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

end ReachableDistToDead

/-- Corollary 5.8 as printed fails for the legal event ⊥. Both inclusions hold. -/
theorem empty_prefix :
    ∃ (p : Path Unit Unit) (r t : RE Unit Unit),
      Derivative p r t ∧ Sub p r ∧ Sub p r.neg ∧ ¬ t.nu = true := by
  let p : Path Unit Unit := [fun _ _ => False]
  have h : ∀ σ w, ¬ Accept p σ w := by
    intro σ w
    cases w <;> simp [p, Accept]
  exact ⟨p, .zero, .zero, fun σ w a => (h σ w a).elim,
    fun σ w a => (h σ w a).elim, fun σ w a => (h σ w a).elim, by decide⟩

end Papers.derivative_guided_symbolic_execution
