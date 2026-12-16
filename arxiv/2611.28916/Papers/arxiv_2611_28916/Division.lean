module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EndToEnd

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-! ## Sections 6.3 and 6.6. The running division query -/

/-- The same expression is sent to the encoder at two different contexts. -/
@[expose] def division : Expr :=
  .bin .eq (.bin .div (.var "x") (.var "y")) (.lit (.nat 2))

/-- An empty or uniform type environment for the two operands. -/
@[expose] def divTypes (t : Option Ty) : Ctx :=
  fun x => if x = "x" ∨ x = "y" then t else none

variable {D : Decl} {t : Option Ty}

/-- In the first context both variables use MaybeVal. In the second they use Int. -/
theorem division_typed (D : Decl) (ty : t = none ∨ t = some .nat) :
    Typed D (divTypes t) division .bool := by
  have operand : ∀ x, x = "x" ∨ x = "y" → Typed D (divTypes t) (.var x) .nat := by
    intro x h
    rcases ty with rfl | rfl
    · exact .unknown (by simp [divTypes]) trivial
    · exact .known (by simp [divTypes, h]) trivial (.inl rfl)
  have e : Typed D (divTypes t) (.bin .div (.var "x") (.var "y")) .nat :=
    .bin trivial trivial (operand _ (.inl rfl)) (operand _ (.inr rfl)) (.inl rfl) (.inl rfl)
  exact .bin trivial trivial e (.lit .nat (by intro h; cases h)) (.inr (.inl rfl)) (.inr (.inl rfl))

/-- Across both contexts, any emitted query must satisfy the division side
condition at a corresponding assignment. In particular zero cannot be a witness. -/
theorem division_iff {A : Model} {θ : Env} {ρ : Valuation} {p : Packet} {x y : Nat}
    (hd : Good D) (hm : Satisfies D A) (ht : Models D (divTypes t) θ) (hl : Legal D θ)
    (agree : ∀ z, Enc.Equiv (θ z) (ρ z))
    (hx : θ "x" = some (.nat x)) (hy : θ "y" = some (.nat y))
    (query : encodeAs D (divTypes t) division .bool = some p) :
    Passes D A ρ p ∧ Term.run D A ρ p.body = .rep (.bool true) ↔
      y ≠ 0 ∧ x / y = 2 := by
  rw [← Enc.bool_iff hd hm ht hl agree query]
  have lit : HasType D (.nat 2) .dyn := .dyn .nat
  by_cases zero : y = 0 <;> simp [division, eval, Binary.eval, hx, hy, lit, zero]

/-- Positive and conservative answers can both be obtained for the very same
query. The positive witness is independent of the logical function declarations. -/
theorem division_answers (hd : Good D) (ty : t = none ∨ t = some .nat) :
    checkSat D (oracle (Query.sat D)) (divTypes t) division = .sat ∧
      checkSat D (fun _ => .unknown) (divTypes t) division = .unknown := by
  have typed := division_typed D ty
  let θ : Env := fun z => some (.nat (if z = "x" then 4 else 2))
  have witness : Sat D (divTypes t) division := by
    refine ⟨θ, ?_, ?_, ?_⟩
    · intro z v h
      cases h
      exact .dyn .nat
    · intro z u hu
      unfold divTypes at hu
      split at hu
      · rcases ty with rfl | rfl
        · contradiction
        · cases hu
          exact ⟨_, rfl, .nat⟩
      · contradiction
    · have lit : HasType D (.nat 2) .dyn := .dyn .nat
      simp [Holds, division, eval, θ, Binary.eval, lit]
  have ok : ¬Reject D (divTypes t) division := fun bad => rejected hd bad witness
  obtain ⟨_, existsQuery⟩ := Enc.total typed
  exact ⟨(oracle_iff hd typed).mpr witness, by
    simp [checkSat, decideQuery, ok, translate, existsQuery]⟩

end Papers.arxiv_2611_28916.Check
