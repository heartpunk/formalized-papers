module

public import Papers.jones_optimal_partial_evaluation.Weak

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Affine
open A Mode

/-- Free indices have no fixed mode. A closed expression checks in every environment. -/
@[expose] def Closed (a : A) := ∀ g, Agrees g a

variable {a b c x z : A} {m : Mode} {p : Bool} {g : List Nat} {s : Option Nat}

theorem WF.agrees (h : WF g s a) (d : Env)
    (hm : ∀ i, i ∈ g → d i = many) (ho : ∀ i, s = some i → d i = one) :
    Agrees d a := by
  induction h generalizing d with
  | ordinary e => exact .var (hm _ e)
  | affine => exact .var (ho _ rfl)
  | apply r _ _ ih jh =>
    cases r with
    | left => exact .app (ih d hm ho) (jh d hm (by simp))
    | right => exact .app (ih d hm (by simp)) (jh d hm ho)
  | unlimited _ ih =>
    apply Agrees.lam
    apply ih _ _ (by simp)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    obtain ⟨_, e, rfl⟩ := List.mem_map.mp hi
    exact hm _ e
  | linear _ ih =>
    apply Agrees.lam
    apply ih
    · intro i hi
      obtain ⟨_, e, rfl⟩ := List.mem_map.mp hi
      exact hm _ e
    · intro i e; cases e; rfl

theorem WF.closed (h : WF [] none a) : Closed a :=
  fun d => h.agrees d (by simp) (by simp)

theorem Closed.left (h : Closed (app a b)) : Closed a := by
  intro d
  cases h d with | app f _ => exact f

theorem Closed.right (h : Closed (app a b)) : Closed b := by
  intro d
  cases h d with | app _ t => exact t

theorem Closed.noVar {i} (h : Closed (var many i)) : False := by
  cases h (fun _ => one) with | var e => cases e

theorem Closed.step (h : Closed a) (r : SSR a b) : Closed b :=
  fun d => r.agrees (h d)

theorem Red.oneStep (h : SSR a b) : Red a b := .cons h (.refl _)

/-- B.11, retaining the body reduction in the value case. -/
theorem toValue (ha : Closed a) (r : SSR a (lam m b)) :
    (∃ p, Weak p a (lam m b)) ∨ ∃ u, a = lam m u ∧ SSR u b := by
  generalize e : lam m b = t at r
  cases r with
  | value => exact .inl ⟨_, .value _ _ _⟩
  | affine => exact .inl ⟨_, .affine _ _⟩
  | variableArg => exact ha.right.noVar.elim
  | under h => cases e; exact .inr ⟨_, rfl, h⟩
  | left | right => cases e

/-- B.13. The optional intervening weak sequence can be absorbed into Red. -/
theorem postpone (ha : Closed a) (r : SSR a b) (w : Weak p b c) :
    ∃ q t, Weak q a t ∧ Red t c := by
  induction r generalizing p c with
  | value => exact ⟨_, _, .value _ _ _, .oneStep w.ssr⟩
  | affine => exact ⟨_, _, .affine _ _, .oneStep w.ssr⟩
  | variableArg => exact ha.right.noVar.elim
  | under => cases w
  | left r ih =>
    cases w with
    | left w =>
      obtain ⟨_, _, h, s⟩ := ih ha.left w
      exact ⟨_, _, .left h, s.map (fun t => app t _) SSR.left⟩
    | right w =>
      rcases toValue ha.left r with ⟨_, h⟩ | ⟨_, rfl, u⟩
      · exact ⟨_, _, .left h, .oneStep (.right w.ssr)⟩
      · exact ⟨_, _, .right w, .oneStep (.left (.under u))⟩
    | value =>
      rcases toValue ha.left r with ⟨_, h⟩ | ⟨_, rfl, u⟩
      · exact ⟨_, _, .left h, .oneStep (.value _ _ _)⟩
      · exact ⟨_, _, .value _ _ _, .oneStep (u.subst_value 0 _ _)⟩
    | affine =>
      rcases toValue ha.left r with ⟨_, h⟩ | ⟨_, rfl, u⟩
      · exact ⟨_, _, .left h, .oneStep (.affine _ _)⟩
      · cases ha.left (fun _ => many) with
        | lam scope =>
          exact ⟨_, _, .affine _ _,
            (u.parallel.subst (.refl _) 0 scope (.affine _)).serial⟩
  | right r ih =>
    cases w with
    | left w => exact ⟨_, _, .left w, .oneStep (.right r)⟩
    | right w =>
      obtain ⟨_, _, h, s⟩ := ih ha.right w
      exact ⟨_, _, .right h, s.map (app _) SSR.right⟩
    | value =>
      rcases toValue ha.right r with ⟨_, h⟩ | ⟨_, rfl, _⟩
      · exact ⟨_, _, .right h, .oneStep (.value _ _ _)⟩
      · exact ⟨_, _, .value _ _ _, r.subst_arg 0 _⟩
    | affine => exact ⟨_, _, .affine _ _, r.subst_arg 0 _⟩

theorem front (ha : Closed a) (r : Red a b) (w : Weak p b c) :
    ∃ q t, Weak q a t ∧ Red t c := by
  induction r with
  | refl => exact ⟨_, _, w, .refl _⟩
  | cons s _ ih =>
    obtain ⟨_, _, h, z⟩ := ih (ha.step s) w
    obtain ⟨_, _, j, k⟩ := postpone ha s h
    exact ⟨_, _, j, k.trans z⟩

/-- Printed B.13 witnesses. The intermediate weak sequence can have length zero. -/
theorem closed_postpone (ha : Closed a) (r : SSR a b) (w : Weak p b c) :
    ∃ t u, Closed t ∧ Closed u ∧ (∃ q, Weak q a t) ∧
      (∃ f n, Prefix f t n u) ∧ Red u c := by
  obtain ⟨q, t, step, rest⟩ := postpone ha r w
  have ht := ha.step step.ssr
  exact ⟨t, t, ht, ht, ⟨q, step⟩, ⟨_, _, .done _⟩, rest⟩

end Affine

end Papers.jones_optimal_partial_evaluation
