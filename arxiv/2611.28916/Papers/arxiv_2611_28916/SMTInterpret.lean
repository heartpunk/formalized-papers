module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”,
arXiv:2611.28916v1 (21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the SMT
semantics and encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.SMTSignature

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## Constructor matching and rank interpretation (§5)

The selector laws below are intentionally silent about applying selectors to
values of other constructors. Field positions, ranks and binders share the same
dependent index. Equations are stated at a rank and so include nullary functions.
-/

variable {sig : Signature} {s t : Srt} {ss : List Srt} {A : Structure sig}
  {p : Pattern sig s ss} {Γ : List (List Srt)}

/-- Apply the constructor in a structure to a tuple of field values. -/
@[expose] def Pattern.build (p : Pattern sig s ss) (A : Structure sig)
    (xs : Tuple A.base ss) : domain A.base s :=
  feed ss (A.interp _ _ _ p.ctorRank) xs

/-- The laws imposed on a constructor's tester and selectors by the ADT theory. -/
structure Pattern.Laws (A : Structure sig) (p : Pattern sig s ss) : Prop where
  test : ∀ v, A.interp _ _ _ p.testRank v = true ↔ ∃ xs, p.build A xs = v
  get : ∀ xs i, A.interp _ _ _ (p.getRank i) (p.build A xs) = xs i

/-- Constructor injectivity follows already from the selector equations. -/
theorem Pattern.injective (h : p.Laws A) {xs ys : Tuple A.base ss}
    (eq : p.build A xs = p.build A ys) : xs = ys := by
  funext i
  rw [← h.get xs i, eq, h.get ys i]

/-- Matching a constructor binds its fields in order. -/
theorem match_hit (h : p.Laws A) (θ : Valuation A) (ρ : Locals A.base Γ)
    (x : Term sig Γ s) (b : Term sig (ss :: Γ) t) (next : Term sig Γ t)
    (xs : Tuple A.base ss) (eq : eval A θ ρ x = p.build A xs) :
    eval A θ ρ (.arm p x b next) = eval A θ (push xs ρ) b := by
  have test := (h.test _).mpr ⟨xs, rfl⟩
  have get : (fun i => A.interp _ _ _ (p.getRank i) (p.build A xs)) = xs :=
    funext (h.get xs)
  rw [eval, eq, test, get]
  rfl

/-- A failed test skips the arm independently of selector defaults. -/
theorem match_miss (h : p.Laws A) (θ : Valuation A) (ρ : Locals A.base Γ)
    (x : Term sig Γ s) (b : Term sig (ss :: Γ) t) (next : Term sig Γ t)
    (miss : ∀ xs, p.build A xs ≠ eval A θ ρ x) :
    eval A θ ρ (.arm p x b next) = eval A θ ρ next := by
  have test : A.interp _ _ _ p.testRank (eval A θ ρ x) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨xs, eq⟩ := (h.test _).mp hit
    exact miss xs eq
  rw [eval, test]
  rfl

variable {B : Carriers}

/-- Extend a frame by one argument, preserving every tail position. -/
@[expose] def prepend {a : Srt} (v : domain B a) (xs : Tuple B ss) :
    Tuple B (a :: ss)
  | ⟨0, _⟩ => v
  | ⟨i + 1, hi⟩ => xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- The tuple form of a rank is equivalent to its curried form. -/
@[expose] def curry (ss : List Srt) :
    (Tuple B ss → domain B t) → interpretation B ss t :=
  match ss with
  | [] => fun f => f (fun i => nomatch i)
  | _ :: rest => fun f v => curry rest (fun xs => f (prepend v xs))

/-- Feeding every argument recovers the original tuple function. -/
theorem feed_curry (f : Tuple B ss → domain B t) (xs : Tuple B ss) :
    feed ss (curry ss f) xs = f xs := by
  induction ss with
  | nil =>
    change f _ = f xs
    congr
    funext i
    nomatch i
  | cons a ss ih =>
    simp only [feed, curry, ih]
    congr
    funext i
    rcases i with ⟨_|i, hi⟩ <;> rfl

end Papers.arxiv_2611_28916.SMT
