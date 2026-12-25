module

public import Papers.jones_optimal_partial_evaluation.Substitution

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

variable {g : Env} {a b c x y : A} {m : Mode}

theorem Arg.next (h : Arg m x) (r : Par x y) : Arg m y := by
  cases h with
  | affine => exact .affine _
  | ordinary => cases r; exact .ordinary _
  | value =>
    obtain ⟨_, rfl, _⟩ := r.invert
    exact .value _ _

private theorem root_triangle (ok : Arg m x)
    (u : ∀ {b}, Par a b → Par b c) (v : ∀ {b}, Par x b → Par b y)
    (ha : Agrees (push m g) a) (h : Par (app (lam m a) x) b) :
    Par b (plug 0 y c) := by
  cases h with
  | refl => exact (u (.refl _)).root (v (.refl _)) ok
  | both f r =>
    obtain ⟨_, rfl, k⟩ := f.invert
    exact (u k).root (v r) (ok.next r)
  | value f r | affine f r =>
    exact (u f).subst (v r) 0 (f.serial.agrees ha) (ok.next r)
  | variableArg i f =>
    exact (u f).subst (v (.refl _)) 0 (f.serial.agrees ha) ok

private theorem classify (f x : A) :
    (∃ m a, f = lam m a ∧ Arg m x) ∨ ¬(∃ m a, f = lam m a ∧ Arg m x) := by
  cases f with
  | var | app => right; simp
  | lam m b =>
    cases m with
    | one => exact .inl ⟨_, _, rfl, .affine _⟩
    | many =>
      cases x with
      | lam => exact .inl ⟨_, _, rfl, .value _ _⟩
      | var m i =>
        cases m with
        | many => exact .inl ⟨_, _, rfl, .ordinary _⟩
        | one => right; rintro ⟨_, _, e, h⟩; cases e; cases h
      | app => right; rintro ⟨_, _, e, h⟩; cases e; cases h

private theorem app_triangle {f z : A}
    (u : ∀ {b}, Par f b → Par b z) (v : ∀ {b}, Par x b → Par b y)
    (ha : Agrees g f) :
    ∃ t, ∀ {b}, Par (app f x) b → Par b t := by
  rcases classify f x with redex | redex
  · obtain ⟨m, a, rfl, ok⟩ := redex
    obtain ⟨c, rfl, _⟩ := (u (.refl _)).invert
    cases ha with
    | lam k =>
      refine ⟨plug 0 y c, fun h => root_triangle ok ?_ v k h⟩
      intro b r
      obtain ⟨_, e, p⟩ := (u (.under r)).invert
      cases e
      exact p
  · refine ⟨app z y, ?_⟩
    intro b h
    cases h with
    | refl => exact .both (u (.refl _)) (v (.refl _))
    | both p q => exact .both (u p) (v q)
    | value => exact (redex ⟨_, _, rfl, .value _ _⟩).elim
    | variableArg => exact (redex ⟨_, _, rfl, .ordinary _⟩).elim
    | affine => exact (redex ⟨_, _, rfl, .affine _⟩).elim

private theorem triangle (ha : Agrees g a) : ∃ t, ∀ {b}, Par a b → Par b t := by
  induction ha with
  | @var g m i _ => exact ⟨var m i, fun h => by cases h; exact .refl _⟩
  | @lam g m a _ ih =>
    obtain ⟨c, u⟩ := ih
    refine ⟨lam m c, ?_⟩
    intro b h
    obtain ⟨_, rfl, r⟩ := h.invert
    exact .under (u r)
  | app f _ ih jh =>
    obtain ⟨_, u⟩ := ih
    obtain ⟨_, v⟩ := jh
    exact app_triangle u v f

/-- Appendix A.7. Both parallel developments can reach a common development. -/
theorem diamond (ha : Agrees g a) (p : Par a b) (q : Par a c) :
    ∃ t, Par b t ∧ Par c t := by
  obtain ⟨t, h⟩ := triangle ha
  exact ⟨t, h p, h q⟩

private theorem strip (ha : Agrees g a) (p : Red a b) (q : Par a c) :
    ∃ t, Par b t ∧ Red c t := by
  induction p generalizing c with
  | refl => exact ⟨_, q, .refl _⟩
  | cons s _ ih =>
    obtain ⟨_, u, v⟩ := diamond ha s.parallel q
    obtain ⟨_, h, k⟩ := ih (s.agrees ha) u
    exact ⟨_, h, v.serial.trans k⟩

/-- Theorem 4.3 with scope agreement alone. -/
theorem confluent (e : Expr g) (p : Red e.raw b) (q : Red e.raw c) :
    ∃ t : Expr g, Red b t.raw ∧ Red c t.raw := by
  have join : ∀ {a b c}, Agrees g a → Red a b → Red a c → ∃ t, Red b t ∧ Red c t := by
    intro a b c h r s
    induction r generalizing c with
    | refl => exact ⟨_, s, .refl _⟩
    | cons u _ ih =>
      obtain ⟨_, v, w⟩ := strip h s u.parallel
      obtain ⟨_, l, k⟩ := ih (u.agrees h) w
      exact ⟨_, l, v.serial.trans k⟩
  obtain ⟨t, h, k⟩ := join e.valid p q
  exact ⟨⟨t, h.agrees (p.agrees e.valid)⟩, h, k⟩

/-- Corollary 4.4 only concerns normal forms that exist. -/
theorem unique (e : Expr g) (p : Red e.raw b) (q : Red e.raw c)
    (nb : ∀ t, ¬ SSR b t) (nc : ∀ t, ¬ SSR c t) : b = c := by
  have same : ∀ {x y}, Red x y → (∀ t, ¬ SSR x t) → x = y := by
    intro x y h n
    cases h with
    | refl => rfl
    | cons s _ => exact (n _ s).elim
  obtain ⟨_, u, v⟩ := confluent e p q
  exact (same u nb).trans (same v nc).symm

end Affine

end Papers.jones_optimal_partial_evaluation
