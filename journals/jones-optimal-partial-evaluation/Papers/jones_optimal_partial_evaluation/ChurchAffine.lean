module

public import Papers.jones_optimal_partial_evaluation.AnnotationProof
public import Papers.jones_optimal_partial_evaluation.Church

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
open Mode A

/-- Figure 24 with the two handler variables at k+1 and k. -/
@[expose] def quoteBody (k : Nat) : A → A
  | var m i => var m (if i < k then i else i+2)
  | lam m b => app (var many (k+1)) (lam m (quoteBody (k+1) b))
  | app f x => app (app (var many k) (quoteBody k f)) (quoteBody k x)

/-- The two unlimited handlers used in Appendix C.1. -/
@[expose] def quoteA (a : A) := lam many (lam many (quoteBody 0 a))

/-- Affine identity, which can contract against arbitrary syntax. -/
@[expose] def ident := lam one (var one 0)

/-- Interpreter in Figure 24. -/
@[expose] def unquoteA := lam one (app (app (var one 0) ident) ident)

theorem erase_quoteBody (a : A) (k : Nat) :
    erase (quoteBody k a) = Church.pre k (erase a) := by
  induction a generalizing k <;> simp_all [erase, quoteBody, Church.pre, call]

theorem erase_quoteA (a : A) : erase (quoteA a) = Church.rep (erase a) := by
  simp [quoteA, erase, Church.rep, erase_quoteBody]

theorem pre_wf {g s a} (h : WF g s a) (k : Nat) (d : List Nat)
    (le : ∀ i, i ∈ g → i < k) (sub : ∀ i, i ∈ g → i ∈ d)
    (slots : k ∈ d ∧ k+1 ∈ d) (small : ∀ i, s = some i → i < k) :
    WF d s (quoteBody k a) := by
  induction h generalizing d k with
  | ordinary e =>
    simp only [quoteBody, ite_eq_left (le _ e)]
    exact .ordinary (sub _ e)
  | affine =>
    simp only [quoteBody, ite_eq_left (small _ rfl)]
    exact .affine
  | apply r _ _ ih jh =>
    cases r with
    | left =>
      exact .apply (.left _) (.apply (.right _) (.ordinary slots.1)
        (ih k d le sub slots small)) (jh k d le sub slots (by simp))
    | right =>
      exact .apply (.right _) (.apply (.left none) (.ordinary slots.1)
        (ih k d le sub slots (by simp))) (jh k d le sub slots small)
  | unlimited _ ih =>
    refine .apply (.right _) (.ordinary slots.2) (.unlimited (ih (k+1) _ ?_ ?_ ?_ (by simp)))
    · intro i e
      rcases List.mem_cons.mp e with rfl | h
      · omega
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (le _ hx)
    · intro i e
      rcases List.mem_cons.mp e with rfl | h
      · simp
      obtain ⟨_, hx, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, sub _ hx, rfl⟩)
    · exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, slots.1, rfl⟩),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, slots.2, rfl⟩)⟩
  | linear _ ih =>
    refine .apply (.right _) (.ordinary slots.2) (.linear (ih (k+1) _ ?_ ?_ ?_ (by simp)))
    · intro i h
      obtain ⟨_, e, rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (le _ e)
    · intro i h
      obtain ⟨_, e, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨_, sub _ e, rfl⟩
    · exact ⟨List.mem_map.mpr ⟨_, slots.1, rfl⟩, List.mem_map.mpr ⟨_, slots.2, rfl⟩⟩

/-- C.1. -/
theorem body_wf {a} (h : WF [] none a) : WF [0, 1] none (quoteBody 0 a) :=
  pre_wf h 0 _ (by simp) (by simp) (by simp) (by simp)

/-- C.2. -/
theorem quote_wf {a} (h : WF [] none a) : WF [] none (quoteA a) :=
  .unlimited (.unlimited (body_wf h))

/-- C.3. -/
theorem unquote_wf : WF [] none unquoteA :=
  .linear (.apply (.left _) (.apply (.left _) .affine (.linear .affine)) (.linear .affine))

/-- The handler modes may change under maximal annotation. -/
inductive Quoted : Nat → A → A → Prop where
  | var (k i m) : Quoted k (.var m i) (.var m (if i < k then i else i+2))
  | lam {k a b m} (l) : Quoted (k+1) a b →
      Quoted k (.lam m a) (.app (.var l (k+1)) (.lam m b))
  | app {k a b c d} (l) : Quoted k a c → Quoted k b d →
      Quoted k (.app a b) (.app (.app (.var l k) c) d)

theorem quoted (a : A) (k : Nat) : Quoted k a (quoteBody k a) := by
  induction a generalizing k with
  | var => exact .var _ _ _
  | lam _ _ ih => exact .lam _ (ih _)
  | app _ _ ih jh => exact .app _ (ih k) (jh k)

/-- C.4, allowing either mode for each handler occurrence. -/
theorem decode {k a q} (h : Quoted k a q) :
    Red (plug k ident (plug (k+1) ident q)) a := by
  have hi : lift 0 ident = ident := rfl
  induction h with
  | var k i m =>
    by_cases h : i < k
    · simp [plug, h, show i < k+1 by omega, Red.refl]
    · simp [plug, h, show ¬i+2 < k+1 by omega, show i+2 ≠ k+1 by omega,
        show ¬i+1 < k by omega, show i+1 ≠ k by omega, Red.refl]
  | @lam k a b m l _ ih =>
    have si : plug k ident ident = ident := by simp [ident, plug]
    simp only [plug, hi, Nat.lt_irrefl, ↓reduceIte, si]
    exact .cons (.affine _ _) (ih.map (lam m) SSR.under)
  | app _ _ _ ih jh =>
    simp only [plug, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]
    exact .cons (.left (.affine _ _)) (ih.both jh)

end Affine

end Papers.jones_optimal_partial_evaluation
