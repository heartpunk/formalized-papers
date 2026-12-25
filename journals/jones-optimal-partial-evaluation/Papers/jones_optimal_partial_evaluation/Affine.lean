module

public import Papers.jones_optimal_partial_evaluation.Calculus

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

/-- Unlimited or affine use, as in Figure 6. -/
inductive Mode where
  | many | one
  deriving DecidableEq

open Mode

/-- Annotated syntax with a common de Bruijn index space. -/
inductive A where
  | var : Mode → Nat → A
  | lam : Mode → A → A
  | app : A → A → A
  deriving DecidableEq

open A

/-- Forget binder and occurrence modes. -/
@[expose] def erase : A → Term
  | var _ i => .var i
  | lam _ b => .lam (erase b)
  | app f x => .app (erase f) (erase x)

/-- Weaken indices at and above the cutoff by one. -/
@[expose] def lift (k : Nat) : A → A
  | var m i => var m (if i < k then i else i+1)
  | lam m b => lam m (lift (k+1) b)
  | app f x => app (lift k f) (lift k x)

/-- Substitute at k, removing the binder and lifting under lambdas. -/
@[expose] def plug (k : Nat) (a : A) : A → A
  | var m i => if i < k then var m i else if i = k then a else var m (i-1)
  | lam m b => lam m (plug (k+1) (lift 0 a) b)
  | app f x => app (plug k a f) (plug k a x)

theorem erase_lift (k : Nat) (e : A) : erase (lift k e) = shift k (erase e) := by
  induction e generalizing k <;> simp_all [erase, lift, shift]

theorem erase_plug (k : Nat) (a e : A) :
    erase (plug k a e) = subst k (erase a) (erase e) := by
  induction e generalizing k a with
  | var => simp only [plug, erase, subst]; split <;> simp_all [erase]; split <;> rfl
  | lam _ _ ih => simp [plug, erase, subst, ih, erase_lift]
  | app _ _ ih jh => simp [plug, erase, subst, ih, jh]

/-- Figure 7, combining rules differing only in the binder mode. -/
inductive Eval : A → A → Prop where
  | contract (m b n a) : Eval (app (lam m b) (lam n a)) (plug 0 (lam n a) b)
  | left {f g x} : Eval f g → Eval (app f x) (app g x)
  | right {x y m b} : Eval x y → Eval (app (lam m b) x) (app (lam m b) y)

/-- Definition 4.1 counts evaluation steps to an abstraction. -/
inductive Cost : A → Nat → Prop where
  | done (m b) : Cost (lam m b) 0
  | step {e f n} : Eval e f → Cost f n → Cost e (n+1)

theorem erase_eval {e f} (h : Eval e f) : CBV (erase e) (erase f) := by
  induction h with
  | contract => rw [erase_plug]; exact .contract _ _
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem reflect_eval {e : A} {t} (h : CBV (erase e) t) :
    ∃ f, Eval e f ∧ erase f = t := by
  induction e generalizing t with
  | var | lam => cases h
  | app f x ih jh =>
    change CBV (.app (erase f) (erase x)) t at h
    generalize ef : erase f = u, ex : erase x = v at h
    cases h with
    | left g =>
      obtain ⟨f', hf, rfl⟩ := ih (ef.symm ▸ g)
      subst_vars; exact ⟨_, .left hf, rfl⟩
    | right g =>
      obtain ⟨x', hx, rfl⟩ := jh (ex.symm ▸ g)
      cases f <;> simp [erase] at ef
      subst_vars
      exact ⟨_, .right hx, rfl⟩
    | contract =>
      cases f <;> simp [erase] at ef
      cases x <;> simp [erase] at ex
      subst_vars
      exact ⟨_, .contract _ _ _ _, erase_plug _ _ _⟩

/-- Lemma 5.1, including both directions of finite termination. -/
theorem cost_iff (e : A) (n : Nat) : Cost e n ↔ TimeCBV (erase e) n := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨_, .done _⟩
    | step h _ ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨b, .step (erase_eval h) hb⟩
  · rintro ⟨b, h⟩
    generalize he : erase e = s at h
    generalize eb : Term.lam b = v at h
    induction h generalizing e with
    | done => rw [← eb] at he; cases e <;> simp [erase] at he; exact .done _ _
    | step g _ ih =>
      subst_vars
      obtain ⟨f, hf, ef⟩ := reflect_eval g
      exact .step hf (ih f ef rfl)

/-- Figure 8. G stores the indices of unlimited variables. -/
inductive Split : Option Nat → Option Nat → Option Nat → Prop where
  | left (s) : Split s none s
  | right (s) : Split none s s

/-- Figure 8 tracks unlimited indices and at most one available affine index. -/
inductive WF : List Nat → Option Nat → A → Prop where
  | ordinary {g s i} : i ∈ g → WF g s (var many i)
  | affine {g i} : WF g (some i) (var one i)
  | apply {g s l r f x} : Split l r s → WF g l f → WF g r x → WF g s (app f x)
  | unlimited {g s b} : WF (0 :: g.map Nat.succ) none b → WF g s (lam many b)
  | linear {g s b} : WF (g.map Nat.succ) (some 0) b → WF g s (lam one b)

/-- Figure 9 in printed rule order, with SSR-6 and SSR-7 combined. -/
inductive SSR : A → A → Prop where
  | value (b m a) : SSR (app (lam many b) (lam m a)) (plug 0 (lam m a) b)
  | left {f g x} : SSR f g → SSR (app f x) (app g x)
  | right {f x y} : SSR x y → SSR (app f x) (app f y)
  | affine (b a) : SSR (app (lam one b) a) (plug 0 a b)
  | variableArg (b i) : SSR (app (lam many b) (var many i)) (plug 0 (var many i) b)
  | under {m b c} : SSR b c → SSR (lam m b) (lam m c)

/-- Reflexive transitive closure of specialization-safe reduction. -/
inductive Red : A → A → Prop where
  | refl (e) : Red e e
  | cons {e f g} : SSR e f → Red f g → Red e g

end Affine

end Papers.jones_optimal_partial_evaluation
