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

variable {g d : List Nat} {s t : Option Nat} {a b x : A}

/-- B.2 in the more general form of inclusion between unlimited contexts. -/
theorem WF.mono (h : WF g s a) (sub : ∀ i, i ∈ g → i ∈ d) : WF d s a := by
  induction h generalizing d with
  | ordinary e => exact .ordinary (sub _ e)
  | affine => exact .affine
  | apply r _ _ ih jh => exact .apply r (ih sub) (jh sub)
  | unlimited _ ih =>
    apply WF.unlimited
    apply ih
    intro i hi
    simp only [List.mem_cons, List.mem_map] at hi ⊢
    exact hi.imp_right fun ⟨k, hk, e⟩ => ⟨k, sub _ hk, e⟩
  | linear _ ih =>
    apply WF.linear
    apply ih
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨k, sub _ hk, rfl⟩

/-- B.3. -/
theorem WF.spare (h : WF g none a) (t : Option Nat) : WF g t a := by
  generalize hs : (none : Option Nat) = s at h
  induction h with
  | ordinary e => exact .ordinary e
  | affine => contradiction
  | apply r f z ih _ =>
    cases r <;> subst_vars <;> exact .apply (.left t) (ih rfl) z
  | unlimited h => exact .unlimited h
  | linear h => exact .linear h

/-- B.6. A value cannot use the incoming affine variable. -/
theorem WF.value {m} (h : WF g s (lam m a)) : WF g none (lam m a) := by
  cases h with
  | unlimited h => exact .unlimited h
  | linear h => exact .linear h

private theorem succ_mem {i : Nat} (h : i ∈ g) :
    i+1 ∈ g.map Nat.succ := List.mem_map.mpr ⟨i, h, rfl⟩

theorem WF.shifted (h : WF g s a) (k : Nat)
    (mg : ∀ i, i ∈ g → (if i < k then i else i+1) ∈ d)
    (ms : ∀ i, s = some i → t = some (if i < k then i else i+1)) :
    WF d t (lift k a) := by
  induction h generalizing k d t with
  | ordinary e => exact .ordinary (mg _ e)
  | affine => rw [ms _ rfl]; exact .affine
  | apply r _ _ ih jh =>
    cases r with
    | left => exact .apply (.left _) (ih k mg ms) (jh k mg (by simp))
    | right => exact .apply (.right _) (ih k mg (by simp)) (jh k mg ms)
  | unlimited _ ih =>
    apply WF.unlimited
    apply ih (k+1) _ (by simp)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    apply List.mem_cons_of_mem
    have e := succ_mem (mg j hj)
    split at e <;> simp [*, Nat.succ_lt_succ_iff]
  | linear _ ih =>
    apply WF.linear
    apply ih (k+1) _ (by simp)
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have e := succ_mem (mg j hj)
    split at e <;> simp [*, Nat.succ_lt_succ_iff]

private theorem raised (h : WF g none a) : WF (g.map Nat.succ) none (lift 0 a) :=
  h.shifted 0 (fun _ e => succ_mem e) (by simp)

private theorem plug_succ (k i : Nat) (x : A) :
    plug (k+1) (lift 0 x) (var many (i+1)) = lift 0 (plug k x (var many i)) := by
  exact plug_lift (var many i) x (Nat.zero_le k)

/-- Substitution mapped on variables. The affine premise is consumed by only one branch. -/
theorem WF.sub (h : WF g s a) (k : Nat) (x : A)
    (mg : ∀ i, i ∈ g → WF d none (plug k x (var many i)))
    (ms : ∀ i, s = some i → WF d t (plug k x (var one i))) :
    WF d t (plug k x a) := by
  induction h generalizing k x d t with
  | ordinary e => exact (mg _ e).spare _
  | affine => exact ms _ rfl
  | apply r _ _ ih jh =>
    cases r with
    | left => exact .apply (.left _) (ih k x mg ms) (jh k x mg (by simp))
    | right => exact .apply (.right _) (ih k x mg (by simp)) (jh k x mg ms)
  | unlimited _ ih =>
    apply WF.unlimited
    apply ih (k+1) (lift 0 x) _ (by simp)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .ordinary (by simp)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [plug_succ]
    exact (raised (mg j hj)).mono fun _ h => List.mem_cons_of_mem _ h
  | linear _ ih =>
    apply WF.linear
    apply ih (k+1) (lift 0 x)
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      rw [plug_succ]
      exact raised (mg j hj)
    · intro i hi
      cases hi
      exact .affine

/-- B.4 at the innermost binder, with any incoming spare affine slot. -/
theorem WF.ordinary_beta (h : WF (0 :: g.map Nat.succ) none a) (hx : WF g none x) :
    WF g s (plug 0 x a) := by
  apply h.sub 0 x _ (by simp)
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact .ordinary hj

/-- B.5 at the innermost binder. -/
theorem WF.affine_beta (h : WF (g.map Nat.succ) (some 0) a) (hx : WF g s x) :
    WF g s (plug 0 x a) := by
  apply h.sub 0 x
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact .ordinary hj
  · intro i hi
    cases hi
    exact hx

/-- Theorem 4.2. -/
theorem preservation (h : WF g s a) (r : SSR a b) : WF g s b := by
  induction r generalizing g s with
  | value =>
    cases h with
    | apply _ f x => cases f with
      | unlimited e => exact e.ordinary_beta x.value
  | left _ ih => cases h with
    | apply p f x => exact .apply p (ih f) x
  | right _ ih => cases h with
    | apply p f x => exact .apply p f (ih x)
  | affine =>
    cases h with
    | apply p f x => cases f with
      | linear e =>
        cases p with
        | left => exact e.affine_beta (x.spare _)
        | right => exact e.affine_beta x
  | variableArg =>
    cases h with
    | apply _ f x => cases f with
      | unlimited e => cases x with
        | ordinary v => exact e.ordinary_beta (.ordinary v)
  | under _ ih =>
    cases h with
    | unlimited e => exact .unlimited (ih e)
    | linear e => exact .linear (ih e)

end Affine

end Papers.jones_optimal_partial_evaluation
