module

public import Papers.jones_optimal_partial_evaluation.Postponement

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

section
variable {a b c x v : A} {p : Bool} {i j n : Nat} {m : Mode}

/-- All weak one-step successors. The affine redex can also evaluate its argument. -/
def successors : A → List A
  | var _ _ | lam _ _ => []
  | app f x =>
    match f with
    | lam m b =>
      let args := (successors x).map (app (lam m b))
      match m, x with
      | one, _ => plug 0 x b :: args
      | many, lam _ _ => plug 0 x b :: args
      | many, _ => args
    | _ => (successors f).map (fun g => app g x)

theorem Weak.mem (h : Weak p a b) : b ∈ successors a := by
  induction h with
  | value | affine => simp [successors]
  | @left _ f g x u ih =>
    cases f with
    | var | lam => cases u
    | app => exact List.mem_map.mpr ⟨g, ih, rfl⟩
  | @right _ x y m b u ih =>
    have e : app (lam m b) y ∈ (successors x).map (app (lam m b)) :=
      List.mem_map.mpr ⟨y, ih, rfl⟩
    cases m <;> cases x <;> simp_all [successors]

theorem of_mem (h : b ∈ successors a) : ∃ q, Weak q a b := by
  induction a generalizing b with
  | var | lam => simp [successors] at h
  | app f x ih jh =>
    cases f with
    | var => simp [successors] at h
    | app =>
      obtain ⟨_, k, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, w⟩ := ih k
      exact ⟨_, .left w⟩
    | lam m e =>
      have right : b ∈ (successors x).map (app (lam m e)) → ∃ q, Weak q (app (lam m e) x) b := by
        intro h
        obtain ⟨_, k, rfl⟩ := List.mem_map.mp h
        obtain ⟨_, w⟩ := jh k
        exact ⟨_, .right w⟩
      cases m with
      | one =>
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, .affine _ _⟩
        · exact right h
      | many =>
        cases x with
        | var | app => exact right h
        | lam =>
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨_, .value _ _ _⟩
          · exact right h
end


/-- Definition B.1. Count precisely the steps which admit weak derivations. -/
inductive Counted : A → Nat → A → Prop where
  | done (e) : Counted e 0 e
  | weak {q a b c n} : Weak q a b → Counted b n c → Counted a (n+1) c
  | strong {a b c n} : SSR a b → (∀ q, ¬ Weak q a b) → Counted b n c → Counted a n c

variable {a b c v : A} {i j n : Nat} {m : Mode}

theorem Red.counted (h : Red a b) : ∃ n, Counted a n b := by
  induction h with
  | refl => exact ⟨_, .done _⟩
  | @cons a b c s _ ih =>
    obtain ⟨_, t⟩ := ih
    by_cases h : b ∈ successors a
    · obtain ⟨_, w⟩ := of_mem h
      exact ⟨_, .weak w t⟩
    · exact ⟨_, .strong s (fun _ w => h w.mem) t⟩

theorem Counted.red (h : Counted a n b) : Red a b := by
  induction h with
  | done => exact .refl _
  | weak w _ ih => exact .cons w.ssr ih
  | strong s _ _ ih => exact .cons s ih

/-- B.12 on the given sequence. -/
theorem Counted.value (h : Counted a 0 (lam m v)) (ha : Closed a) :
    ∃ l u, a = lam l u := by
  generalize he : lam m v = b at h
  generalize hn : 0 = n at h
  induction h with
  | done => exact ⟨_, _, he.symm⟩
  | weak => contradiction
  | strong s neg _ ih =>
    obtain ⟨_, _, rfl⟩ := ih (ha.step s) he hn
    rcases toValue ha s with ⟨_, w⟩ | ⟨_, rfl, _⟩
    · exact (neg _ w).elim
    · exact ⟨_, _, rfl⟩

theorem Counted.append (h : Counted a i b) (r : Counted b j c) :
    Counted a (i+j) c := by
  induction h with
  | done => simpa using r
  | weak w _ ih => rw [Nat.succ_add]; exact .weak w (ih r)
  | strong s neg _ ih => exact .strong s neg (ih r)

/-- Factor a sequence at its first weak step. -/
private theorem factor (h : Counted a n b) (ha : Closed a) :
    n = 0 ∨ ∃ q t k, Weak q a t ∧ Counted t k b ∧ n ≤ k+1 := by
  induction h with
  | done => exact .inl rfl
  | weak w r => exact .inr ⟨_, _, _, w, r, Nat.le_refl _⟩
  | strong s _ _ ih =>
    rcases ih (ha.step s) with e | ⟨_, _, _, w, r, le⟩
    · exact .inl e
    obtain ⟨_, _, u, z⟩ := postpone ha s w
    obtain ⟨_, t⟩ := z.counted
    exact .inr ⟨_, _, _, u, t.append r, by omega⟩

/-- B.17. Pull forward a weak step and recurse on the strictly smaller CBV budget. -/
theorem rearrange (h : WF [] none a) (r : Counted a n b) (t : Trace a i (lam m v)) :
    ∃ q j c, n ≤ j ∧ Prefix q a j c ∧ Counted c 0 b := by
  induction i using Nat.strongRecOn generalizing a n with
  | ind i ih =>
    rcases factor r h.closed with e | ⟨_, _, _, w, z, le⟩
    · subst n; exact ⟨_, _, _, Nat.le_refl _, .done _, r⟩
    obtain ⟨k, hk, run⟩ := w.bound h t
    obtain ⟨_, _, _, hj, u, v⟩ := ih k hk (preservation h w.ssr) z run
    exact ⟨_, _, _, by omega, .step w u, v⟩

end Affine

end Papers.jones_optimal_partial_evaluation
