module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontEngine

public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Recursive and total function verification -/

variable {W S : Type}

/-- Appendix A.3. The initialized store is part of the internal precondition. -/
@[expose] def start (d : Resources S) (f : Spec W S) : Path W S :=
  produce d (fun _ frame => d.empty frame) f.pre

/-- Return evaluation is represented by a partial value, with no value indicating
an evaluation error. The internal postcondition binds the result to ret. -/
abbrev Return (S V : Type) := S → Option V

/-- Internalize a successful external postcondition with no reference to callee locals. -/
@[expose] def bindReturn {V : Type} (ret : Return S V) (Q : W → V → S → Prop) : Posts W S :=
  fun k θ s => k = .ok ∧ ∃ v, ret s = some v ∧ Q θ v s

/-- Extend the specification context, without discarding any old bindings. -/
@[expose] def insertSpec (Γ : Specs W S) (f : Spec W S) : Specs W S :=
  fun a => Γ a ∨ a = f

/-- Appendix A.3. Return definedness is checked before consuming the internal
postcondition. A symbolic expression here is total as syntax and partial at runtime. -/
@[expose] def Verified {V : Type} (e : Engine W S) (g : Guard W S)
    (f : Spec W S) (c : Cmd W S) (ret : Return S V) : Prop :=
  ∀ k flag u, Exec e c (start e.resources f) k flag u → g.keep u →
    k = .ok ∧ Entails u (fun _ t => (ret t).isSome) ∧
      Discharged e.resources g u (f.post .ok)

variable {V : Type} {γ : Impl W S} {Γ : Specs W S} {e : Engine W S} {f : Spec W S}
  {g : Guard W S} {c : Cmd W S} {ret : Return S V} {n : Nat}

/-- Each retained outcome must be successful, hence neither aborting nor missing. -/
theorem Verified.safe (v : Verified e g f c ret) : Safe e c (start e.resources f) := by
  rintro k flag u run ⟨θ, s, h⟩
  obtain ⟨rfl, _⟩ := v _ _ _ run (g.sound h)
  simp

/-- A single step of the depth induction checks the body at depth n using
contract validity below n. -/
theorem Verified.step (v : Verified e g f c ret) (lemmas : ValidLemmas e.lemmas)
    (partialValid : ValidAt γ e.specs n) :
    SL γ (some n) f.pre c f.post ∧
    ∀ θ s k t, f.pre θ s → Run γ (some n) s c k t → k = .ok ∧ (ret t).isSome := by
  have check : ∀ θ s k t, f.pre θ s → Run γ (some n) s c k t →
      k = .ok ∧ (ret t).isSome ∧ f.post k θ t := by
    intro θ s k t h r
    obtain ⟨u, run, m⟩ := ox_indexed partialValid lemmas r (initial.mpr h) v.safe
    obtain ⟨rfl, eval, post⟩ := v _ _ _ run (g.sound m)
    exact ⟨rfl, eval _ _ m, post.entails _ _ m⟩
  constructor
  · intro θ s k t h r
    obtain ⟨rfl, _, post⟩ := check θ s k t h r
    exact ⟨by decide, post⟩
  · intro θ s k t h r
    obtain ⟨rfl, value, _⟩ := check θ s k t h r
    exact ⟨rfl, value⟩

/-- Theorem 4.1. Γ′, including f itself, is used throughout the symbolic execution. -/
theorem recursive_verification (old : Valid γ Γ) (found : γ f.name = some c)
    (ext : e.specs = insertSpec Γ f) (lemmas : ValidLemmas e.lemmas)
    (v : Verified e g f c ret) : Valid γ e.specs := by
  apply valid_iff.mpr
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm a ina
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with lt | rfl
    · exact ih _ lt a ina
    rw [ext] at ina
    rcases ina with member | rfl
    · exact valid_iff.mp old _ m hm a member
    · exact ⟨c, found, (v.step lemmas ih).1⟩

/-- Specializing Theorem 4.1 to an internalized success postcondition gives the
returned value required by the external specification. -/
theorem recursive_return {Q : W → V → S → Prop} (old : Valid γ Γ)
    (found : γ f.name = some c) (ext : e.specs = insertSpec Γ f)
    (lemmas : ValidLemmas e.lemmas) (v : Verified e g f c ret)
    (post : f.post = bindReturn ret Q) {θ : W} {s t : S} {k : Outcome}
    (pre : f.pre θ s) (run : Run γ none s c k t) :
    k = .ok ∧ ∃ x, ret t = some x ∧ Q θ x t := by
  have valid := recursive_verification old found ext lemmas v
  have member : e.specs f := ext.symm ▸ (show insertSpec Γ f f from Or.inr rfl)
  obtain ⟨b, hb, sl⟩ := valid f member
  have eq := Option.some.inj (hb.symm.trans found)
  subst b
  have r := (sl θ s k t pre run).2
  rwa [post] at r

/-- The defined-return condition is an independent consequence, even before
inspecting the postcondition. -/
theorem returns_defined (valid : Valid γ e.specs) (lemmas : ValidLemmas e.lemmas)
    (v : Verified e g f c ret) {θ : W} {s t : S} {k : Outcome}
    (pre : f.pre θ s) (r : Run γ none s c k t) :
    k = .ok ∧ ∃ x, ret t = some x := by
  obtain ⟨n, run⟩ := depth_iff.mp r
  obtain ⟨ok, defined⟩ := (v.step lemmas (valid_iff.mp valid n)).2 θ s k t pre run
  exact ⟨ok, Option.isSome_iff_exists.mp defined⟩

/-- Temporary requirement on total function specifications, indexed by the measure. -/
@[expose] def TermBelow (γ : Impl W S) (Γ : Specs W S) (M : Measure W) (n : Nat) : Prop :=
  ∀ a, Γ a → a.total = true → ∀ θ s, a.pre θ s →
    (a.measured = true → numify (M θ) < n) →
    ∃ b, γ a.name = some b ∧ Terminates γ s b

/-- Total validity of a context with both ordinary and total specifications. -/
@[expose] def TotalValid (γ : Impl W S) (Γ : Specs W S) : Prop :=
  Valid γ Γ ∧ ∀ a, Γ a → a.total = true → ∀ θ s, a.pre θ s →
    ∃ b, γ a.name = some b ∧ Terminates γ s b

/-- Under measured termination every feasible OXT start terminates.
Partial soundness is used to prove this for *all* intermediate results of sequencing. -/
theorem oxt_terminates (mode : e.mode = .oxt) (valid : Valid γ e.specs)
    (lemmas : ValidLemmas e.lemmas) {p : Path W S} {θ : W} {s : S}
    (term : TermBelow γ e.specs e.measure (numify (e.measure θ)))
    (h : p θ s) (safe : Safe e c p) : Terminates γ s c := by
  induction c generalizing s p with
  | prim => exact .prim
  | ghost => exact .ghost
  | seq a b i j =>
    refine .seq (i h safe.first) ?_
    intro q run
    obtain ⟨u, symbolic, model⟩ := ox valid lemmas run h safe.first
    exact j model (safe.second symbolic)
  | branch t a b i j =>
    apply Terminates.branch
    have m : branchPath p t (t s) θ s := ⟨h, rfl⟩
    have next : Safe e (if t s then a else b) (branchPath p t (t s)) :=
      fun _ _ _ r => safe _ _ _ (.branch _ r)
    cases v : t s <;> rw [v] at m next
    · exact j m next
    · exact i m next
  | call a =>
    obtain ⟨mem, pre, checks⟩ := safe.ready h
    obtain ⟨total, dec⟩ := checks mode
    obtain ⟨b, lookup, body⟩ :=
      term _ mem total _ _ (pre _ _ h) (fun mark => (dec mark _ _ h).lt)
    exact .call lookup body

/-- Appendix B.2, remove the temporary proof annotation but keep totality. -/
@[expose] def erase (f : Spec W S) : Spec W S := {f with measured := false}

/-- Theorem B.1. First prove partial validity by depth induction. Then use
induction on the logical measure to obtain termination and erase the annotation. -/
theorem total_verification (old : TotalValid γ Γ) (found : γ f.name = some c)
    (ext : e.specs = insertSpec Γ f) (lemmas : ValidLemmas e.lemmas)
    (mode : e.mode = .oxt) (unmarked : ∀ a, Γ a → a.measured = false)
    (total : f.total = true) (mark : f.measured = true)
    (v : Verified e g f c ret) : TotalValid γ (insertSpec Γ (erase f)) := by
  have valid := recursive_verification old.1 found ext lemmas v
  have all : ∀ n, TermBelow γ e.specs e.measure n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a member isTotal θ s pre smaller
      rw [ext] at member
      rcases member with prev | rfl
      · exact old.2 _ prev isTotal _ _ pre
      · have h := ih _ (smaller mark)
        exact ⟨c, found, oxt_terminates mode valid lemmas h (initial.mpr pre) v.safe⟩
  constructor
  · intro a ha
    rcases ha with h | rfl
    · exact old.1 _ h
    · exact valid f (ext.symm ▸ (show insertSpec Γ f f from Or.inr rfl))
  · intro a ha isTotal θ s pre
    rcases ha with h | rfl
    · exact all 0 _ (ext.symm ▸ (show insertSpec Γ f a from Or.inl h))
        isTotal θ s pre (fun eq => by rw [unmarked _ h] at eq; cases eq)
    · exact all (numify (e.measure θ)+1) f
        (ext.symm ▸ (show insertSpec Γ f f from Or.inr rfl)) total θ s pre
        (fun _ => Nat.lt_succ_self _)

end Papers.arxiv_2611_28916.Front
