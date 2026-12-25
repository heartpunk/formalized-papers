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

public import Papers.arxiv_2611_28916.FrontGhost

public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Concrete evaluation with and without a bound (§§3.2, 4.1)

The store and heap form one state. A function body is internalized as in
Appendix A.1. The site initializes formals and locals, and restores the caller's
store on return. Expression and arity errors before entering a body can be
represented by a branch to a failing primitive. No recursive call is a primitive.
-/

/-- A primitive transition, including errors. -/
@[expose] def Transition (S : Type) := S → Outcome → S → Prop

/-- The nonrecursive primitives have explicit success, error and miss outcomes. -/
structure Primitive (S : Type) where
  /-- Relational semantics, allowing nondeterministic fresh allocation. -/
  step : Transition S
  /-- The address sought is hidden behind predicates, so raw execution can report miss. -/
  hidden : Domain S
  real : ∀ {s k t}, step s k t → k ≠ .abort
  progress : ∀ s, ∃ k t, step s k t

/-- Outcome-indexed postconditions. -/
@[expose] def Posts (W S : Type) := Outcome → Path W S

/-- A.1 internalized OX specification. Entry includes the parameter equalities. -/
structure Spec (W S : Type) where
  /-- Function identifier. -/
  name : String
  /-- Internal precondition, including null-initialized locals. -/
  pre : Path W S
  /-- Return and error postconditions at the end of the internal body. -/
  post : Posts W S
  /-- Total contracts are the only contracts used in OXT mode. -/
  total : Bool
  /-- Temporary annotation on recursive calls during termination verification. -/
  measured : Bool

/-- Explicit call protocol, including the statically selected specification.
Only the name, entry and exit functions are consulted by concrete execution. -/
structure Site (W S : Type) where
  /-- Specification selected by the analysis for this invocation. -/
  spec : Spec W S
  /-- Actual arguments and null initialization in the callee's store. -/
  enter : S → S
  /-- Interpret the callee's logical variables using the actual parameters. -/
  args : W → S → W
  /-- Restore the caller's store and transfer the result or diagnostic. -/
  leave : S → Outcome → S → S

/-- Core commands. Dynamic test failures compile to a conditional with an error branch. -/
inductive Cmd (W S : Type) where
  | prim (a : Primitive S)
  | seq (a b : Cmd W S)
  | branch (t : S → Bool) (a b : Cmd W S)
  | call (f : Site W S)
  | ghost (g : Ghost W S)

/-- Implementation context. -/
abbrev Impl (W S : Type) := String → Option (Cmd W S)

/-- Function specification context. -/
@[expose] def Specs (W S : Type) := Spec W S → Prop

/-- A call consumes one unit of depth. None denotes the unindexed semantics. -/
inductive Depth : Option Nat → Option Nat → Prop where
  | plain : Depth none none
  | bounded (n : Nat) : Depth (some (n+1)) (some n)

variable {W S : Type}

/-- Only the function-call rule decreases the available depth. -/
inductive Run (γ : Impl W S) : Option Nat → S → Cmd W S → Outcome → S → Prop where
  | prim {n s a k t} : Primitive.step a s k t → Run γ n s (.prim a) k t
  | ghost {n s g} : Run γ n s (.ghost g) .ok s
  | seq {n s a b q k t} : Run γ n s a .ok q → Run γ n q b k t → Run γ n s (.seq a b) k t
  | stop {n s a b k t} : Run γ n s a k t → k ≠ .ok → Run γ n s (.seq a b) k t
  | branch {n s test a b k t} : Run γ n s (if test s then a else b) k t →
      Run γ n s (.branch test a b) k t
  | call {n i s c k q} {f : Site W S} : Depth n i → γ f.spec.name = some c →
      Run γ i (f.enter s) c k q → Run γ n s (.call f) k (f.leave s k q)

/-- Appendix B.2, termination for *every* choice of the intermediate result. -/
inductive Terminates (γ : Impl W S) : S → Cmd W S → Prop where
  | prim {s a} : Terminates γ s (.prim a)
  | ghost {s g} : Terminates γ s (.ghost g)
  | seq {s a b} : Terminates γ s a → (∀ q, Run γ none s a .ok q → Terminates γ q b) →
      Terminates γ s (.seq a b)
  | branch {s test a b} : Terminates γ s (if test s then a else b) →
      Terminates γ s (.branch test a b)
  | call {s c} {f : Site W S} : γ f.spec.name = some c →
      Terminates γ (f.enter s) c → Terminates γ s (.call f)

variable {γ : Impl W S} {s t : S} {c : Cmd W S} {k : Outcome} {d : Option Nat}

/-- Removing a call bound preserves a derivation. -/
theorem Run.forget (r : Run γ d s c k t) : Run γ none s c k t := by
  induction r with
  | prim a => exact .prim a
  | ghost => exact .ghost
  | seq _ _ i j => exact .seq i j
  | stop _ b i => exact .stop i b
  | branch _ i => exact .branch i
  | call _ f _ i => exact .call .plain f i

/-- Each finite derivation has a uniform bound. Any larger depth works as well. -/
theorem Run.bounded (r : Run γ d s c k t) : ∃ n, ∀ m ≥ n, Run γ (some m) s c k t := by
  induction r with
  | prim a => exact ⟨0, fun _ _ => .prim a⟩
  | ghost => exact ⟨0, fun _ _ => .ghost⟩
  | seq _ _ i j =>
    obtain ⟨n, i⟩ := i
    obtain ⟨m, j⟩ := j
    exact ⟨max n m, fun l h => .seq (i l (Nat.le_trans (Nat.le_max_left _ _) h))
      (j l (Nat.le_trans (Nat.le_max_right _ _) h))⟩
  | stop _ b i =>
    obtain ⟨n, i⟩ := i
    exact ⟨n, fun l h => .stop (i l h) b⟩
  | branch _ i =>
    obtain ⟨n, i⟩ := i
    exact ⟨n, fun l h => .branch (i l h)⟩
  | call _ f _ i =>
    obtain ⟨n, i⟩ := i
    refine ⟨n+1, ?_⟩
    rintro (_ | l) h
    · omega
    · exact .call (.bounded l) f (i l (Nat.le_of_succ_le_succ h))

/-- §4.1, the depth-indexed semantics exhausts the ordinary one. -/
theorem depth_iff : Run γ none s c k t ↔ ∃ n, Run γ (some n) s c k t := by
  constructor
  · intro r
    obtain ⟨n, h⟩ := r.bounded
    exact ⟨n, h n (Nat.le_refl _)⟩
  · rintro ⟨_, h⟩
    exact h.forget

/-- Termination supplies at least one concrete outcome, even for calls. -/
theorem Terminates.result (h : Terminates γ s c) : ∃ k t, Run γ none s c k t := by
  induction h with
  | @prim s a =>
    obtain ⟨k, t, r⟩ := a.progress s
    exact ⟨k, t, .prim r⟩
  | ghost => exact ⟨_, _, .ghost⟩
  | seq _ _ i j =>
    obtain ⟨k, q, r⟩ := i
    by_cases b : k = .ok
    · subst k
      obtain ⟨l, t, r'⟩ := j q r
      exact ⟨l, t, .seq r r'⟩
    · exact ⟨_, _, .stop r b⟩
  | branch _ i =>
    obtain ⟨_, _, r⟩ := i
    exact ⟨_, _, .branch r⟩
  | call f _ i =>
    obtain ⟨_, _, r⟩ := i
    exact ⟨_, _, .call .plain f r⟩

/-- Appendix A.1. OX quadruple validity, optionally depth-bounded. -/
@[expose] def SL (γ : Impl W S) (d : Option Nat) (P : Path W S) (c : Cmd W S)
    (Q : Posts W S) : Prop :=
  ∀ θ s k t, P θ s → Run γ d s c k t → k ≠ .miss ∧ Q k θ t

/-- Appendix A.1. UX quadruple validity, restricted to concrete success and error. -/
@[expose] def ISL (γ : Impl W S) (P : Path W S) (c : Cmd W S) (Q : Posts W S) : Prop :=
  ∀ θ k t, (k = .ok ∨ k = .err) → Q k θ t → ∃ s, P θ s ∧ Run γ none s c k t

/-- An ordinary valid specification context uses the unindexed semantics. -/
@[expose] def Valid (γ : Impl W S) (Γ : Specs W S) : Prop :=
  ∀ f, Γ f → ∃ c, γ f.name = some c ∧ SL γ none f.pre c f.post

/-- At stage n, all bodies have been checked at every strictly smaller depth. -/
@[expose] def ValidAt (γ : Impl W S) (Γ : Specs W S) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ f, Γ f → ∃ c, γ f.name = some c ∧ SL γ (some m) f.pre c f.post

/-- Depth induction suffices for unbounded specification validity. -/
theorem valid_iff {Γ : Specs W S} : Valid γ Γ ↔ ∀ n, ValidAt γ Γ n := by
  constructor
  · intro h n m _ f member
    obtain ⟨c, found, sl⟩ := h f member
    exact ⟨c, found, fun θ x l y pre r => sl θ x l y pre r.forget⟩
  · intro h f member
    obtain ⟨c, found, _⟩ := h 1 0 (by decide) f member
    refine ⟨c, found, ?_⟩
    intro θ x l y pre r
    obtain ⟨n, run⟩ := depth_iff.mp r
    obtain ⟨b, lookup, sl⟩ := h (n+1) n (Nat.lt_succ_self _) f member
    rw [found] at lookup
    cases lookup
    exact sl θ x l y pre run

end Papers.arxiv_2611_28916.Front
