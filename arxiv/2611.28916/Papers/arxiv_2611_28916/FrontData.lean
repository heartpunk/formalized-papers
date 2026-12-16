module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.arxiv_2611_28916.Front.Data

/-! ## §4.4 and Appendix B.3. Evaluation before a termination proof is available

A logical expression, specialized to its variable environments, is a tree of
requests to evaluate logical functions. Its continuations encode the remaining
expression. Only the call rule below can unfold a recursive definition.
-/

/-- A completed result (possibly an error), or a logical call with its continuation. -/
inductive Tree (α : Type) where
  | done (r : Option α)
  | ask (f : String) (args : List α) (k : Option α → Tree α)

/-- Function definitions after substitution of actual parameters. -/
abbrev Expand (α : Type) := String → List α → Tree α

variable {α : Type}

/-- Continue evaluation after a subtree has returned. A tester may inspect an error. -/
@[expose] def Tree.thenDo (k : Option α → Tree α) : Tree α → Tree α
  | .done r => k r
  | .ask f xs h => .ask f xs fun r => (h r).thenDo k

/-- A single logical function call. -/
@[expose] def invoke (f : String) (xs : List α) : Tree α :=
  .ask f xs .done

/-- Big-step evaluation. No derivation denotes divergence. A derivation ending in
`none` denotes a terminating evaluation that has failed. -/
inductive Eval (ψ : Expand α) : Tree α → Option α → Prop where
  | done {r} : Eval ψ (.done r) r
  | ask {f xs k a r} : Eval ψ (ψ f xs) a → Eval ψ (k a) r → Eval ψ (.ask f xs k) r

namespace Eval

variable {ψ : Expand α} {x : Tree α} {r a : Option α}

/-- The relation has at most one answer, even with an invalid function context. -/
theorem unique (h : Eval ψ x r) (g : Eval ψ x a) : r = a := by
  induction h generalizing a with
  | done => cases g; rfl
  | ask _ _ i j =>
    cases g with
    | ask b h =>
      cases i b
      exact j h

/-- A continuation sees exactly the evaluated result of its left operand. -/
theorem chain {k : Option α → Tree α} (h : Eval ψ x a) (g : Eval ψ (k a) r) :
    Eval ψ (x.thenDo k) r := by
  induction h with
  | done => exact g
  | ask h _ _ j => exact .ask h (j g)

/-- Inversion of sequential evaluation. -/
theorem chain_iff {k : Option α → Tree α} :
    Eval ψ (x.thenDo k) r ↔ ∃ b, Eval ψ x b ∧ Eval ψ (k b) r := by
  refine ⟨?_, fun ⟨_, p, q⟩ => chain p q⟩
  induction x with
  | done b => exact fun g => ⟨b, .done, g⟩
  | ask f xs h ih =>
    simp only [Tree.thenDo]
    intro g
    cases g with
    | ask p q =>
      obtain ⟨b, a, c⟩ := ih _ q
      exact ⟨b, .ask p a, c⟩

/-- A call evaluated in tail position precisely unfolds the requested definition. -/
theorem invoke_iff {f : String} {xs : List α} : Eval ψ (invoke f xs) r ↔ Eval ψ (ψ f xs) r := by
  refine ⟨?_, fun g => .ask g .done⟩
  intro h
  cases h with
  | ask p g => cases g; exact p

/-- If each call terminates for all value arguments then so does every expression. -/
theorem terminates (all : ∀ f xs, ∃ r, Eval ψ (ψ f xs) r) (x : Tree α) :
    ∃ r, Eval ψ x r := by
  induction x with
  | done b => exact ⟨b, .done⟩
  | ask f xs k ih =>
    obtain ⟨a, ha⟩ := all f xs
    obtain ⟨r, hr⟩ := ih a
    exact ⟨r, .ask ha hr⟩

end Eval

/-- Direct requests of a computation. Follow only the continuation actually
selected by a terminating evaluation. Nested requests belong to the callee. -/
inductive Requests (ψ : Expand α) : Tree α → String × List α → Prop where
  | here {f xs k} : Requests ψ (.ask f xs k) (f, xs)
  | later {f xs k a c} : Eval ψ (ψ f xs) a → Requests ψ (k a) c →
      Requests ψ (.ask f xs k) c

/-- A direct callee is evaluated by a proper subderivation. -/
theorem Eval.accessible {ψ : Expand α} {x : Tree α} {r : Option α}
    (ev : Eval ψ x r) :
    ∀ c, Requests ψ x c → Acc (fun b a => Requests ψ (ψ a.1 a.2) b) c := by
  induction ev with
  | done => intro c h; cases h
  | ask first _ ih rest =>
    intro c req
    cases req with
    | here => exact Acc.intro _ ih
    | later other next =>
      cases first.unique other
      exact rest _ next

/-- No ranking function is needed for the call graph of the evaluated trees. -/
theorem requests_wf {ψ : Expand α} (total : ∀ f xs, ∃ r, Eval ψ (ψ f xs) r) :
    WellFounded (fun b a => Requests ψ (ψ a.1 a.2) b) := by
  constructor
  rintro ⟨f, xs⟩
  obtain ⟨_, ev⟩ := total f xs
  exact Acc.intro _ ev.accessible

end Papers.arxiv_2611_28916.Front.Data
