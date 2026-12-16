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

public import Papers.arxiv_2611_28916.FrontDataADT

public section

namespace Papers.arxiv_2611_28916.Front.Data

open Enc

/-! ## §4.4. Logical function definitions and validity of Ψ -/

/-- A function declaration together with its body and its precondition. -/
structure Func (D : Decl) where
  /-- Parameter names paired with their declared types. -/
  params : List (String × Ty)
  /-- Declared result type. -/
  result : Ty
  /-- Logical expression evaluated in a fresh parameter environment. -/
  body : LExp D
  /-- Logical expression controlling whether the body is evaluated. -/
  pre : LExp D

/-- The context Ψ. Missing functions give errors. -/
abbrev Functions (D : Decl) := String → Option (Func D)

variable {D : Decl} {Ψ : Functions D}

/-- Well-formed signatures and the correspondence of Ψ with the declaration table.
Function bodies and guards are always used at precisely the parameter environment. -/
structure WellFormed (Ψ : Functions D) : Prop where
  names : ∀ d, D.declared d ↔ ∃ c ts, D.ctor c = some (ts, d)
  ctor : ∀ c ts d, D.ctor c = some (ts, d) → ∀ t ∈ ts, Wf D t
  unique : ∀ f F, Ψ f = some F → (F.params.map Prod.fst).Nodup
  signature : ∀ f, D.func f = (Ψ f).map (fun F => (F.params.map Prod.snd, F.result))
  types : ∀ f F, Ψ f = some F → Wf D F.result ∧ ∀ t ∈ F.params.map Prod.snd, Wf D t

namespace Func

/-- A function only has access to its own parameters. -/
@[expose] def bind (F : Func D) (xs : List (Val D)) : Bindings D :=
  update empty (F.params.map Prod.fst) xs

/-- The guard receives no program store. -/
@[expose] def guard (F : Func D) (xs : List (Val D)) : Tree (Val D) :=
  F.pre (F.bind xs) empty

/-- Instantiate the body with the same environment and empty store as its guard. -/
@[expose] def actual (F : Func D) (xs : List (Val D)) : Tree (Val D) :=
  F.body (F.bind xs) empty

/-- An improper return value, including an error, yields an error. -/
@[expose] noncomputable def finish (F : Func D) (r : Option (Val D)) : Tree (Val D) := by
  classical
  exact .done (r.filter (fun v => decide (HasType D v.val F.result)))

/-- Only a guard evaluating to true permits evaluation of the body. -/
@[expose] noncomputable def enter (F : Func D) (xs : List (Val D)) (r : Option (Val D)) :
    Tree (Val D) := by
  classical
  exact if r = some (boolean true) then (F.actual xs).thenDo F.finish else .done none

/-- Unfold at well-typed actual parameters. -/
@[expose] noncomputable def unfoldAt (F : Func D) (xs : List (Val D)) : Tree (Val D) :=
  (F.guard xs).thenDo (F.enter xs)

/-- A call with the wrong argument types or arity fails before evaluating the guard. -/
@[expose] noncomputable def expandAt (F : Func D) (xs : List (Val D)) : Tree (Val D) := by
  classical
  exact if Args D (xs.map Subtype.val) (F.params.map Prod.snd) then F.unfoldAt xs
    else .done none

end Func

/-- Interpretation of call requests. Only the relation Eval follows nested requests. -/
@[expose] noncomputable def expand (Ψ : Functions D) : Expand (Val D) :=
  fun f xs => match Ψ f with
  | none => .done none
  | some F => F.expandAt xs

/-- Section 4.4. For typed arguments the guard must terminate. When it returns true,
the body must terminate in a non-erroring result of the specified type. -/
@[expose] def Valid (Ψ : Functions D) : Prop :=
  ∀ f F, Ψ f = some F → ∀ xs : List (Val D),
    Args D (xs.map Subtype.val) (F.params.map Prod.snd) →
      (∃ r, Eval (expand Ψ) (F.guard xs) r) ∧
      (Eval (expand Ψ) (F.guard xs) (some (boolean true)) →
        ∃ v, Eval (expand Ψ) (F.actual xs) (some v) ∧ HasType D v.val F.result)

variable {f : String} {F : Func D} {xs : List (Val D)} {v : Val D}

/-- The active unfolding at a typed, declared call. -/
theorem expand_eq (fn : Ψ f = some F)
    (types : Args D (xs.map Subtype.val) (F.params.map Prod.snd)) :
    expand Ψ f xs = F.unfoldAt xs := by
  simp only [expand, fn, Func.expandAt, ite_eq_left types]

/-- Successful calls propagate both the function precondition and the body value. -/
theorem success (fn : Ψ f = some F)
    (types : Args D (xs.map Subtype.val) (F.params.map Prod.snd))
    (pre : Eval (expand Ψ) (F.guard xs) (some (boolean true)))
    (body : Eval (expand Ψ) (F.actual xs) (some v)) (ty : HasType D v.val F.result) :
    Eval (expand Ψ) (expand Ψ f xs) (some v) := by
  rw [expand_eq fn types]
  apply Eval.chain pre
  simp only [Func.enter, ite_true]
  apply Eval.chain body
  simpa [Func.finish, Option.filter, ty] using
    (Eval.done (ψ := expand Ψ) (r := some v))

/-- Invalid preconditions include false, non-Booleans and evaluation errors. -/
theorem failure {r : Option (Val D)} (fn : Ψ f = some F)
    (types : Args D (xs.map Subtype.val) (F.params.map Prod.snd))
    (pre : Eval (expand Ψ) (F.guard xs) r) (bad : r ≠ some (boolean true)) :
    Eval (expand Ψ) (expand Ψ f xs) none := by
  rw [expand_eq fn types]
  apply Eval.chain pre
  simp only [Func.enter, ite_eq_right bad]
  exact .done

/-- Every call terminates under exactly the semantic validity premise of §4.4. -/
theorem terminates_call (h : Valid Ψ) (f : String) (xs : List (Val D)) :
    ∃ r, Eval (expand Ψ) (expand Ψ f xs) r := by
  classical
  cases fn : Ψ f with
  | none =>
    rw [show expand Ψ f xs = .done none by simp only [expand, fn]]
    exact ⟨_, .done⟩
  | some F =>
    by_cases types : Args D (xs.map Subtype.val) (F.params.map Prod.snd)
    · obtain ⟨⟨r, p⟩, b⟩ := h f F fn xs types
      by_cases yes : r = some (boolean true)
      · subst r
        obtain ⟨v, k, t⟩ := b p
        exact ⟨_, success fn types p k t⟩
      · exact ⟨_, failure fn types p yes⟩
    · have eq : expand Ψ f xs = .done none := by
        simp only [expand, fn, Func.expandAt, ite_eq_right types]
      rw [eq]
      exact ⟨_, .done⟩

/-- Termination extends from calls to every logical expression. -/
theorem terminates (h : Valid Ψ) (x : Tree (Val D)) : ∃ r, Eval (expand Ψ) x r :=
  Eval.terminates (terminates_call h) x

/-- The evaluation function extracted by choice, as in Appendix B.3. -/
@[expose] noncomputable def eval (h : Valid Ψ) (x : Tree (Val D)) : Option (Val D) :=
  Classical.choose (terminates h x)

/-- Justification of the choice function. -/
theorem eval_spec (h : Valid Ψ) (x : Tree (Val D)) : Eval (expand Ψ) x (eval h x) :=
  Classical.choose_spec (terminates h x)

/-- The evaluation function has exactly the graph of the original relation. -/
theorem eval_iff (h : Valid Ψ) (x : Tree (Val D)) (r : Option (Val D)) :
    eval h x = r ↔ Eval (expand Ψ) x r := by
  constructor
  · rintro rfl
    exact eval_spec h x
  · exact (eval_spec h x).unique

/-- The two equations for computing with the choice-defined evaluator. -/
theorem eval_eq (h : Valid Ψ) (x : Tree (Val D)) :
    eval h x = match x with
      | .done r => r
      | .ask g vs k => eval h (k (eval h (expand Ψ g vs))) := by
  apply (eval_iff _ _ _).mpr
  cases x with
  | done => exact .done
  | ask g vs k => exact .ask (eval_spec h (expand Ψ g vs)) (eval_spec h _)

/-- Rewriting a nested expression evaluation under a continuation. -/
theorem eval_then (h : Valid Ψ) (x : Tree (Val D)) (k : Option (Val D) → Tree (Val D)) :
    eval h (x.thenDo k) = eval h (k (eval h x)) :=
  (eval_iff _ _ _).mpr (Eval.chain (eval_spec h x) (eval_spec h _))

/-- Testing a failed computation produces false, not another evaluation error. -/
theorem eval_tester_failed (h : Valid Ψ) {e : LExp D} {θ s : Bindings D}
    (err : eval h (e θ s) = none) (c : String) :
    eval h (e.isCtor c θ s) = some (boolean false) := by
  rw [LExp.isCtor, eval_then, err]
  exact (eval_iff _ _ _).mpr .done

end Papers.arxiv_2611_28916.Front.Data
