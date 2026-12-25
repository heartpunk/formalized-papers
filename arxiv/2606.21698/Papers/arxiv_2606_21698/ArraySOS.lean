module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted adaptation checks the termination
convention and extensions. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2606_21698.ArrayValues
public import Papers.arxiv_2606_21698.Progress
public import Papers.arxiv_2606_21698.RandomWhile

/-! # Section 7 as a specification
The data signature stays parametric. In particular we do not assume the
inconsistent value equations. The loop expansion returns to the unchecked
loop head after each body. Error has a separately supplied continuation.

Both preservation proofs build on Progress.while_reserved, adapted in this
package from the Apache-2.0 review checks for @jtheory. See PROVENANCE.md, #6
(https://github.com/heartpunk/formalized-papers/pull/6#issuecomment-7823975539).
-/

public section

namespace Papers.arxiv_2606_21698.Arrays

/-- Extend only the program alphabet. Expressions and conditions retain their signature. -/
inductive Cmd (L : Language) where
  | skip
  | assign (x : L.X) (e : Expr L.ar L.X)
  | write (a : L.X) (i rhs : Expr L.ar L.X)
  | seq
  | test (b : Condition L)
  | safeIf (b : Condition L)
  | loop (b : Condition L)
  | safeLoop (b : Condition L)
  | error

variable {L : Language}

/-- Arity of the extended While constructors. -/
@[expose] def arity : Cmd L → Nat
  | .test _ | .safeIf _ | .seq => 2
  | .loop _ | .safeLoop _ => 1
  | _ => 0

/-- Retain the supplied data domain, operations and predicates. -/
abbrev extended (L : Language) : Language :=
  { L with F := Cmd L, arity := arity }

/-- Install the two control symbols used by the printed clauses. -/
abbrev install (o : Operators L) : Operators (extended L) :=
  ⟨o.read, o.update, o.delta, o.safe, ⟨.error, rfl⟩, fun b => ⟨.safeIf b, rfl⟩⟩

variable [DecidableEq L.X]

/-- Build the conclusions for all masks. Sequence forwards only the first store.
The handler specifies the next action of Error, not the action that signals it. -/
@[expose] def clauses (o : Operators L) (handler : Clauses (extended L) 0) :
    (c : Cmd L) → Clauses (extended L) (arity c)
  | .error => handler
  | .skip => ⟨top _, fun _ _ => proceed (.var .stop)⟩
  | .assign x e => ⟨deltaTest (install o) e, fun _ ok =>
      if ok then ⟨.var .stop, fun y =>
        if y = x then e.subst (fun z => .var (none, z)) else .var (none, y)⟩
      else failRule (install o)⟩
  | .write a i rhs => assignment (install o) a i rhs
  | .test b => ifRules (install o) b
  | .safeIf b => sifRules b
  | .loop b => ⟨o.safe b, fun _ ok =>
      if ok then proceed (.app (.safeLoop b) fun _ => .var (.inl (0 : Fin 1)))
      else failRule (install o)⟩
  | .safeLoop b => ⟨b, fun w yes =>
      if yes then
        let body : Expr (@arity L) (Ref w) := .var (.inl (0 : Fin 1))
        proceed (.app .seq (While.pair body (.app (.loop b) fun _ => body)))
      else proceed (.var .stop)⟩
  | .seq => ⟨top _, fun w _ =>
      let rest : Expr (@arity L) (Ref w) := .var (.inl (1 : Fin 2))
      ⟨if h : w (0 : Fin 2) = true then .app .seq (While.pair (.var (.inr ⟨(0 : Fin 2), h⟩)) rest)
        else rest, fun x => .var (some (0 : Fin 2), x)⟩⟩

/-- A total rule table for Definitions 4 and 7. -/
abbrev spec (o : Operators L) (handler : Clauses (extended L) 0) :
    Specification (extended L) :=
  ⟨fun c => (clauses o handler c).guard, fun c => (clauses o handler c).rule⟩

variable (o : Operators L) (handler : Clauses (extended L) 0)

/-- Every failed array assignment signals Error with the entire input unchanged. -/
theorem write_error (a : L.X) (i rhs : Expr L.ar L.X) (v : State L)
    (h : truth (L := extended L) v (assignment (install o) a i rhs).guard = false) :
    CStep (spec o handler) (start (.node (.write a i rhs) Fin.elim0) v)
      (start (.node .error Fin.elim0) v) := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [h]
  apply congrArg (fun args => start (L := extended L) (.node .error args) v)
  funext j
  exact Fin.elim0 j

/-- Section 7, if-safe and if-err. The safety test alone selects the first
destination, with no change to the input store even if a branch writes. -/
theorem check_if (b : Condition L) (args : Fin 2 → Program (extended L))
    (enabled : ∀ i, Enabled (args i)) (v : State L) :
    CStep (spec o handler) (start (.node (.test b) args) v)
      (start (if truth (L := extended L) v (o.safe b) then .node (.safeIf b) args
        else .node .error Fin.elim0) v) := by
  refine ⟨enabled, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses, ifRules, install]
  cases truth (L := extended L) v (o.safe b) with
  | true => rfl
  | false =>
    apply congrArg (fun xs => start (L := extended L) (.node .error xs) v)
    funext j
    exact Fin.elim0 j

/-- Section 7, if-T and if-F. Only the second stage uses the Boolean value.
It selects the original branch, independently of both premise results. -/
theorem branch_if (b : Condition L) (args : Fin 2 → Program (extended L))
    (enabled : ∀ i, Enabled (args i)) (v : State L) :
    CStep (spec o handler) (start (.node (.safeIf b) args) v)
      (start (args (if truth (L := extended L) v b then 0 else 1)) v) :=
  ⟨enabled, rfl⟩

/-- The unchecked loop signals Error if the safety check fails. -/
theorem loop_error (b : Condition L) (p : Program (extended L)) (hp : Enabled p)
    (v : State L) (bad : truth (L := extended L) v (o.safe b) = false) :
    CStep (spec o handler) (start (.node (.loop b) (fun _ => p)) v)
      (start (.node .error Fin.elim0) v) := by
  refine ⟨fun _ => hp, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [bad]
  apply congrArg (fun xs => start (L := extended L) (.node .error xs) v)
  funext j
  exact Fin.elim0 j

/-- After the safety check, a false guard terminates without committing the body. -/
theorem loop_exit (b : Condition L) (p : Program (extended L)) (hp : Enabled p)
    (v : State L) (no : truth (L := extended L) v b = false) :
    CStep (spec o handler) (start (.node (.safeLoop b) (fun _ => p)) v)
      (start .stop v) := by
  refine ⟨fun _ => hp, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [no]
  rfl

/-- The safety stage precedes the loop test and the body result is not committed. -/
theorem loop_safe (b : Condition L) (p : Program (extended L)) (hp : Enabled p)
    (v : State L) (safe : truth (L := extended L) v (o.safe b) = true) :
    CStep (spec o handler) (start (.node (.loop b) (fun _ => p)) v)
      (start (.node (.safeLoop b) (fun _ => p)) v) := by
  refine ⟨fun _ => hp, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [safe]
  rfl

/-- Success evaluates the full update in the old store and halts. -/
theorem write_success (a : L.X) (i rhs : Expr L.ar L.X) (v : State L)
    (h : truth (L := extended L) v (assignment (install o) a i rhs).guard = true) :
    CStep (spec o handler) (start (.node (.write a i rhs) Fin.elim0) v)
      (start .stop (fun x => if x = a then (write o a i rhs).eval L.alg v else v x)) := by
  refine ⟨fun j => Fin.elim0 j, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [h]
  apply congrArg (fun s => start (L := extended L) .stop s)
  funext x
  by_cases eq : x = a
  · subst x
    rw [ite_eq_left rfl]
    have result (out : Fin 0 → Concrete (extended L)) :
        concreteOutput (extended L).alg (inputs v (fun j => (out j).store))
          ((assignment (install o) a i rhs).rule
            (fun j => (out j).prog.progressive) true).output a =
          (write o a i rhs).eval L.alg v := by
      have empty {A : Type} (f : Fin 0 → A) : f = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [empty (fun j => (out j).store), empty (fun j => (out j).prog.progressive)]
      exact (concrete_assignment (install o) a i rhs v).1
    exact result _
  · simp only [ite_eq_right eq, concreteOutput, assignment, ite_true, Expr.eval, inputs]

/-- Unrolling checks safety again after the body, even if the body changes the guard. -/
theorem unroll (b : Condition L) (p : Program (extended L)) (hp : Enabled p)
    (v : State L) (yes : truth (L := extended L) v b = true) :
    CStep (spec o handler) (start (.node (.safeLoop b) (fun _ => p)) v)
      (start (.node .seq (While.pair p (.node (.loop b) (fun _ => p)))) v) := by
  refine ⟨fun _ => hp, ?_⟩
  simp only [start, concrete, applyConcrete, spec, clauses]
  rw [yes]
  apply congrArg (fun args => start (L := extended L) (.node .seq args) v)
  funext i
  exact Fin.cases (by rfl) (fun j => Fin.cases (by rfl) (fun k => k.elim0) j) (i : Fin 2)

/-- No displayed array rule nests termination. The only remaining obligation
is on the independently supplied Error continuation. -/
theorem reserved (he : ∀ w b, (handler.rule w b).target = .var .stop ∨
    Progress.StopFree (handler.rule w b).target) : Progress.Reserved (spec o handler) := by
  intro f w b
  change Cmd L at f
  cases f with
  | error => exact he w b
  | skip => exact .inl rfl
  | safeIf => exact .inr trivial
  | seq =>
    right
    change Progress.StopFree (if h : w (0 : Fin 2) = true then _ else _)
    split
    · intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ => trivial
    · trivial
  | safeLoop =>
    cases b
    · exact .inl rfl
    · right
      intro i
      match i with
      | ⟨0, _⟩ => trivial
      | ⟨1, _⟩ => exact fun _ => trivial
  | assign | write =>
    cases b
    · exact .inr (fun i => Fin.elim0 i)
    · exact .inl rfl
  | test | loop =>
    cases b
    · exact .inr (fun i => Fin.elim0 i)
    · exact .inr (fun _ => trivial)

end Papers.arxiv_2606_21698.Arrays

namespace Papers.arxiv_2606_21698.RandomWhile

private theorem lift_free {n : Nat} {w : Fin n → Bool}
    (t : Expr While.lang.arity (Ref w)) (h : Progress.StopFree (L := While.lang) t) :
    Progress.StopFree (L := lang)
      (t.eval (fun op args => .app (.inl op) args) Expr.var) := by
  induction t with
  | var x => cases x <;> exact h
  | app f args ih => exact fun i => ih i (h i)

/-- Figure 1 with sampling still reserves termination for the top level. -/
theorem reserved : Progress.Reserved spec := by
  intro f w b
  change While.Cmd ⊕ Nat at f
  cases f with
  | inr => exact .inl rfl
  | inl c =>
    have h := Progress.while_reserved c w b
    change (While.rule c w b).target = .var .stop ∨
      Progress.StopFree (L := While.lang) (While.rule c w b).target at h
    rcases h with stop | free
    · left
      simp only [rule, stop, Expr.eval]
      rfl
    · exact .inr (lift_free _ free)

/-- Every nonterminal raw node retains coverage, including infeasible branches. -/
theorem path_coverage {p : Program lang} (hp : Enabled p) {xs : List (Symbolic lang)}
    (run : Path (SStep spec) (initial p) xs) :
    ∀ y ∈ initial p :: xs, y.prog ≠ .stop → ∀ v,
      (∃ b, Outgoing spec y b ∧ truth v b = true) ↔ truth v y.pc = true :=
  Progress.path_coverage reserved (.inr hp) run

end Papers.arxiv_2606_21698.RandomWhile
