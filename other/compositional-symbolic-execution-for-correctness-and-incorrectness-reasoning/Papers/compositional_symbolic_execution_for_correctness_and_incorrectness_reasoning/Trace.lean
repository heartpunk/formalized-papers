module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Paths

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

/-- Only these operations introduce a fresh symbol. -/
@[expose] def Atom.chooses : Atom → Bool
  | .new .. | .sym .. | .nondet .. => true
  | _ => false

/-- All other clauses are independent of the unused choice argument. -/
theorem Atom.constant {a : Atom} (h : a.chooses = false) (p : Policy) (s : State) (w : Val) :
    a.step p s .null = a.step p s w := by
  cases a <;> first | rfl | contradiction

/-- Filter on the outcome indexing a single trace. -/
@[expose] def select (o : Outcome) (v : Outcome × State) : Option State :=
  if v.1 = o then some v.2 else none

/-- The filter uniquely recovers both components. -/
theorem select_iff {o : Outcome} {v : Outcome × State} {t : State} :
    select o v = some t ↔ v = (o, t) := by
  rcases v with ⟨u, s⟩
  by_cases h : u = o <;> simp [select, h]

/-- Lift the primitive table under its symbolic outcome guard. This is an extensional path
semantics. Branches producing the same outcome for disjoint guards can coalesce. -/
@[expose] noncomputable def transfer (p : Policy) (a : Atom) (o : Outcome)
    (s : State) (w : Val) : Option State := (a.step p s w).bind (select o)

/-- Model of an outcome guard. -/
theorem transfer_iff {p : Policy} {a : Atom} {o : Outcome} {s t : State} {w : Val} :
    transfer p a o s w = some t ↔ a.step p s w = some (o, t) := by
  simp only [transfer, Option.bind_eq_some_iff, select_iff, exists_eq_right]

/-- Appendix B.2's Mutate-Err-Val-2 checks that the address is a natural but omits
the live-cell check in A.2. Include this additional branch only in the printed rules. -/
@[expose] noncomputable def rhsFailure (e rhs : Expr) (s : State) : Option State :=
  match e.eval s.sto, rhs.eval s.sto with
  | some (.nat _), none => some (put s "err" (evalError rhs))
  | _, _ => none

/-- Successful branches of a conditional split on a symbolic Boolean. -/
@[expose] def arm (v : Bool) (s : State) : Except Val Bool → Option State
  | .ok b => if b = v then some s else none
  | .error _ => none

/-- A failed test or call setup records the error in the caller. -/
@[expose] def diagnostic {α : Type} (s : State) : Except Val α → Option State
  | .error v => some (put s "err" v)
  | .ok _ => none

/-- Select the callee corresponding to a successful setup. -/
@[expose] noncomputable def frame (d : Impl) : Except Val (Impl × State) → Option State
  | .ok (g, s) => open Classical in if g = d then some s else none
  | .error _ => none

/-- The branch corresponding to a failing setup. B.2 displays no rule for an absent
function in inline mode. A.2 has a NoFunc outcome. -/
@[expose] noncomputable def setupError (p : Policy) (γ : Context) (f : String)
    (args : List Expr) (s : State) : Option State :=
  match p, γ f with
  | .printed, none => none
  | _, _ => diagnostic s (enter γ f args s)

/-- The semantic equation for the chosen arm. -/
theorem arm_iff {s t : State} {b : Bool} {r : Except Val Bool} :
    arm b s r = some t ↔ r = .ok b ∧ s = t := by
  cases r with
  | error _ => simp [arm]
  | ok a => by_cases h : a = b <;> simp [arm, h]

/-- Characterization of diagnostics. -/
theorem diagnostic_iff {α : Type} {s t : State} {r : Except Val α} :
    diagnostic s r = some t ↔ ∃ v, r = .error v ∧ put s "err" v = t := by
  cases r <;> simp [diagnostic]

/-- Characterization of an instantiated callee. -/
theorem frame_iff {d : Impl} {s : State} {r : Except Val (Impl × State)} :
    frame d r = some s ↔ r = .ok (d, s) := by
  cases r with
  | error _ => simp [frame]
  | ok q =>
    obtain ⟨g, t⟩ := q
    by_cases h : g = d <;> simp [frame, h]

/-- Single traces in §4.2 including function inlining, with guards interpreted by truth sets
and uses of the same fresh name correlated throughout. Successful and failed calls retain
the body heap in B.3. The predicate-free state model is functional. -/
inductive Trace (p : Policy) (γ : Context) : Cmd → Path → Outcome → Path → Prop where
  | fixed {P : Path} {a : Atom} {o : Outcome} (hc : a.chooses = false)
      (hs : (P.lift fun s => transfer p a o s .null).sat) :
      Trace p γ (.atom a) P o (P.lift fun s => transfer p a o s .null)
  | choice {P : Path} {a : Atom} {o : Outcome} {i : Nat} (hc : a.chooses = true)
      (hi : P.bound ≤ i) (hs : (P.fresh i (transfer p a o)).sat) :
      Trace p γ (.atom a) P o (P.fresh i (transfer p a o))
  | extra {P : Path} {e rhs : Expr} (hp : p = .printed)
      (hs : (P.lift (rhsFailure e rhs)).sat) :
      Trace p γ (.atom (.mutate e rhs)) P .err (P.lift (rhsFailure e rhs))
  | next {a b : Cmd} {P Q R : Path} {o : Outcome}
      (h : Trace p γ a P .ok Q) (k : Trace p γ b Q o R) :
      Trace p γ (.seq a b) P o R
  | stop {a b : Cmd} {P Q : Path} {o : Outcome} (hne : o ≠ .ok)
      (h : Trace p γ a P o Q) : Trace p γ (.seq a b) P o Q
  | branch {P Q : Path} {a b : Cmd} {e : Expr} {v : Bool} {o : Outcome}
      (h : Trace p γ (if v then a else b) (P.lift fun s => arm v s (test e s)) o Q) :
      Trace p γ (.branch e a b) P o Q
  | badTest {P : Path} {a b : Cmd} {e : Expr}
      (hs : (P.lift fun s => diagnostic s (test e s)).sat) :
      Trace p γ (.branch e a b) P .err (P.lift fun s => diagnostic s (test e s))
  | badCall {P : Path} {x f : String} {args : List Expr}
      (hs : (P.lift (setupError p γ f args)).sat) :
      Trace p γ (.call x f args) P .err (P.lift (setupError p γ f args))
  | call {P Q : Path} {x f : String} {args : List Expr} {d : Impl} {o r : Outcome}
      (h : Trace p γ d.body (P.lift fun s => frame d (enter γ f args s)) o Q)
      (hs : (P.combine Q fun s t => select r (leave .repaired x d s o t)).sat) :
      Trace p γ (.call x f args) P r
        (P.combine Q fun s t => select r (leave .repaired x d s o t))

/-- The collecting judgment is the set of single traces, including error and missing cases. -/
@[expose] def Collects (p : Policy) (γ : Context) (c : Cmd) (P : Path)
    (posts : Outcome → Path → Prop) : Prop := ∀ o Q, posts o Q ↔ Trace p γ c P o Q

/-- The OX half of Theorem 1. -/
@[expose] def OX (p : Policy) (γ : Context) (c : Cmd) (P : Path) : Prop :=
  ∀ posts, Collects p γ c P posts → ∀ ε s o t, P.run ε = some s → Run p γ c s o t →
    ∃ Q δ, Extends ε δ ∧ posts o Q ∧ Q.run δ = some t

/-- The UX half of Theorem 1. -/
@[expose] def UX (p : Policy) (γ : Context) (c : Cmd) (P : Path) : Prop :=
  ∀ o Q ε t, Trace p γ c P o Q → Q.run ε = some t →
    ∃ s, P.run ε = some s ∧ Run p γ c s o t

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
