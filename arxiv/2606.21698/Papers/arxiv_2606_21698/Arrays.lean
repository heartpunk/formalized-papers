module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the array
rule examples in §7. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Rules

/-! # Array assignment and branching (§7)

These are the displayed rule families. Section 7 specifies array operations and δ.
ArrayValues checks the conflict with §3. Here the symbols remain parameters and
the paper leaves error handling open.
-/

public section

namespace Papers.arxiv_2606_21698.Arrays

/-- The symbols appearing in the displayed guards, outputs and targets. -/
structure Operators (L : Language) where
  /-- Array lookup, with arguments array and index. -/
  read : {f : L.E // L.ar f = 2}
  /-- Functional update, with arguments array, index and value. -/
  update : {f : L.E // L.ar f = 3}
  /-- The unary expression predicate δ. -/
  delta : {p : L.P // L.pa p = 1}
  /-- The extension of δ to Boolean conditions. -/
  safe : Condition L → Condition L
  /-- The error constant. -/
  error : {f : L.F // L.arity f = 0}
  /-- The binary safe conditional for each test. -/
  sif : Condition L → {f : L.F // L.arity f = 2}

/-- The part of a specification for one operator, with both polarities for every W. -/
structure Clauses (L : Language) (n : Nat) where
  /-- The positive trigger. -/
  guard : Condition L
  /-- Conclusions indexed as in `Specification.rule`. -/
  rule : (w : Fin n → Bool) → Bool → Rule L w

variable {L : Language} {n : Nat} {w : Fin n → Bool}

/-- Progress without writing to the input state. -/
@[expose] def proceed (t : Expr L.arity (Ref w)) : Rule L w :=
  ⟨t, fun x => .var (none, x)⟩

/-- Progress to the error constant, distinct from termination. -/
@[expose] def failRule (ops : Operators L) : Rule L w :=
  proceed (.app ops.error.val fun i => Fin.elim0 (i.cast ops.error.property))

/-- The expression a[e := rhs] before lifting its leaves to the input state. -/
@[expose] def write (ops : Operators L) (a : L.X) (e rhs : Expr L.ar L.X) : Expr L.ar L.X :=
  .app ops.update.val fun i =>
    match i.val with
    | 0 => .var a
    | 1 => e
    | _ => rhs

/-- Array assignment checks δ(a[e]). On success every leaf reads the original input. -/
@[expose] def assignment [DecidableEq L.X] (ops : Operators L) (a : L.X)
    (e rhs : Expr L.ar L.X) : Clauses L 0 where
  guard := .atom ops.delta.val fun _ =>
    .app ops.read.val fun i => if i.val = 0 then .var a else e
  rule := fun _ ok =>
    if ok then
      let update := write ops a e rhs
      ⟨.var .stop, fun x =>
        if x = a then update.subst (fun y => .var (none, y)) else .var (none, x)⟩
    else failRule ops

/-- The displayed guard does not check the right-hand side for indexing errors. -/
theorem assignment_guard [DecidableEq L.X] (ops : Operators L) (a : L.X)
    (e rhs rhs' : Expr L.ar L.X) :
    (assignment ops a e rhs).guard = (assignment ops a e rhs').guard := rfl

/-- On success, evaluate the update in the old state and preserve the other variables. -/
theorem concrete_assignment [DecidableEq L.X] (ops : Operators L) (a : L.X)
    (e rhs : Expr L.ar L.X) (s : State L) :
    let r := (assignment ops a e rhs).rule Fin.elim0 true
    let t := concreteOutput L.alg (inputs s Fin.elim0) r.output
    t a = (write ops a e rhs).eval L.alg s ∧ ∀ x, x ≠ a → t x = s x := by
  intro r t
  constructor
  · simp only [t, r, concreteOutput, assignment, ite_true, ← eval_after]
    rfl
  · intro x h
    simp only [t, r, concreteOutput, assignment, ite_true, ite_eq_right h, Expr.eval, inputs]

/-- Rules if-safe and if-err. The first stage retains both original branches on success. -/
@[expose] def ifRules (ops : Operators L) (b : Condition L) : Clauses L 2 where
  guard := ops.safe b
  rule := fun _ ok =>
    if ok then
      proceed (.app (ops.sif b).val fun i => .var (.inl (i.cast (ops.sif b).property)))
    else failRule ops

/-- Rules if-T and if-F. Only the second stage branches on b itself. -/
@[expose] def sifRules (b : Condition L) : Clauses L 2 where
  guard := b
  rule := fun _ yes => proceed (.var (.inl (if yes then 0 else 1)))

/-- The successful first stage passes both source programs to the safe conditional. -/
theorem if_target (ops : Operators L) (b : Condition L) (src : Fin 2 → Program L)
    (dst : Fin 2 → Program L) :
    targetOf src dst ((ifRules ops b).rule (fun i => (dst i).progressive) true) =
      .node (ops.sif b).val (fun i => src (i.cast (ops.sif b).property)) := rfl

/-- After checking the condition, branching chooses a source regardless of premise results. -/
theorem sif_target (b : Condition L) (src : Fin 2 → Program L)
    (dst : Fin 2 → Program L) (yes : Bool) :
    targetOf src dst ((sifRules b).rule (fun i => (dst i).progressive) yes) =
      src (if yes then 0 else 1) := rfl

end Papers.arxiv_2606_21698.Arrays
