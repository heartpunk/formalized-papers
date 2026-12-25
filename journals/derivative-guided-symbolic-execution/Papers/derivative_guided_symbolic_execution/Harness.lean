module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Cuts
public import Papers.derivative_guided_symbolic_execution.Program

public section

namespace Papers.derivative_guided_symbolic_execution


namespace Linked.Harness

open Program

/-- A put has a pair argument and returns unit. Operation IDs 0 and 1
distinguish Nxt and Val. Their get operations have IDs 2 and 3. -/
@[expose] def write (op : Nat) (key value : Const) : Event :=
  ⟨op, .tuple 2 (fun i => if i.val = 0 then key else value), .unit⟩

/-- Embed the example alphabet in the program event type. -/
@[expose] def encode : Call → Event
  | .put k v => write 0 (.other 0 k) (.other 0 v)
  | .store k v => write 1 (.other 0 k) (.other 1 v)
  | .next k v => ⟨2, .other 0 k, .other 0 v⟩
  | .read k v => ⟨3, .other 0 k, .other 1 v⟩

/-- Project the key of a well-formed put. No other argument can be a pair write. -/
@[expose] def keyOf : Const → Option Const
  | .tuple 2 fields => some (fields ⟨0, by decide⟩)
  | _ => none

/-- Examples 4.3 and 4.5, required context for an actual last write. -/
@[expose] def last {W : Type} (op : Nat) (k v : W → Const) : RE W Event :=
  (RE.anyEvent.star.cat (.lit fun ρ e => e = write op (k ρ) (v ρ))).cat
    (RE.lit fun ρ e => e.fn = op → keyOf e.arg ≠ some (k ρ)).star

/-- Inline a get, with a fresh result bound at y in the continuation.
Local 20 discards unit results and is never read. -/
@[expose] def get (op x y : Nat) (body : Expr) : Expr :=
  .bind y (.gen (.sort op))
    (.bind 20 (.admitTrace (last op (·.localVar x) (·.localVar y)))
      (.bind 20 (.append (.lit fun ρ e => e = ⟨op + 2, ρ.localVar x, ρ.localVar y⟩)) body))

/-- Conditional expansion by choice and complementary assumptions (Example 4.3). -/
@[expose] def branch (p : Env → Prop) (yes no : Expr) : Expr :=
  .choice (.bind 20 (.assume p) yes) (.bind 20 (.assume fun ρ => ¬ p ρ) no)

/-- Figure 1, lines 13–20. As in the faulty run of §2, line 18 is omitted.
The recursive function is 10, prev is 11, curr is 5 and next is 7. -/
@[expose] def loop : Val :=
  .fix 10 11 (get 0 11 5
    (branch (fun ρ => ρ.localVar 5 = .other 0 0) .unit
      (get 1 5 6
        (branch (fun ρ => ρ.localVar 6 = ρ.localVar 3)
          (get 0 5 7 (.append (.lit fun ρ e => e = write 0 (ρ.localVar 11) (ρ.localVar 7))))
          (.app 20 (.var 10) (.var 5) .unit)))))

/-- Figure 1 with hd (2) and elem (3) inlined from the harness. -/
@[expose] def remove : Expr :=
  branch (fun ρ => ρ.localVar 2 = .other 0 0) (.val (.var 2))
    (get 1 2 4 (branch (fun ρ => ρ.localVar 4 = ρ.localVar 3)
      (get 0 2 5 (.val (.var 5))) (.app 20 loop (.var 2) (.val (.var 2)))))

/-- Example 4.4 before the final query. Generate a,b,hd,elem, then append the
context once. Definition 4.7 tests the terminal trace externally. -/
@[expose] def harness : Expr :=
  .bind 0 (.gen (.sort 0)) (.bind 1 (.gen (.sort 0)) (.bind 2 (.gen (.sort 0))
    (.bind 3 (.gen (.sort 1)) (.bind 20 (.append (last 0 (·.localVar 0) (·.localVar 1)))
      remove))))

/-- Values in actual GenSym order, including the four results of gets. -/
@[expose] def assign (s : Inputs) : World
  | .fresh (.sort 0) 0 => .other 0 s.a
  | .fresh (.sort 0) 1 => .other 0 s.b
  | .fresh (.sort 0) 2 => .other 0 s.n₀
  | .fresh (.sort 1) 3 => .other 1 s.u
  | .fresh (.sort 1) 4 => .other 1 s.u₀
  | .fresh (.sort 0) 5 => .other 0 s.n₁
  | .fresh (.sort 1) 6 => .other 1 s.u₁
  | .fresh (.sort 0) 7 => .other 0 s.n₂
  | _ => .unit

/-- One naive transition, computing both path and trace updates. -/
theorem advance {origin x y : Program} {φ : World → Prop} {r : RE World Event}
    {a : Action World Event} (run : Naive Step origin topPC .eps x φ r)
    (step : Step x a y) :
    Naive Step origin topPC .eps y (a.refinePC φ) (a.update r) :=
  .snoc run step rfl

/-- Direct reference to a generated result in the final symbolic state. -/
@[expose] def sym (op n : Nat) (σ : World) : Const := σ (.fresh (.sort op) n)

/-- The four admissions and five effects in the actual alphabet of Figure 5. -/
@[expose] def result : RE World Event :=
  let past := RE.eps.cat (last 0 (sym 0 0) (sym 0 1))
  let read := fun (r : RE World Event) (op x y : Nat) =>
    (r.meet (last op (sym 0 x) (sym op y))).cat
      (.lit fun σ e => e = ⟨op + 2, sym 0 x σ, sym op y σ⟩)
  let rs := read (read (read (read past 1 2 4) 0 2 5) 1 5 6) 0 5 7
  rs.cat (.lit fun σ e => e = write 0 (sym 0 2 σ) (sym 0 7 σ))

/-- The four guards taken on this branch. -/
@[expose] def guard (σ : World) : Prop :=
  (((True ∧ sym 0 2 σ ≠ .other 0 0) ∧ sym 1 4 σ ≠ sym 1 3 σ) ∧
    sym 0 5 σ ≠ .other 0 0) ∧ sym 1 6 σ = sym 1 3 σ

/-- The method returns its original head after calling loop. -/
@[expose] def finish : Program :=
  ⟨[.sort 0, .sort 1, .sort 0, .sort 1, .sort 1, .sort 0, .sort 0, .sort 0],
    .val (.first fun ρ => sym 0 2 ρ.world)⟩

/-- State immediately after the four initial bindings. Both ghost symbols
are in scope when the derivative query is installed. -/
@[expose] def prepared : Program :=
  let body := Expr.bind 20 (.append (last 0 (·.localVar 0) (·.localVar 1))) remove
  let bindAt := fun (e : Expr) k i => e.subst i (.first fun ρ => sym k i ρ.world)
  ⟨[.sort 1, .sort 0, .sort 0, .sort 0],
    bindAt (bindAt (bindAt (bindAt body 0 0) 0 1) 0 2) 1 3⟩

/-- Generating the harness parameters leaves the path and trace unchanged. -/
theorem prepare_run : Naive Step (start harness) topPC .eps prepared topPC .eps := by
  have r : Naive Step (start harness) topPC .eps (start harness) topPC .eps := .refl
  have r := advance r (.letExp .genSym)
  have r := advance r .letVal
  have r := advance r (.letExp .genSym)
  have r := advance r .letVal
  have r := advance r (.letExp .genSym)
  have r := advance r .letVal
  have r := advance r (.letExp .genSym)
  have r := advance r .letVal
  exact r

/-- Execute the rest of Example 4.6 including the call to the recursive loop. -/
theorem run_body : Naive Step prepared topPC .eps finish guard result := by
  have r : Naive Step prepared topPC .eps prepared topPC .eps := .refl
  have r := advance r (.letExp .append)
  have r := advance r .letVal
  have r := advance r .right
  have r := advance r (.letExp .assume)
  have r := advance r .letVal
  have r := advance r (.letExp .genSym)
  have r := advance r .letVal
  have r := advance r (.letExp .admitTrace)
  have r := advance r .letVal
  have r := advance r (.letExp .append)
  have r := advance r .letVal
  have r := advance r .right
  have r := advance r (.letExp .assume)
  have r := advance r .letVal
  have r := advance r .letAppFix
  have r := advance r .letAppFun
  have r := advance r (.letExp (.letExp .genSym))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .admitTrace))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .append))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp .right)
  have r := advance r (.letExp (.letExp .assume))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .genSym))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .admitTrace))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .append))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp .left)
  have r := advance r (.letExp (.letExp .assume))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .genSym))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .admitTrace))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp (.letExp .append))
  have r := advance r (.letExp .letVal)
  have r := advance r (.letExp .append)
  have r := advance r .letVal
  exact r

/-- The entire Example 4.6 branch from an empty supply. -/
theorem execute : Naive Step (start harness) topPC .eps finish guard result :=
  prepare_run.trans run_body

end Linked.Harness

end Papers.derivative_guided_symbolic_execution
