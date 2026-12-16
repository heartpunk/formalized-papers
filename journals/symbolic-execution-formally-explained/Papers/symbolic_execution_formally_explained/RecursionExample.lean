module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Basic
public import Papers.symbolic_execution_formally_explained.RecursionPaths
public import Papers.symbolic_execution_formally_explained.Scope

public section

namespace Papers.symbolic_execution_formally_explained.Recursion.Witness

open Basic.Witness (flags)

/-- One global flag and one formal. Main passes the initial flag by value. -/
@[expose] def program : Code flags Unit Unit Unit :=
  [.call () fun _ => .var (.inl ())]

/-- When called with true, clear the global, recurse with the new value, and then
copy the original formal back to the global. The inner invocation takes the false branch. -/
@[expose] def table : Decl flags Unit Unit Unit := fun _ =>
  [.branch (.atom () fun _ => .var (.inr ()))
    [.setG () (.app false Fin.elim0), .call () fun _ => .var (.inl ()),
     .setG () (.var (.inr ()))]
    [.setL () (.var (.inl ()))]]

/-- On return from the inner call, the global is still false. The current frame
remembers true, while the suspended main frame keeps its initial false. -/
@[expose] def resumed : Concrete flags Unit Unit Unit :=
  ⟨[(fun _ => true, [.setG () (.var (.inr ()))]), (fun _ => false, [])], fun _ => false⟩

/-- Witness both calls, the local assignment in the inner call, and restoration. -/
theorem inner_return :
    Star (CStep table) (start program (fun _ => true) (fun _ => false)) resumed := by
  have enter : Star (CStep table) (start program (fun _ => true) (fun _ => false))
      ⟨[(fun _ => true, table ()), (fun _ => false, [])], fun _ => true⟩ :=
    .tail (.refl _) .call
  have recur := ((enter.tail (.branchT rfl)).tail .setG).tail .call
  exact ((recur.tail (.branchF rfl)).tail .setL).tail .ret

/-- At the end of the run the outer call has restored the original global value.
The symbolic path condition is independent of the local value in the main frame. -/
theorem nested_calls :
    Main program ∧ ∃ z, Star (SStep table) (initial program) z ∧ GlobalCond z.pc ∧
      (∀ l, z.pc.eval (Sum.elim (fun _ => true) l) = true) ∧
      realize (Sum.elim (fun _ => true) (fun _ => false)) z = ⟨[], fun _ => true⟩ := by
  have hs : Main program := .call (fun _ => True.intro) .nil
  have done : Star (CStep table) (start program (fun _ => true) (fun _ => false))
      ⟨[], fun _ => true⟩ := ((inner_return.tail .setG).tail .ret).tail .ret
  obtain ⟨z, path, valid, eq⟩ := lift_run (x := initial program)
    (v := Sum.elim (fun _ => true) (fun _ => false)) (D := table) rfl done
  refine ⟨hs, z, path, path_scope hs path, fun l => ?_, eq⟩
  exact (local_independence hs path (fun _ => true) l (fun _ => false)).1.trans valid

end Papers.symbolic_execution_formally_explained.Recursion.Witness
