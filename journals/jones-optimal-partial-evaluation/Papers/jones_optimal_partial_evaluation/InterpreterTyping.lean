module

public import Papers.jones_optimal_partial_evaluation.InterpreterHandlers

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

namespace Typed
open K

/-- Closed type of Figure 17. -/
@[expose] def interpreterType := Ty.all star (.arrow (expType .repaired (.var 0)) (.var 0))

private theorem extra {t} (h : Kinded .repaired [unary] t star) :
    Kinded .repaired [unary, star] (t.rename (up Nat.succ)) star := by
  apply h.rename
  intro i
  cases i <;> rfl

theorem input_kind :
    Kinded .repaired [star] (expType .repaired (.var 0)) star := by
  exact .all (.arrow (extra abs_kind) (.arrow (extra app_kind)
    (.arrow (extra tabs_kind) (.arrow (extra tapp_kind)
      (.arrow (extra (rec_kind true)) (.arrow (extra (rec_kind false))
        (.app (.var rfl) (.var rfl))))))))

/-- Figure 17 applied to a representation, with all six handlers checked. -/
theorem interpreter_typed : Nonempty (Der .repaired [] [] interpreter interpreterType) := by
  let ds := [expType .repaired (.var 0)]
  let e : Der .repaired [star] ds (.var 0) (expType .repaired (.var 0)) := .var rfl
  let f : Der .repaired [star] ds (.tapp (.var 0) idTy) (pExp .repaired idTy (.var 0)) :=
    .tapp e (id_kind _)
  obtain ⟨a⟩ := unAbs_typed [star] ds
  obtain ⟨b⟩ := unApp_typed [star] ds
  obtain ⟨c⟩ := unTabs_typed [star] ds
  obtain ⟨d⟩ := unTapp_typed [star] ds
  obtain ⟨l⟩ := unFold_typed [star] ds
  obtain ⟨u⟩ := unUnfold_typed [star] ds
  exact ⟨.tabs (.lam input_kind
    (.conv (.app (.app (.app (.app (.app (.app f a) b) c) d) l) u)
      (id_eq _) (.var rfl)))⟩

/-- Type of the actual interpreted quotation, for any closed derivation. -/
theorem interpretation_typed {e t} (p : Der .repaired [] [] e t) :
    Nonempty (Der .repaired [] [] (.app (.tapp interpreter t) (represent .repaired p)) t) := by
  have h := p.kind (by intro i a; simp)
  obtain ⟨u⟩ := interpreter_typed
  obtain ⟨q⟩ := represent_typed p
  exact ⟨.app (.tapp u h) q⟩

end Typed

end Papers.jones_optimal_partial_evaluation
