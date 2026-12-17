module

public import Papers.jones_optimal_partial_evaluation.Typing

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

/-- Definition D.1, acting on term entries. Kind entries are unchanged. -/
@[expose] def transform (v : Ty) (d : List Ty) := d.map (Ty.app v)

/-- The two components of a typing environment. -/
abbrev Environment := List K × List Ty

/-- Map a context at a fixed representation family. -/
@[expose] def mapped (v : Ty) (e : Environment) : Environment := (e.1, transform v e.2)

/-- D.1. Only the first component is used in type formation. -/
theorem kinds_unchanged {s t k} (v : Ty) (e : Environment) (h : Kinded s e.1 t k) :
    Kinded s (mapped v e).1 t k := h

/-- No free term variable has index at least n. -/
@[expose] def Local (n : Nat) : Tm → Prop
  | .var i => i < n
  | .lam _ b => Local (n+1) b
  | .app a b => Local n a ∧ Local n b
  | .tabs _ e | .tapp e _ | .fold _ _ e | .unfold _ _ e => Local n e

variable {s : Version} {g : List K} {d : List Ty} {e : Tm} {t : Ty}

/-- Rebuild a derivation while retaining the entries used by the term. -/
def recontext {g : List K} {d : List Ty} {e : Tm} {t : Ty}
    (p : Der s g d e t) (n : Nat) (h : Local n e)
    (z : List Ty) (same : ∀ i, i < n → z[i]? = d[i]?) : Der s g z e t := by
  match p with
  | .var mem => exact .var ((same _ h).trans mem)
  | .lam a p =>
    apply Der.lam a
    apply recontext p (n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact same i (Nat.lt_of_succ_lt_succ hi)
  | .app p q => exact .app (recontext p n h.1 z same) (recontext q n h.2 z same)
  | .tabs p =>
    apply Der.tabs
    apply recontext p n h
    intro i hi
    simp only [List.getElem?_map, same i hi]
  | .tapp p k =>
    apply Der.tapp _ k
    apply recontext p n _ z same
    cases s <;> exact h
  | .fold f a p => exact .fold f a (recontext p n h z same)
  | .unfold f a p => exact .unfold f a (recontext p n h z same)
  | .conv p eq k => exact .conv (recontext p n h z same) eq k

/-- D.2 constructed on derivations in both versions. -/
def moveClosed (v : Ty) (p : Der s g d e t) (h : Local 0 e) :
    Der s g (transform v d) e t :=
  recontext p 0 h _ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

theorem closed_typing (v : Ty) (p : Der s g d e t) (h : Local 0 e) :
    Nonempty (Der s g (transform v d) e t) := ⟨moveClosed v p h⟩

end Typed

end Papers.jones_optimal_partial_evaluation
