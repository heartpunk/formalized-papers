module

public import Papers.jones_optimal_partial_evaluation.AuxTyping
public import Papers.jones_optimal_partial_evaluation.Environment
public import Papers.jones_optimal_partial_evaluation.Derivations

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

/-- All declared term types have kind star. The empty context satisfies this directly. -/
@[expose] def Formed (g : List K) (d : List Ty) :=
  ∀ (i : Nat) t, d[i]? = some t → Kinded .repaired g t star

theorem Formed.cons {g d a} (f : Formed g d) (h : Kinded .repaired g a star) :
    Formed g (a :: d) := by
  intro i t e
  cases i with
  | zero => cases e; exact h
  | succ i => exact f i t e

theorem Formed.raise {g d} (f : Formed g d) (k : K) : Formed (k :: g) (d.map Ty.weaken) := by
  intro i t e
  rw [List.getElem?_map] at e
  cases z : d[i]? with
  | none => simp [z] at e
  | some a =>
    rw [z] at e
    cases e
    exact (f i a z).weaken k

theorem Der.kind {g d e t} (p : Der .repaired g d e t) (f : Formed g d) :
    Kinded .repaired g t star := by
  induction p with
  | var e => exact f _ _ e
  | lam h _ ih => exact .arrow h (ih (f.cons h))
  | app _ _ ih _ => cases ih f; assumption
  | tabs _ ih => exact .all (ih (f.raise _))
  | tapp _ h ih => exact (all_body (ih f)).beta h
  | fold hf ht _ _ => exact .app (.app .mu hf) ht
  | unfold hf ht _ _ => exact .app (.app hf (.app .mu hf)) ht
  | conv _ _ h _ => exact h

/-- At the top of an open quotation all the source type variables precede V. -/
theorem insert_kind {g t k} (h : Kinded .repaired g t k) :
    Kinded .repaired (g ++ [unary]) (insertV g.length t) k := by
  apply h.rename
  intro i
  split
  · exact List.getElem?_append_left (by assumption)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem insert_next (m : Nat) (t : Ty) :
    insertV (m+1) t = t.rename (up (fun i => if i < m then i else i+1)) := by
  unfold insertV
  congr 1
  funext i
  cases i with
  | zero => simp [up]
  | succ i => simp only [up, Nat.succ_lt_succ_iff]; split <;> rfl

theorem insert_shift (m : Nat) (t : Ty) :
    insertV (m+1) t.weaken = (insertV m t).weaken := by
  rw [insert_next, rename_weaken]; rfl

theorem insert_beta (m : Nat) (a b : Ty) :
    insertV m (Ty.sub 0 a b) = Ty.sub 0 (insertV m a) (insertV (m+1) b) := by
  rw [insert_next]
  exact rename_beta b a _

theorem insert_all (m : Nat) (k : K) (b : Ty) :
    insertV m (.all k b) = .all k (insertV (m+1) b) := by rw [insert_next]; rfl

/-- Mapped locals with the six handler entries appended. -/
@[expose] def target (m : Nat) (d : List Ty) :=
  transform (.var m) (d.map (insertV m)) ++ handlers (.var m)

theorem target_raise (m : Nat) (d : List Ty) :
    (target m d).map Ty.weaken = target (m+1) (d.map Ty.weaken) := by
  unfold target transform
  rw [List.map_append]
  congr 1
  · simp only [List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, insert_shift]
    rfl

theorem target_var {i : Nat} {d t} (m : Nat) (h : (d : List Ty)[i]? = some t) :
    (target m d)[i]? = some (.app (.var m) (insertV m t)) := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold target transform
  rw [List.getElem?_append_left (by simpa using lt)]
  simp [h]

theorem target_handler (d : List Ty) (m j : Nat) :
    (target m d)[d.length+j]? = (handlers (.var m))[j]? := by
  unfold target transform
  rw [List.getElem?_append_right (by simp)]
  simp

end Typed

end Papers.jones_optimal_partial_evaluation
