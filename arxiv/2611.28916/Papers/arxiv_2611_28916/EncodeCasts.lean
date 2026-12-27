module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation formalizes the mathematical definitions and proofs.
Provided without warranties or author endorsement. See README.md for details.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeOps

public section

namespace Papers.arxiv_2611_28916.Enc

/-- The wrapper and tester instructions of Appendix C.3. The payload of a
list constructor in Val has sort Seq(Val), so both directions recurse. -/
inductive Conversion : Option Ty → Ty → Prop where
  | same {t} : Conversion (some t) t
  | getVal {t} : Conversion (some .dyn) t → Conversion none t
  | wrap {t} : (∀ s, t ≠ .list s) → Conversion (some t) .dyn
  | select {t} : (∀ s, t ≠ .list s) → Conversion (some .dyn) t
  | wrapList {s} : Conversion (some s) .dyn → Conversion (some (.list s)) .dyn
  | getList {t} : Conversion (some .dyn) t → Conversion (some .dyn) (.list t)
  | mapSeq {s t} : Conversion (some s) t → Conversion (some (.list s)) (.list t)

/-- The toVal transformation maps each nested sequence at its own rank. -/
theorem wrap_all (s : Ty) : Conversion (some s) .dyn := by
  induction s with
  | list _ ih => exact .wrapList ih
  | _ => exact .wrap (by intro; nofun)

/-- The dynamic-to-native projection includes a tester at each nesting level. -/
theorem select_all (t : Ty) : Conversion (some .dyn) t := by
  induction t with
  | list _ ih => exact .getList ih
  | _ => exact .select (by intro; nofun)

/-- The partiality check on macro instructions recognizes exactly the
admissible conversions, including the two-step projection from MaybeVal. -/
theorem conversion_iff {s : Option Ty} {t : Ty} : Conversion s t ↔ Fits s t := by
  constructor
  · intro hc
    induction hc with
    | @same t => induction t <;> simp_all [Fits]
    | @wrap t _ | @select t _ => cases t <;> trivial
    | @getVal t _ _ => cases t <;> trivial
    | mapSeq _ ih => exact ih
    | _ => trivial
  · intro h
    cases s with
    | none => exact .getVal (select_all t)
    | some s =>
      induction t generalizing s with
      | dyn => exact wrap_all _
      | list t ih =>
        cases s with
        | dyn => exact select_all _
        | list _ => exact .mapSeq (ih _ h)
        | _ => contradiction
      | _ =>
        cases s <;> simp [Fits] at h
        all_goals first | exact select_all _ | exact .same | subst_vars; exact .same

/-- On a sequence payload, the quantified guard checks every in-bounds index.
The type formation premise applies also to empty sequences. -/
theorem project_list {D : Decl} {t : Ty} {vs : List V} {v : V} :
    project D (.list t) (some (.list vs)) = some v ↔
      v = .list vs ∧ Wf D t ∧ ∀ i (hi : i < vs.length),
        project D t (some vs[i]) = some vs[i] := by
  rw [project_some]
  constructor
  · rintro ⟨hv, h⟩
    cases hv
    cases h with
    | listArgs ht hv =>
      exact ⟨rfl, ht, fun _ _ => project_ok (Args.replicate.mp hv _ (List.getElem_mem _))⟩
  · rintro ⟨rfl, ht, hv⟩
    refine ⟨rfl, .list ht ?_⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (project_some.mp (hv i hi)).2

/-- Section 6.3 example, without typing information. Both MaybeVal variables
require a definedness guard and a natural-number tester before division. -/
theorem untyped_division (D : Decl) :
    Emits D (fun _ => none)
      (.bin .eq (.bin .div (.var "x") (.var "y")) (.lit (.nat 2)))
      (.binary .eq (.binary .div (.cast .nat (.variableAt "x" none))
        (.cast .nat (.variableAt "y" none))) (.literal (.nat 2))) := by
  have h := Emits.bin (op := .eq) (D := D) (T := fun _ => none)
    (.bin (op := .div) (.var (x := "x")) (.var (x := "y")) trivial trivial)
    (.lit (v := .nat 2) (.dyn .nat))
    (by simp [operands, comparison, Packet.sort, Binary.output, native, Fits])
    (by simp [operands, comparison, Packet.sort, Binary.output, native, Fits])
  simpa [operands, comparison, asTy, Packet.sort, Binary.input, Binary.output, native] using h

/-- Giving x and y type Nat removes both coercions, preserving the divisor guard. -/
theorem typed_division (D : Decl) :
    Emits D (fun _ => some .nat)
      (.bin .eq (.bin .div (.var "x") (.var "y")) (.lit (.nat 2)))
      (.binary .eq (.binary .div (.variableAt "x" (some .nat))
        (.variableAt "y" (some .nat))) (.literal (.nat 2))) := by
  have h := Emits.bin (op := .eq) (D := D) (T := fun _ => some .nat)
    (.bin (op := .div) (.var (x := "x")) (.var (x := "y")) rfl rfl)
    (.lit (v := .nat 2) (.dyn .nat))
    (by simp [operands, comparison, Packet.sort, Binary.output, native, Fits])
    (by simp [operands, comparison, Packet.sort, Binary.output, native, Fits])
  simpa [operands, comparison, asTy, Packet.sort, Binary.input, Binary.output, native] using h

end Papers.arxiv_2611_28916.Enc
