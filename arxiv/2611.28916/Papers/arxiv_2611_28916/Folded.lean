module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EndToEnd

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

/-- A true path and empty store and raw heap, but one folded predicate chunk. -/
@[expose] def hiddenChunk : State Cells Unit :=
  ⟨[], by simp, [], [()], .lit (.bool true), fun _ => none⟩

/-- A predicate with an unsatisfiable body. -/
@[expose] def impossible : MemoryRel Unit Heap := fun _ _ _ => False

/-- Section 6.7. Even the deciding oracle can return SAT in OX mode when no
state exists. The UX check must still report UNKNOWN. This is intentional. -/
theorem hidden_contradiction {D : Decl} (hd : Good D) (join : Front.Join Heap) :
    let solve := checkSat D (oracle (Query.sat D))
    stateSat solve (linear D) .ox hiddenChunk = .sat ∧
    stateSat solve (linear D) .ux hiddenChunk = .unknown ∧
    ¬ Front.Sat (RepresentsState D (linear D) impossible join hiddenChunk) := by
  refine ⟨?_, rfl, ?_⟩
  · have atom : Typed D hiddenChunk.types (.lit (.bool true)) .bool :=
      .lit .bool (by intro h; cases h)
    have both : Typed D hiddenChunk.types (formula (linear D) hiddenChunk) .bool :=
      .bin (op := .and) trivial trivial atom
        (.bin (op := .and) trivial trivial atom atom (.inl rfl) (.inl rfl)) (.inl rfl) (.inl rfl)
    apply (oracle_iff hd both).mpr
    refine ⟨fun _ => none, (fun _ _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
    have yes : Holds D (fun _ => none) (.lit (.bool true)) := (all_iff []).mpr (by simp)
    exact conjunction.mpr ⟨yes, conjunction.mpr ⟨yes, yes⟩⟩
  · rintro ⟨_, _, _, _, _, _, _, _, folded⟩
    change Fold impossible join _ [()] _ _ at folded
    cases folded with
    | cons h => exact h

end Papers.arxiv_2611_28916.Check
