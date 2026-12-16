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

variable {H M P : Type} {D : Decl} {m : Memory H M} {own : MemoryRel P M}
  {join : Front.Join M} {check : Checker}

/-- A mathematical materializer. Choose a presentation whenever one exists,
leaving only paths outside the representable fragment untouched. -/
@[expose] noncomputable def exactView (D : Decl) (m : Memory H M)
    (own : MemoryRel P M) (join : Front.Join M) : View M H P :=
  open Classical in fun p =>
    if h : ∃ s, p = RepresentsState D m own join s then some h.choose else none

/-- Every returned presentation has exactly the same models. -/
theorem view_exact {p : Front.Path Env (List (String × V) × M)} {s : State H P}
    (h : exactView D m own join p = some s) : p = RepresentsState D m own join s := by
  unfold exactView at h
  split at h
  next e =>
    cases h
    exact e.choose_spec
  next => contradiction

/-- The exact materializer discharges the frontend coverage premise. -/
theorem exact_covers (D : Decl) (m : Memory H M) (own : MemoryRel P M) (join : Front.Join M) :
    Covers D m own join (exactView D m own join) := by
  intro p s h
  rw [view_exact h]
  exact fun _ _ hp => hp

/-- Both check commands are actually applied on every representable path.
Equivalent presentations may have different syntax and solver behavior. -/
theorem view_queries (sound : Reliable D check) (support : SupportsOX D m)
    (own : MemoryRel P M) (join : Front.Join M) (c : Command) (s : State H P) :
    ∃ u, RepresentsState D m own join s = RepresentsState D m own join u ∧
      ((asGuard sound support (exact_covers D m own join) c).keep
        (RepresentsState D m own join s) ↔ Step check m .ox c u u) := by
  have has : ∃ u, RepresentsState D m own join s = RepresentsState D m own join u := ⟨s, rfl⟩
  have out : exactView D m own join (RepresentsState D m own join s) = some has.choose :=
    dite_eq_left has
  obtain ⟨u, hu⟩ : ∃ u, exactView D m own join (RepresentsState D m own join s) = some u :=
    ⟨_, out⟩
  have he := view_exact hu
  refine ⟨u, he, ?_⟩
  rw [he] at hu ⊢
  exact guard_iff sound support (exact_covers D m own join) c hu

end Papers.arxiv_2611_28916.Check
