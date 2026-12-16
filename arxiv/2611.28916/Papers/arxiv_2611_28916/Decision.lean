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


public section

namespace Papers.arxiv_2611_28916.Check

/-- A solver can decline to decide a well-sorted query. -/
inductive Answer where
  | sat
  | unsat
  | unknown
  deriving DecidableEq

/-- Section 5. A solver is constrained only on well-sorted Boolean queries.
Soundness does not require a complete solver or access to model construction. -/
structure Compliant {Q : Type} (sorted sat : Q → Prop) (solve : Q → Answer) : Prop where
  yes : ∀ {q}, sorted q → solve q = .sat → sat q
  no : ∀ {q}, sorted q → solve q = .unsat → ¬sat q

/-- The operational check of §6.6, with the static rejection taking precedence. -/
@[expose] noncomputable def decideQuery {Q : Type} (reject : Prop)
    (encoded : Option Q) (solve : Q → Answer) : Answer :=
  open Classical in
  if reject then .unsat else
    match encoded with
    | none => .unknown
    | some q => solve q

/-- A source witness rules out UNSAT. A positive answer must have a source witness. -/
structure Sound (satisfiable : Prop) (answer : Answer) : Prop where
  ox : satisfiable → answer ≠ .unsat
  ux : answer = .sat → satisfiable

/-- Sections 5 and 6.6. Compose a solver with an exact encoding on its successful
domain. Static rejection needs only a proof of source unsatisfiability. -/
theorem decide_sound {Q : Type} {sorted sat : Q → Prop} {solve : Q → Answer}
    {reject source : Prop} {encoded : Option Q} (solver : Compliant sorted sat solve)
    (bad : reject → ¬source)
    (bridge : ∀ q, ¬reject → encoded = some q → sorted q ∧ (source ↔ sat q)) :
    Sound source (decideQuery reject encoded solve) := by
  classical
  unfold decideQuery
  split
  next h => exact ⟨fun src => (bad h src).elim, fun e => by cases e⟩
  next h =>
    cases e : encoded with
    | none => exact ⟨(fun _ e => by cases e), (fun e => by cases e)⟩
    | some q =>
      obtain ⟨wf, eq⟩ := bridge q h e
      exact ⟨fun src no => solver.no wf no (eq.mp src), fun yes => eq.mpr (solver.yes wf yes)⟩

/-- The printed positive disjunction includes an unknown answer. -/
theorem kept {a : Answer} : a ≠ .unsat ↔ a = .sat ∨ a = .unknown := by
  cases a <;> simp

/-- The always-unknown solver is compliant for every signature. -/
theorem inconclusive {Q : Type} (sorted sat : Q → Prop) :
    Compliant sorted sat (fun _ => .unknown) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- There is a deciding semantic oracle as well. The construction is noncomputable. -/
@[expose] noncomputable def oracle {Q : Type} (sat : Q → Prop) (q : Q) : Answer :=
  open Classical in if sat q then .sat else .unsat

/-- Both solver contracts are inhabited even when a query is undecidable by a tool. -/
theorem oracle_compliant {Q : Type} (sorted sat : Q → Prop) :
    Compliant sorted sat (oracle sat) := by
  classical
  constructor <;> intro q _ h <;> by_cases b : sat q <;> simp_all [oracle]

end Papers.arxiv_2611_28916.Check
