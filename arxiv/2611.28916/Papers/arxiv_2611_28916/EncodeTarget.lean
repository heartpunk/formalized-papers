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

public import Papers.arxiv_2611_28916.EncodeTree

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Pair of semantic results of a jointly compiled term and guard conjunction. -/
structure Out where
  /-- Value of the total SMT term. -/
  value : U
  /-- Conjunction of all side conditions. -/
  pass : Bool

/-- Extract a representable payload on a successful path. -/
@[expose] noncomputable def Out.read (o : Out) : Option V :=
  open Classical in
  if o.pass then match o.value with
    | .rep v => some v
    | _ => none
  else none

/-- Native applications pair the total operator with a definedness guard.
Outside the domain the value is unconstrained. -/
@[expose] def Out.partialAt (A : Model) (t : Ty) : Option V → Out
  | some v => ⟨.rep v, true⟩
  | none => ⟨A.arbitrary (some t), false⟩

/-- Constructor testers fold errors into the Boolean result. -/
@[expose] def Out.truth (b : Bool) : Out := ⟨.rep (.bool b), true⟩

/-- On normalized inputs, toVal forgets a native sort. Casting back
checks the wrapper shape, recursively on each sequence element. -/
@[expose] noncomputable def project (D : Decl) (t : Ty) (r : Option V) : Option V :=
  open Classical in r.bind fun v => if HasType D v t then some v else none

/-- A call uses only its model symbols. A false precondition makes the
result unusable even when the total SMT value happens to be representable. -/
@[expose] def Out.invoke (A : Model) (f : String) (t : Ty) : Option (List V) → Out
  | none => ⟨A.arbitrary (some t), false⟩
  | some vs => ⟨A.apply f (vs.map U.rep), A.pre f (vs.map U.rep)⟩

/-- Semantic substitution for target binders on normalized values. -/
@[expose] def Pattern.assign (p : Pattern) (ρ : Valuation) (v : V) : Option Valuation :=
  match p, v with
  | .var x, _ => some (fun y => if y = x then .rep v else ρ y)
  | .ctor c xs, .ctor _ k vs =>
    if c = k ∧ xs.length = vs.length then
      some fun y => ((bindMany (fun _ => none) xs vs y).map U.rep).getD (ρ y)
    else none
  | _, _ => none

/-- The two matches of C.3 select the same first branch. The final wildcard
returns wrapped null in the value match and false in the side-condition match. -/
@[expose] def chooseArm (ρ : Valuation) (v : V) :
    List (Pattern × (Valuation → Out)) → Out
  | [] => ⟨.rep .null, false⟩
  | (p, body) :: bs =>
    match p.assign ρ v with
    | none => chooseArm ρ v bs
    | some ρ' => body ρ'

/-- Denotation of the generated target circuit at normalized SMT values.
`read` incorporates argument guards, so failures propagate strictly except
for tests and unselected match arms. No source expression is evaluated here. -/
@[expose] noncomputable def Packet.out (D : Decl) (A : Model) (ρ : Valuation) :
    Packet → Out
  | .literal v => ⟨.rep v, true⟩
  | .variableAt x _ => ⟨ρ x, true⟩
  | .cast t p => Out.partialAt A t (project D t (p.out D A ρ).read)
  | .unary op p => Out.partialAt A op.output ((p.out D A ρ).read.bind op.eval)
  | .binary op p q => Out.partialAt A op.output
      (do op.eval (← (p.out D A ρ).read) (← (q.out D A ρ).read))
  | .member p t => Out.truth (isType D (p.out D A ρ).read t)
  | .tester p c => Out.truth (hasCtor (p.out D A ρ).read c)
  | .call f t ps => Out.invoke A f t (ps.mapM fun (p : Packet) => (p.out D A ρ).read)
  | .build c d ps =>
    Out.partialAt A (.adt d) ((ps.mapM fun (p : Packet) => (p.out D A ρ).read).map (V.ctor d c))
  | .sequence ps =>
    Out.partialAt A (.list .dyn) ((ps.mapM fun (p : Packet) => (p.out D A ρ).read).map V.list)
  | .casesOnVal p bs =>
    match (p.out D A ρ).read with
    | none => ⟨.rep .null, false⟩
    | some v => chooseArm ρ v (bs.map fun b => (b.1, fun η => b.2.out D A η))
termination_by p => sizeOf p
decreasing_by
  all_goals first | decreasing_tactic | skip
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    cases b
    simp at *
    omega

/-- The two target terms represented by a circuit. -/
inductive Term where
  | result (p : Packet)
  | guard (p : Packet)

/-- Value or guard-conjunction interpretation. -/
@[expose] noncomputable def Term.run (D : Decl) (A : Model) (ρ : Valuation) : Term → U
  | .result p => (p.out D A ρ).value
  | .guard p => .rep (.bool (p.out D A ρ).pass)

/-- First projection of the encoding. -/
@[expose] def Packet.body (p : Packet) : Term := .result p

/-- Finite sets of guards are kept as one conjunction. -/
@[expose] def Packet.guards (p : Packet) : List Term := [.guard p]

/-- Side conditions are asserted at the outer level of the query. -/
@[expose] def Passes (D : Decl) (A : Model) (ρ : Valuation) (p : Packet) : Prop :=
  ∀ g ∈ p.guards, Term.run D A ρ g = .rep (.bool true)

variable {A : Model} {t : Ty} {D : Decl} {ρ : Valuation} {p : Packet}

/-- The normalized guard list is true exactly on the guarded domain. -/
theorem passes_iff : Passes D A ρ p ↔ (p.out D A ρ).pass := by
  classical
  simp [Passes, Packet.guards, Term.run]

/-- Partial application filters precisely the underspecified cases. -/
theorem Out.read_partial (r : Option V) : (Out.partialAt A t r).read = r := by
  cases r <;> simp [partialAt, read]

/-- Decode a defined result as a conjunction of a value check and a guard. -/
theorem Out.read_some (o : Out) (v : V) :
    o.read = some v ↔ o.pass ∧ o.value = .rep v := by
  classical
  rcases o with ⟨u, g⟩
  cases g <;> cases u <;> simp [read]

/-- An error forced by a failed side condition cannot masquerade as a value. -/
theorem Out.read_false (o : Out) (h : ¬ o.pass) : o.read = none := by
  simp [read, h]

/-- Boolean literals never carry a failed guard. -/
theorem Out.read_truth (b : Bool) : (Out.truth b).read = some (.bool b) := by
  simp [truth, read]

end Papers.arxiv_2611_28916.Enc
