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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.Automaton

public section

namespace Papers.derivative_guided_symbolic_execution

/-! Concrete coverage of syntax/ltlf.ml:119–154 and syntax/srl.ml:57–122,
202–264 for named effect events. The two source rewrites refuted below are
retained, never used as general equivalences. -/

namespace SFA

variable {A : Type}

/-- The artifact's syntactic length classification, including its empty case. -/
inductive Width where
  | empty
  | fixed (n : Nat)
  | unknown
  deriving DecidableEq

/-- Length of each expression as classified by has_len_aux. -/
@[expose] def width : SFA A → Width
  | .zero => .empty
  | .eps => .fixed 0
  | .any | .atom _ => .fixed 1
  | .neg _ => .unknown
  | .star r => match r.width with
    | .empty => .empty
    | .fixed 0 => .fixed 0
    | _ => .unknown
  | .seq r t => match r.width, t.width with
    | .empty, _ | _, .empty => .empty
    | .fixed m, .fixed n => .fixed (m + n)
    | _, _ => .unknown
  | .alt r t => match r.width, t.width with
    | .empty, w | w, .empty => w
    | .fixed m, .fixed n => if m = n then .fixed m else .unknown
    | _, _ => .unknown
  | .meet r t => match r.width, t.width with
    | .empty, _ | _, .empty => .empty
    | .fixed m, .fixed n => if m = n then .fixed m else .unknown
    | _, _ => .unknown
  | .diff r t => match r.width, t.width with
    | .empty, _ => .empty
    | w, .empty => w
    | .fixed m, .fixed n => if m = n then .fixed m else .unknown
    | _, _ => .unknown

/-- Specialization of an intersection with a single arbitrary event. -/
@[expose] def single : SFA A → SFA A
  | .zero | .eps => .zero
  | .any => .any
  | .atom a => .atom a
  | .alt r t => .alt r.single t.single
  | .meet r t => .meet r.single t.single
  | .diff r t => .diff r.single t.single
  | .star r => r.single
  | .neg r => .meet .any (.neg r)
  | .seq r t => match r.width with
    | .empty => .zero
    | .fixed 0 => t.single
    | .fixed 1 => r
    | _ => .meet .any (.seq r t)

/-- Two unknown widths do not count as aligned. -/
@[expose] def aligned (r t : SFA A) : Bool :=
  decide (r.width = t.width ∧ r.width ≠ .unknown)

/-- Nonaligned union after simplification. -/
@[expose] def joinBase (r t : SFA A) : SFA A :=
  match r.width, t.width with
  | .empty, _ => t
  | _, .empty => r
  | _, _ => .alt r t

/-- Nonaligned intersection after simplification. -/
@[expose] def meetBase (r t : SFA A) : SFA A :=
  if r.width = .empty ∨ t.width = .empty then .zero else
    match r, t with
    | .any, u | u, .any => u.single
    | _, _ => .meet r t

/-- Aligned union on already simplified operands, including the literal
cross-product rewrite in srl.ml:212–213. -/
@[expose] def join : SFA A → SFA A → SFA A
  | .star .any, _ | _, .star .any => .star .any
  | .seq a b, .seq c d => if aligned a c then .seq (join a c) (join b d)
    else joinBase (.seq a b) (.seq c d)
  | r, t => joinBase r t

/-- Aligned intersection on already simplified operands. -/
@[expose] def intersect : SFA A → SFA A → SFA A
  | .star .any, t | t, .star .any => t
  | .seq a b, .seq c d => if aligned a c then .seq (intersect a c) (intersect b d)
    else meetBase (.seq a b) (.seq c d)
  | r, t => meetBase r t

/-- Evaluate the syntactic rules for effect events. The aligned operators
process their simplified children without another recursive normalization pass. -/
@[expose] def simplify : SFA A → SFA A
  | .alt r t => join r.simplify t.simplify
  | .meet r t => intersect r.simplify t.simplify
  | .seq r t =>
    let a := r.simplify
    let b := t.simplify
    match a.width, b.width with
    | .empty, _ | _, .empty => .zero
    | .fixed 0, _ => b
    | _, .fixed 0 => a
    | _, _ => .seq a b
  | .star r =>
    let a := r.simplify
    match a.width with
    | .empty => .zero
    | .fixed 0 => .eps
    | _ => .star a
  | .diff r t =>
    let a := r.simplify
    let b := t.simplify
    match a.width, b.width with
    | .empty, _ => .zero
    | _, .empty => a
    | _, _ => .diff a b
  | .neg (.neg r) => r.simplify
  | .neg r => match r.simplify with
    | .neg a => a
    | a => .neg a
  | r => r

/-- The cross pair false,true distinguishes the two languages even with
equal positive widths, disjoint tests and nonempty branches. -/
theorem aligned_union_gap :
    let x : SFA Bool := .atom false
    let y : SFA Bool := .atom true
    let r := (x.seq x).alt (y.seq y)
    let f := fun a (_ : Unit) (e : Bool) => decide (a = e)
    aligned x y = true ∧ accepts f () r [false, true] = false ∧
      accepts f () r.simplify [false, true] = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- The empty-star case of srl.ml:241–246 drops ε. -/
theorem star_gap :
    let r : SFA Bool := .star .zero
    r.nullable = true ∧ r.simplify.nullable = false := by
  exact ⟨rfl, rfl⟩

/-- Temporal forms occurring after expanding nextP and rI. -/
inductive Spec (A : Type) where
  | now (a : A)
  | next (r : Spec A)
  | alwaysNo (a : A)
  | untilNo (a : A) (r : Spec A)
  | eventually (r : Spec A)
  | seq (r t : Spec A)
  | meet (r t : Spec A)
  | alt (r t : Spec A)

/-- An event checks the current position and leaves its suffix arbitrary. -/
@[expose] def Spec.raw : Spec A → SFA A
  | .now a => .seq (.atom a) (.star .any)
  | .next r => .seq .any r.raw
  | .alwaysNo a => .star (.diff .any (.atom a))
  | .untilNo a r => .seq (.star (.diff .any (.atom a))) r.raw
  | .eventually r => .seq (.star .any) r.raw
  | .seq r t => .seq r.raw t.raw
  | .meet r t => .meet r.raw t.raw
  | .alt r t => .alt r.raw t.raw

end SFA

namespace Linked.Contract

/-- Four distinct predicate names in the linked-list specification. -/
inductive Name where
  | hit
  | key
  | clash
  | detach
  deriving DecidableEq

/-- automata_preds.ml:1–3. -/
@[expose] def nextP : SFA.Spec Name :=
  .eventually (.meet (.now .hit) (.next (.alwaysNo .key)))

/-- ri.ml:1–5. -/
@[expose] def ri : SFA.Spec Name :=
  .alt (.alwaysNo .clash) (.untilNo .clash (.now .detach))

/-- The precondition translated on its own. -/
@[expose] def before : SFA Name := nextP.raw.simplify

/-- The continuation after the call boundary. -/
@[expose] def tail : SFA Name := ri.raw.simplify

/-- The postcondition translated as a single syntactic tree. -/
@[expose] def afterCall : SFA Name := (nextP.seq ri).raw.simplify

/-- The context after simplifying the aligned single-event tests. -/
theorem before_eq :
    before = .seq (.star .any) (.seq (.atom .hit) (.star (.diff .any (.atom .key)))) := by
  rfl

/-- Computing both sides independently selects the split initializer. -/
theorem selected : SFA.split before afterCall = some tail := by
  apply (SFA.split_iff ..).mpr
  rfl

end Linked.Contract

namespace Linked.RemoveAux

/-- The pointer predicates retain their meanings. The two new atoms test
a different value at the head and any value write at the head. -/
inductive Test where
  | ptr (n : Contract.Name)
  | otherVal
  | headKey
  deriving DecidableEq

/-- automata_preds.ml:1–3,9–11. Neither conjunct permits a subsequent
overwrite of the cell it tests. -/
@[expose] def context : SFA.Spec Test :=
  let last := fun hit key => SFA.Spec.eventually (.meet (.now hit) (.next (.alwaysNo key)))
  .meet (last (.ptr .hit) (.ptr .key)) (last .otherVal .headKey)

/-- ri.ml:1–5. -/
@[expose] def effectSpec : SFA.Spec Test :=
  .alt (.alwaysNo (.ptr .clash)) (.untilNo (.ptr .clash) (.now (.ptr .detach)))

/-- Compile both initial last-write obligations as a single precondition. -/
@[expose] def before := context.raw.simplify

/-- Compile the complete concatenation without assuming the split will succeed. -/
@[expose] def afterCall := (context.seq effectSpec).raw.simplify

/-- The obligation on events emitted after entry to the loop. -/
@[expose] def tail := effectSpec.raw.simplify

/-- Independent simplification really does select the fixed boundary. -/
theorem selected : SFA.split before afterCall = some tail := by
  apply (SFA.split_iff ..).mpr
  rfl

/-- Both last-write tests survive simplification as separate conjuncts. -/
theorem before_eq : before =
    .meet (.seq (.star .any) (.seq (.atom (.ptr .hit))
      (.star (.diff .any (.atom (.ptr .key))))))
    (.seq (.star .any) (.seq (.atom .otherVal) (.star (.diff .any (.atom .headKey))))) := by
  rfl

end Linked.RemoveAux

end Papers.derivative_guided_symbolic_execution
