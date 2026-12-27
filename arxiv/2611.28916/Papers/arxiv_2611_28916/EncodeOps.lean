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

public import Papers.arxiv_2611_28916.EncodeTarget

public section

namespace Papers.arxiv_2611_28916.Enc

variable {D : Decl} {A : Model} {θ : Env} {ρ : Valuation} {T : Ctx}
  {p : Packet} {v w z : V} {s : Option Ty} {r : Option V} {t : Ty}

/-- Every valid source value has its canonical native type. -/
theorem native_type (h : HasType D v t) : HasType D v (native v) := by
  induction h using HasType.rec (motive_2 := fun _ _ _ => True) with
  | null => exact .null
  | bool => exact .bool
  | nat => exact .nat
  | rat => exact .rat
  | str => exact .str
  | listArgs _ elems _ => exact .list trivial (fun v hv => .dyn (Args.replicate.mp elems v hv))
  | ctor d c a _ => exact .ctor d c a
  | dyn _ ih => exact ih
  | nil | cons => trivial

/-- If the operator succeeds, its operands and result have the native types.
Partial cases include a zero divisor and nonpositive rational subtraction. -/
theorem unary_types {op : Unary} (hv : HasType D v .dyn)
    (h : op.eval v = some z) : HasType D v op.input ∧ HasType D z op.output := by
  cases op <;> cases v <;> simp [Unary.eval] at h
  · subst z; exact ⟨.bool, .bool⟩
  · subst z; exact ⟨native_type hv, .nat⟩

/-- Rational results are represented only when strictly positive. -/
theorem positive_type {q : Rat} (h : positive q = some z) : HasType D z .rat := by
  unfold positive at h
  split at h
  · cases h; exact .rat
  · contradiction

/-- Binary evaluation is strict even at equality. The exact ranks are checked
on successful inputs independently of the target implementation. -/
theorem binary_types {op : Binary} (hv : HasType D v .dyn) (hw : HasType D w .dyn)
    (h : op.eval v w = some z) :
    HasType D v op.input.1 ∧ HasType D w op.input.2 ∧ HasType D z op.output := by
  cases op with
  | eq => simp [Binary.eval] at h; subst z; exact ⟨hv, hw, .bool⟩
  | cons =>
    cases w <;> simp [Binary.eval] at h
    subst z
    have hh := native_type hw
    cases hh with
    | listArgs wt hs =>
      exact ⟨hv, native_type hw, .list wt (by
        rw [List.forall_mem_cons]; exact ⟨hv, Args.replicate.mp hs⟩)⟩
  | mem =>
    cases w <;> simp [Binary.eval] at h
    subst z
    exact ⟨hv, native_type hw, .bool⟩
  | and | or =>
    cases v <;> try contradiction
    all_goals cases w <;> try contradiction
    simp [Binary.eval] at h
    subst z; exact ⟨.bool, .bool, .bool⟩
  | add | sub =>
    cases v <;> try contradiction
    all_goals cases w <;> try contradiction
    simp [Binary.eval] at h
    subst z; exact ⟨.nat, .nat, .nat⟩
  | div | mod =>
    cases v <;> try contradiction
    all_goals cases w <;> try contradiction
    simp [Binary.eval] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨.nat, .nat, .nat⟩
  | lt =>
    cases v <;> try contradiction
    all_goals cases w <;> try contradiction
    simp [Binary.eval] at h
    subst z; exact ⟨.nat, .nat, .bool⟩
  | radd | rsub | rmul | rdiv =>
    cases v <;> try contradiction
    all_goals cases w <;> try contradiction
    simp [Binary.eval] at h
    exact ⟨.rat, .rat, positive_type h⟩

/-- A source result has the native output type, or dynamic type for MaybeVal. -/
@[expose] def Result (D : Decl) (s : Option Ty) (r : Option V) : Prop :=
  ∀ v, r = some v → HasType D v (s.getD .dyn)

/-- Both preservation and reflection are captured by agreement of the decoded result.
The second component tracks the type needed for erasing identity casts. -/
@[expose] def Exact (D : Decl) (A : Model) (ρ : Valuation) (p : Packet)
    (r : Option V) : Prop :=
  (p.out D A ρ).read = r ∧ Result D p.sort r

/-- An available value always belongs to Val. -/
theorem Result.dyn (h : Result D s r) (hr : r = some v) : HasType D v .dyn :=
  .dyn (h v hr)

/-- Projecting a value of the right type does not change it. -/
theorem project_ok (h : HasType D v t) : project D t (some v) = some v := by
  simp [project, h]

/-- A successful cast is exact and proves its own type test. -/
theorem project_some : project D t r = some v ↔ r = some v ∧ HasType D v t := by
  classical
  cases r with
  | none => simp [project]
  | some u =>
    by_cases h : HasType D u t
    · simp [project, h]; intro he; exact he ▸ h
    · simp [project, h]; intro he; exact he ▸ h

/-- Every emitted cast has its stated guarded meaning, including identity casts. -/
theorem Exact.cast (h : Exact D A ρ p r) (t : Ty) :
    ((asTy p t).out D A ρ).read = project D t r := by
  unfold asTy
  split
  next hs =>
    rw [h.1]
    cases r with
    | none => rfl
    | some v =>
      have hv := h.2 v rfl
      rw [hs] at hv
      exact (project_ok hv).symm
  next => rw [Packet.out, Out.read_partial, h.1]

/-- Conversion to the dynamic wrapper preserves every defined source value. -/
theorem Exact.wrap (h : Exact D A ρ p r) : ((asTy p .dyn).out D A ρ).read = r := by
  rw [h.cast]
  cases r with
  | none => rfl
  | some _ => exact project_ok (h.2.dyn rfl)

/-- Equality at two equal native sorts needs no wrapper. -/
theorem comparison_types {a b : Option Ty} (hv : HasType D v (a.getD .dyn))
    (hw : HasType D w (b.getD .dyn)) :
    HasType D v (comparison a b) ∧ HasType D w (comparison a b) := by
  unfold comparison
  split
  · subst b; exact ⟨hv, hw⟩
  · exact ⟨.dyn hv, .dyn hw⟩

/-- The source and target unary operators agree, including failure. -/
theorem unary_agree (op : Unary) (h : Result D s r) :
    (project D op.input r).bind op.eval = r.bind op.eval ∧
    Result D (some op.output) (r.bind op.eval) := by
  cases r with
  | none => exact ⟨rfl, fun _ he => by cases he⟩
  | some v =>
    have hv := h.dyn rfl
    have keep : (project D op.input (some v)).bind op.eval = op.eval v := by
      by_cases ht : HasType D v op.input
      · rw [project_ok ht]; rfl
      · simp [project, ht]
        cases he : op.eval v with
        | none => rfl
        | some z => exact (ht (unary_types hv he).1).elim
    exact ⟨keep, fun _ he => (unary_types hv he).2⟩

/-- The two operand coercions must both succeed if evaluation produced a value. -/
theorem binary_agree {a b : Option Ty} {l : Option V} (op : Binary)
    (h : Result D a r) (k : Result D b l) :
    (do op.eval (← project D (operands op a b).1 r) (← project D (operands op a b).2 l)) =
      (do op.eval (← r) (← l) : Option V) ∧
    Result D (some op.output) (do op.eval (← r) (← l)) := by
  classical
  have ok : ∀ x y z, r = some x → l = some y → op.eval x y = some z →
      HasType D x (operands op a b).1 ∧ HasType D y (operands op a b).2 ∧
        HasType D z op.output := by
    intro x y z hx hy e
    have m := binary_types (h.dyn hx) (k.dyn hy) e
    unfold operands
    split
    · obtain ⟨hv, hw⟩ := comparison_types (h x hx) (k y hy)
      exact ⟨hv, hw, m.2.2⟩
    · exact m
  constructor
  · apply Option.ext
    intro z
    simp only [Bind.bind, Option.bind_eq_some_iff, project_some]
    constructor
    · rintro ⟨x, ⟨hx, _⟩, y, ⟨hy, _⟩, e⟩
      exact ⟨x, hx, y, hy, e⟩
    · rintro ⟨x, hx, y, hy, e⟩
      obtain ⟨hv, hw, _⟩ := ok x y z hx hy e
      exact ⟨x, ⟨hx, hv⟩, y, ⟨hy, hw⟩, e⟩
  · intro z he
    simp only [Bind.bind, Option.bind_eq_some_iff] at he
    obtain ⟨x, hx, y, hy, e⟩ := he
    exact (ok x y z hx hy e).2.2

end Papers.arxiv_2611_28916.Enc
