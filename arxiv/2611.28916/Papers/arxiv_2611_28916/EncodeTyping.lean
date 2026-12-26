module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
gradual typing rules. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeTree

/-! # Gradual typing (Appendix C.6, Theorem 6.1)

Symbolic expressions synthesize native sorts before any requested coercion.
Typing at Val can be used in a native position later, so the induction proves
encodability at every type consistent with the assigned type.
-/

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Two types agree or one of them is the dynamic type Val. -/
@[expose] def Consistent (t u : Ty) : Prop := t = u ∨ t = .dyn ∨ u = .dyn

/-- The expected argument type and the type derived for that argument. -/
abbrev Operand := Expr × Ty × Ty

/-- A branch records its pattern, body and the body's type under the pattern. -/
abbrev TypedArm := Pattern × Expr × Ty

/-- Appendix C.6. A vector of premises pairs argument expressions with their types.
The branch contexts in a match require the patterns to bind their declared fields. -/
inductive Typed (D : Decl) : Ctx → Expr → Ty → Prop where
  | lit {T v t} : HasType D v t → t ≠ .dyn → Typed D T (.lit v) t
  | known {T x t u} : T x = some t → Wf D u → (u = t ∨ t = .dyn) → Typed D T (.var x) u
  | unknown {T x t} : T x = none → Wf D t → Typed D T (.var x) t
  | ctor {T c d} (xs : List Operand) : D.ctor c = some (xs.map (·.2.1), d) →
      (∀ a ∈ xs, Typed D T a.1 a.2.2) → (∀ a ∈ xs, Consistent a.2.1 a.2.2) →
      Typed D T (.ctor c (xs.map Prod.fst)) (.adt d)
  | app {T f t} (xs : List Operand) : D.func f = some (xs.map (·.2.1), t) →
      (∀ a ∈ xs, Typed D T a.1 a.2.2) → (∀ a ∈ xs, Consistent a.2.1 a.2.2) →
      Typed D T (.app f (xs.map Prod.fst)) t
  | un {T e t} {op : Unary} : Wf D op.input → Typed D T e t → Consistent op.input t →
      Typed D T (.un op e) op.output
  | bin {T e f t u} {op : Binary} : Wf D op.input.1 → Wf D op.input.2 →
      Typed D T e t → Typed D T f u → Consistent op.input.1 t → Consistent op.input.2 u →
      Typed D T (.bin op e f) op.output
  | test {T e t u} : Typed D T e u → Typed D T (.test e t) .bool
  | tester {T e c u} : Typed D T e u → Typed D T (.isCtor e c) .bool
  | list {T t} (xs : List (Expr × Ty)) :
      (∀ a ∈ xs, Typed D T a.1 a.2) → (∀ a ∈ xs, Consistent t a.2) →
      Typed D T (.list (xs.map Prod.fst)) (.list t)
  | matchE {T e d t u} (bs : List TypedArm) :
      D.declared d → Typed D T e u → Consistent (.adt d) u → Wf D t →
      bs ≠ [] → (∀ b ∈ bs, Pattern.Valid D d b.1) →
      (∀ b ∈ bs, Typed D (branchCtx D T d b.1) b.2.1 b.2.2) →
      (∀ b ∈ bs, Consistent t b.2.2) →
      Typed D T (.matchE e d (bs.map fun b => (b.1, b.2.1))) t

variable {D : Decl} {T : Ctx} {v : V} {t u : Ty} {e : Expr}

/-- The inserted coercion is available in every consistent position. -/
@[expose] def Supports (s : Option Ty) (t : Ty) : Prop :=
  ∀ u, Consistent u t → Fits s u

/-- A native term may be kept at its own sort. -/
private theorem fits_same (t : Ty) : Fits (some t) t := by
  induction t <;> simp_all [Fits]

/-- All sorts can be converted to Val, possibly adding definedness checks. -/
private theorem fits_val (s : Option Ty) : Fits s .dyn := by
  cases s with
  | none => trivial
  | some t => cases t <;> trivial

/-- A native result can be used at any type consistent with it. -/
private theorem supports_native (t : Ty) : Supports (some t) t := by
  rintro u (rfl | rfl | rfl)
  · exact fits_same _
  · exact fits_val _
  · cases u <;> trivial

/-- Sequence literals start at Seq(Val) and admit recursive projections. -/
private theorem supports_sequence (t : Ty) : Supports (some (.list .dyn)) (.list t) := by
  rintro u (rfl | rfl | h)
  · cases t <;> trivial
  · trivial
  · contradiction

/-- Native literal encoding also covers lists and constructor values. -/
private theorem supports_lit (hv : HasType D v t) (ht : t ≠ .dyn) :
    Supports (some (native v)) t := by
  cases hv with
  | dyn => contradiction
  | listArgs => exact supports_sequence _
  | _ => exact supports_native _

/-- Equality compares directly at a common non-MaybeVal sort. All other
operators have the statically prescribed operand sorts. -/
private theorem input_fits {s r : Option Ty} {op : Binary}
    (l : Fits s op.input.1) (k : Fits r op.input.2) :
    Fits s (operands op s r).1 ∧ Fits r (operands op s r).2 := by
  by_cases eq : op = .eq
  · subst op
    by_cases same : s = r
    · subst r
      cases s with
      | none => exact ⟨fits_val _, fits_val _⟩
      | some t =>
        simp only [operands, comparison, ite_true, Option.getD_some]
        exact ⟨fits_same t, fits_same t⟩
    · simp only [operands, comparison, ite_true, ite_eq_right same]
      exact ⟨fits_val _, fits_val _⟩
  · simp only [operands, ite_eq_right eq]
    exact ⟨l, k⟩

/-- Gather the pointwise witnesses without assuming that source terms are distinct. -/
private theorem gather {α β γ : Type} {xs : List α}
    (src : α → γ) (dest : β → γ) (P : β → Prop)
    (h : ∀ a ∈ xs, ∃ b, dest b = src a ∧ P b) :
    ∃ ys : List β, ys.map dest = xs.map src ∧ ∀ b ∈ ys, P b := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, eq, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, tail, rest⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨y :: ys, by rw [List.map_cons, List.map_cons, eq, tail], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hy
    · exact rest b hmem

/-- Well-typed arguments can be encoded at their declaration's parameter types. -/
private theorem gather_args {xs : List Operand}
    (hc : ∀ a ∈ xs, Consistent a.2.1 a.2.2)
    (ih : ∀ a ∈ xs, ∃ p, Emits D T a.1 p ∧ Supports p.sort a.2.2) :
    ∃ ys : List Item, ys.map Prod.fst = xs.map Prod.fst ∧
      ys.map (·.2.1) = xs.map (·.2.1) ∧
      (∀ a ∈ ys, Emits D T a.1 a.2.2) ∧ (∀ a ∈ ys, Fits a.2.2.sort a.2.1) := by
  have picks := gather (xs := xs) (fun a => (a.1, a.2.1))
    (fun a : Item => (a.1, a.2.1)) (fun a => Emits D T a.1 a.2.2 ∧ Fits a.2.2.sort a.2.1)
  obtain ⟨ys, heq, h⟩ := picks (by
    intro a ha
    obtain ⟨p, hp, hs⟩ := ih a ha
    exact ⟨(a.1, a.2.1, p), rfl, hp, hs _ (hc a ha)⟩)
  refine ⟨ys, ?_, ?_, fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩
  · simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) heq
  · simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) heq

/-- The synthesized sort fits every position consistent with the derived source type. -/
theorem Typed.supports (h : Typed D T e t) :
    ∃ p, Emits D T e p ∧ Supports p.sort t := by
  induction h with
  | lit hv hn => exact ⟨_, .lit (.dyn hv), supports_lit hv hn⟩
  | known hx _ compatible =>
    refine ⟨_, .var, ?_⟩
    rw [Packet.sort, hx]
    rcases compatible with rfl | rfl
    · exact supports_native _
    · intro u _
      cases u <;> trivial
  | unknown hx _ =>
    refine ⟨_, .var, ?_⟩
    rw [Packet.sort, hx]
    intro u _
    cases u <;> trivial
  | ctor _ defn _ hc ih =>
    obtain ⟨ys, exprs, types, emits, fits⟩ := gather_args hc ih
    rw [← exprs]
    rw [← types] at defn
    exact ⟨_, .ctor ys defn emits fits, supports_native _⟩
  | app _ defn _ hc ih =>
    obtain ⟨ys, exprs, types, emits, fits⟩ := gather_args hc ih
    rw [← exprs]
    rw [← types] at defn
    exact ⟨_, .app ys defn emits fits, supports_native _⟩
  | un _ _ hc ih =>
    obtain ⟨p, hp, hs⟩ := ih
    exact ⟨_, .un hp (hs _ hc), supports_native _⟩
  | @bin _ _ _ _ _ op _ _ _ _ hc hd ih₁ ih₂ =>
    obtain ⟨p, hp, hs⟩ := ih₁
    obtain ⟨q, hq, ht⟩ := ih₂
    obtain ⟨l, r⟩ := input_fits (op := op) (hs _ hc) (ht _ hd)
    exact ⟨_, .bin hp hq l r, supports_native _⟩
  | @test _ _ t _ _ ih =>
    obtain ⟨p, hp, _⟩ := ih
    by_cases hw : Wf D t
    · exact ⟨_, .test hw hp, supports_native _⟩
    · exact ⟨_, .testBad hw, supports_native _⟩
  | @tester _ _ c _ _ ih =>
    obtain ⟨p, hp, _⟩ := ih
    cases hd : D.ctor c with
    | none => exact ⟨_, .testerBad hd, supports_native _⟩
    | some d =>
      cases d
      exact ⟨_, .tester hd hp, supports_native _⟩
  | @list T _ xs _ _ ih =>
    have picks := gather (xs := xs) Prod.fst (fun a : Expr × Packet => a.1)
      (fun a => Emits D T a.1 a.2)
    obtain ⟨ys, exprs, emits⟩ := picks (by
      intro a ha
      obtain ⟨p, hp, _⟩ := ih a ha
      exact ⟨(a.1, p), rfl, hp⟩)
    rw [← exprs]
    exact ⟨_, .list ys emits, supports_sequence _⟩
  | @matchE T _ d _ _ bs hd _ hc _ ne valid _ _ scrutinee arms =>
    obtain ⟨p, hp, hs⟩ := scrutinee
    have picks := gather (xs := bs) (fun a => (a.1, a.2.1)) (fun a : Arm => (a.1, a.2.1))
      (fun a => Pattern.Valid D d a.1 ∧ Emits D (branchCtx D T d a.1) a.2.1 a.2.2)
    obtain ⟨ys, exprs, hys⟩ := picks (by
      intro b hb
      obtain ⟨q, hq, _⟩ := arms b hb
      exact ⟨(b.1, b.2.1, q), rfl, valid b hb, hq⟩)
    have hy : ys ≠ [] := by
      intro h
      subst ys
      exact ne (List.map_eq_nil_iff.mp exprs.symm)
    rw [← exprs]
    refine ⟨_, .matchE ys hd hp (hs _ hc) hy
      (fun a ha => (hys a ha).1) (fun a ha => (hys a ha).2), ?_⟩
    intro u _
    cases u <;> trivial

/-- Theorem 6.1 (Expression Encoder Totality), with the requested final coercion. -/
theorem total (h : Typed D T e t) : ∃ p, encodeAs D T e t = some p := by
  obtain ⟨p, hp, hs⟩ := h.supports
  have hq : EmitsAs D T e t (asTy p t) := ⟨p, hp, hs t (.inl rfl), rfl⟩
  unfold encodeAs
  split
  · exact ⟨_, rfl⟩
  · exact False.elim (by apply ‹¬ ∃ p, EmitsAs D T e t p›; exact ⟨_, hq⟩)

end Papers.arxiv_2611_28916.Enc
