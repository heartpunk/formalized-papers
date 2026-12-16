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

public import Papers.arxiv_2611_28916.EncodeTree

public section

namespace Papers.arxiv_2611_28916.Enc

/-- Every native sort mentioned in the typing environment is well formed. -/
@[expose] def ContextWF (D : Decl) (T : Ctx) : Prop :=
  ∀ x t, T x = some t → Wf D t

/-- A bare MaybeVal is always a legal SMT sort. -/
@[expose] def SortWF (D : Decl) (s : Option Ty) : Prop :=
  ∀ t, s = some t → Wf D t

/-- The target typing relation for the paired term/side-condition circuit of C.3.
Each node checks the sorts at its inputs. The side channel consists of Boolean
tests and the guarded branch conditions of a match. -/
inductive Sorted (D : Decl) : Ctx → Packet → Prop where
  | literal {T v} : HasType D v .dyn → Wf D (native v) → Sorted D T (.literal v)
  | variableAt {T x} : SortWF D (T x) → Sorted D T (.variableAt x (T x))
  | cast {T p t} : Sorted D T p → Fits p.sort t → Wf D t → Sorted D T (.cast t p)
  | unary {T p op} : Sorted D T p → p.sort = some (Unary.input op) →
      Sorted D T (.unary op p)
  | binary {T p q op a b} : Sorted D T p → Sorted D T q →
      p.sort = some a → q.sort = some b →
      ((op = .eq ∧ a = b) ∨ (op ≠ .eq ∧ (a, b) = Binary.input op)) →
      Sorted D T (.binary op p q)
  | member {T p t} : Sorted D T p → p.sort = some .dyn → Wf D t →
      Sorted D T (.member p t)
  | tester {T p c ts d} : Sorted D T p → D.ctor c = some (ts, d) →
      Sorted D T (.tester p c)
  | call {T ps f ts t} : D.func f = some (ts, t) → Wf D t →
      (∀ p ∈ ps, Sorted D T p) → ps.map Packet.sort = ts.map some →
      Sorted D T (.call f t ps)
  | build {T ps c ts d} : D.ctor c = some (ts, d) → D.declared d →
      (∀ p ∈ ps, Sorted D T p) → ps.map Packet.sort = ts.map some →
      Sorted D T (.build c d ps)
  | sequence {T ps} : (∀ p ∈ ps, Sorted D T p) → (∀ p ∈ ps, p.sort = some .dyn) →
      Sorted D T (.sequence ps)
  | casesOnVal {T p d bs} : Sorted D T p → p.sort = some (.adt d) → bs ≠ [] →
      (∀ b ∈ bs, Pattern.Valid D d b.1) → (∀ b ∈ bs, Sorted D (branchCtx D T d b.1) b.2) →
      (∀ b ∈ bs, b.2.sort = some .dyn) → Sorted D T (.casesOnVal p bs)

variable {D : Decl} {T : Ctx} {p : Packet} {t : Ty} {e : Expr}

/-- Native literal sorts are well formed even when a dynamic injection hides a constructor. -/
theorem native_wf {v : V} (h : HasType D v t) : Wf D (native v) := by
  induction h using HasType.rec (motive_2 := fun _ _ _ => True) with
  | dyn _ ih => exact ih
  | ctor hd _ _ _ => exact hd
  | _ => trivial

/-- Target typing determines a well-formed result sort. -/
theorem Sorted.result (h : Sorted D T p) : SortWF D p.sort := by
  intro u hu
  cases h with
  | variableAt wf => exact wf _ hu
  | literal _ w | cast _ _ w | call _ w _ _ | build _ w _ _ => cases hu; exact w
  | @unary _ _ op _ _ => cases hu; cases op <;> trivial
  | @binary _ _ _ op _ _ _ _ _ _ _ => cases hu; cases op <;> trivial
  | _ => cases hu; trivial

/-- Casting always yields the requested sort, even when a redundant cast is elided. -/
theorem as_sort (p : Packet) (t : Ty) : (asTy p t).sort = some t := by
  unfold asTy
  split
  next h => exact h
  next => rfl

/-- Each allowed coercion preserves target typing. -/
theorem Sorted.coerce (h : Sorted D T p) (fit : Fits p.sort t) (w : Wf D t) :
    Sorted D T (asTy p t) := by
  unfold asTy
  split
  · exact h
  · exact .cast h fit w

/-- The dynamic wrapper accepts every input sort. -/
theorem fits_top (a : Option Ty) : Fits a .dyn := by
  cases a with
  | none => trivial
  | some t => cases t <;> trivial

/-- Type environments are extended by the sorts of bound variables. -/
theorem bind_wf (ht : ContextWF D T) (xs : List String) (ts : List Ty)
    (ws : ∀ a ∈ ts, Wf D a) : ContextWF D (bindMany T xs ts) := by
  induction xs generalizing ts with
  | nil => exact ht
  | cons x xs ih =>
    cases ts with
    | nil => exact ht
    | cons a ts =>
      intro y b hy
      rw [bindMany] at hy
      change (if y = x then some a else bindMany T xs ts y) = some b at hy
      split at hy
      · cases hy; exact ws _ List.mem_cons_self
      · exact ih ts (fun z hz => ws z (List.mem_cons_of_mem _ hz)) y b hy

/-- Branch typing is justified by the datatype signature. -/
theorem branch_wf {d : String} {b : Pattern} (hd : Good D) (ht : ContextWF D T)
    (decl : D.declared d) (ok : Pattern.Valid D d b) : ContextWF D (branchCtx D T d b) := by
  cases b with
  | var x =>
    apply bind_wf ht
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact decl
  | ctor c xs =>
    obtain ⟨ts, h, _⟩ := ok
    rw [branchCtx, h]
    exact bind_wf ht xs ts (hd.ctor _ _ _ h).2

/-- The special equality optimization preserves well-formedness of both argument ranks. -/
theorem operand_wf {a b : Option Ty} (op : Binary) (wa : SortWF D a) :
    Wf D (operands op a b).1 ∧ Wf D (operands op a b).2 := by
  unfold operands
  split
  · unfold comparison
    split
    · cases a with
      | none => exact ⟨trivial, trivial⟩
      | some t => exact ⟨wa t rfl, wa t rfl⟩
    · exact ⟨trivial, trivial⟩
  · cases op <;> exact ⟨trivial, trivial⟩

/-- Every emitted argument list matches the declared function or constructor rank. -/
theorem sorted_args (xs : List Item) (w : ∀ a ∈ xs.map (·.2.1), Wf D a)
    (hs : ∀ a ∈ xs, Sorted D T a.2.2) (fits : ∀ a ∈ xs, Fits a.2.2.sort a.2.1) :
    (∀ p ∈ xs.map arg, Sorted D T p) ∧
      (xs.map arg).map Packet.sort = (xs.map (·.2.1)).map some := by
  constructor
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (hs a ha).coerce (fits a ha) (w _ (List.mem_map_of_mem ha))
  · simp [List.map_map, Function.comp_def, arg, as_sort]

/-- Theorem 6.2 for the inferred term and its side conditions. -/
theorem sorted (hd : Good D) (ht : ContextWF D T) (h : Emits D T e p) : Sorted D T p := by
  induction h with
  | lit hv => exact .literal hv (native_wf hv)
  | var => exact .variableAt (ht _)
  | @un _ _ _ op _ fit ih =>
    exact .unary ((ih ht).coerce fit (by cases op <;> trivial)) (as_sort _ _)
  | @bin _ _ _ p q op _ _ a b ih ik =>
    have w := operand_wf (b := q.sort) op (ih ht).result
    refine .binary ((ih ht).coerce a w.1) ((ik ht).coerce b w.2) (as_sort _ _) (as_sort _ _) ?_
    by_cases eq : op = .eq
    · exact .inl ⟨eq, by simp [operands, eq]⟩
    · exact .inr ⟨eq, by simp [operands, eq]⟩
  | test w _ ih => exact .member ((ih ht).coerce (fits_top _) trivial) (as_sort _ _) w
  | testBad | testerBad => exact .literal (.dyn .bool) trivial
  | tester h _ ih => exact .tester (ih ht) h
  | app xs f _ fits ih =>
    obtain ⟨w, ws⟩ := hd.func _ _ _ f
    obtain ⟨a, b⟩ := sorted_args xs ws (fun i hi => ih i hi ht) fits
    exact .call f w a b
  | ctor xs c _ fits ih =>
    obtain ⟨w, ws⟩ := hd.ctor _ _ _ c
    obtain ⟨a, b⟩ := sorted_args xs ws (fun i hi => ih i hi ht) fits
    exact .build c w a b
  | list xs _ ih =>
    apply Sorted.sequence <;> intro y hy <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    · exact (ih a ha ht).coerce (fits_top _) trivial
    · exact as_sort _ _
  | matchE bs d _ fit ne ok _ ih ik =>
    refine .casesOnVal ((ih ht).coerce fit d) (as_sort _ _) (by simpa using ne) ?_ ?_ ?_
    all_goals
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    · exact ok a ha
    · exact (ik a ha (branch_wf hd ht d (ok a ha))).coerce (fits_top _) trivial
    · exact as_sort _ _

/-- Theorem 6.2 at a requested well-formed sort, used at Bool by checkSat. -/
theorem sorted_as (hd : Good D) (ht : ContextWF D T) (hw : Wf D t)
    (h : encodeAs D T e t = some p) : Sorted D T p ∧ p.sort = some t := by
  obtain ⟨q, emit, fit, rfl⟩ := of_encode h
  exact ⟨(sorted hd ht emit).coerce fit hw, as_sort _ _⟩

end Papers.arxiv_2611_28916.Enc
