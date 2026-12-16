module

/- Source paper attribution (adapted work):
Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen,
“Compositional Correctness and Completeness for Symbolic Partial Order Reduction”,
CONCUR 2023, article 9. https://doi.org/10.4230/LIPIcs.CONCUR.2023.9
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties.
This AI-assisted adaptation gives Lean definitions, proofs and checks. No endorsement
by the authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_por.Equivalence

public section

namespace Papers.compositional_symbolic_por

/-- Arithmetic reads in Definition 3.7. -/
@[expose] def Expr.reads (x : Var) : Expr → Prop
  | .num _ => False
  | .var y => x = y
  | .add a b => a.reads x ∨ b.reads x

/-- Guard reads in Definition 3.7. -/
@[expose] def Guard.reads (x : Var) : Guard → Prop
  | .yes | .no => False
  | .neg b => b.reads x
  | .and a b => a.reads x ∨ b.reads x
  | .le a b => a.reads x ∨ b.reads x

/-- Variables read by an event. -/
@[expose] def Event.reads (x : Var) : Event → Prop
  | .test b => b.reads x
  | .write w => w.e.reads x

/-- Variables written by an event. -/
@[expose] def Event.writes (x : Var) : Event → Prop
  | .test _ => False
  | .write w => x = w.x

/-- Definition 3.7. No write/write or either write/read overlap. -/
@[expose] def Free (a b : Event) : Prop :=
  (∀ x, a.writes x → ¬ b.writes x) ∧
  (∀ x, a.writes x → ¬ b.reads x) ∧
  (∀ x, b.writes x → ¬ a.reads x)

/-- The concrete case restricts the same condition to assignments. -/
@[expose] def FreeWrites (a b : Write) : Prop := Free (.write a) (.write b)

/-- Interference freedom is symmetric. -/
theorem Free.symm {a b : Event} (h : Free a b) : Free b a :=
  ⟨fun x hb ha => h.1 x ha hb, h.2.2, h.2.1⟩

/-- Substitution into an expression ignores updates outside its read set. -/
theorem Expr.ignore {x : Var} {a : Expr} (h : ¬ a.reads x) (σ : Sub) (e : Expr) :
    a.sub (setVar σ x e) = a.sub σ := by
  induction a with
  | num => rfl
  | var y =>
    have hy : y ≠ x := fun eq => h eq.symm
    simp only [sub, setVar, ite_eq_right hy]
  | add a b ha hb =>
    rw [sub, sub, ha (fun e => h (.inl e)), hb (fun e => h (.inr e))]

/-- The corresponding read-set lemma for guards. -/
theorem Guard.ignore {x : Var} {a : Guard} (h : ¬ a.reads x) (σ : Sub) (e : Expr) :
    a.sub (setVar σ x e) = a.sub σ := by
  induction a with
  | yes | no => rfl
  | neg _ ih => rw [sub, sub, ih h]
  | and a b ha hb =>
    rw [sub, sub, ha (fun t => h (.inl t)), hb (fun t => h (.inr t))]
  | le a b =>
    rw [sub, sub, Expr.ignore (a := a) (fun t => h (.inl t)),
      Expr.ignore (a := b) (fun t => h (.inr t))]

variable {α : Type}

/-- Independent updates to two different locations commute. -/
theorem set_comm (m : Var → α) {x y : Var} (h : x ≠ y) (a b : α) :
    setVar (setVar m x a) y b = setVar (setVar m y b) x a := by
  funext z
  by_cases hz : z = x
  · subst z
    simp [setVar, h]
  · simp [setVar, hz]

/-- Exchange the last two events without changing the multiset. -/
theorem perm_swap (t : Trace α) (a b : α) :
    ((t.snoc a).snoc b).events.Perm ((t.snoc b).snoc a).events := by
  simp only [Trace.events, List.append_assoc, List.singleton_append]
  exact (List.Perm.swap b a []).append_left _

/-- For independent writes, neither right hand side sees the other update. -/
theorem swap_writes (t : Sym) {a b : Write} (h : FreeWrites a b) :
    SEq ((t.snoc (.write a)).snoc (.write b)) ((t.snoc (.write b)).snoc (.write a)) := by
  refine ⟨perm_swap _ _ _, ?_, fun _ => .rfl⟩
  intro σ
  have ha : ¬ a.e.reads b.x := h.2.2 _ rfl
  have hb : ¬ b.e.reads a.x := h.2.1 _ rfl
  have ne : a.x ≠ b.x := h.1 _ rfl
  simp only [finalSub, Expr.ignore ha, Expr.ignore hb]
  exact set_comm _ ne _ _

/-- A guard unaffected by a write may be moved before it. -/
theorem swap_test (t : Sym) {w : Write} {b : Guard} (h : Free (.write w) (.test b)) :
    SEq ((t.snoc (.write w)).snoc (.test b)) ((t.snoc (.test b)).snoc (.write w)) := by
  refine ⟨perm_swap _ _ _, fun _ => rfl, ?_⟩
  intro v
  have hb : ¬ b.reads w.x := h.2.1 _ rfl
  simp only [Feasible, pc, subst, finalSub, Guard.ignore hb]

/-- Swapping any adjacent independent pair after a common symbolic prefix. -/
theorem swap_free (t : Sym) {a b : Event} (h : Free a b) :
    SEq ((t.snoc a).snoc b) ((t.snoc b).snoc a) := by
  cases a <;> cases b
  · exact swap_writes t h
  · exact swap_test t h
  · exact (swap_test t h.symm).symm
  · refine ⟨perm_swap _ _ _, fun _ => rfl, ?_⟩
    intro v
    simp only [Feasible, pc, subst, finalSub, Guard.eval, Bool.and_eq_true]
    exact ⟨fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩⟩

/-- The concrete swap follows by evaluating the symbolic swap at every valuation. -/
theorem swap_concrete (t : Con) {a b : Write} (h : FreeWrites a b) :
    CEq ((t.snoc a).snoc b) ((t.snoc b).snoc a) :=
  ⟨perm_swap _ _ _, fun v => writes_store v (swap_writes (liftWrites t) h)⟩

/-- Theorem 3.8 and §5.2. Generate the least equivalence by adjacent exchanges
at arbitrary positions, parametric in the independence relation. -/
inductive Reorder (I : α → α → Prop) : Trace α → Trace α → Prop where
  | swap (t z : Trace α) {a b : α} (h : I a b) :
      Reorder I (((t.snoc a).snoc b).cat z) (((t.snoc b).snoc a).cat z)
  | refl (t : Trace α) : Reorder I t t
  | symm {t u} (h : Reorder I t u) : Reorder I u t
  | trans {t u w} (h : Reorder I t u) (k : Reorder I u w) : Reorder I t w

variable {I : α → α → Prop} {t u : Trace α}

/-- Reorder is an equivalence for every generating relation. -/
theorem reorder_equivalence (I : α → α → Prop) : Equivalence (Reorder I) :=
  ⟨.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- Universal property of the generated equivalence. -/
theorem Reorder.least (h : Reorder I t u) {E : Trace α → Trace α → Prop} (eq : Equivalence E)
    (base : ∀ p z a b, I a b →
      E (((Trace.snoc p a).snoc b).cat z) (((Trace.snoc p b).snoc a).cat z)) : E t u := by
  induction h with
  | swap p z h => exact base p z _ _ h
  | refl => exact eq.refl _
  | symm _ ih => exact eq.symm ih
  | trans _ _ ih jh => exact eq.trans ih jh

/-- Reordering is stable under extension by another event. -/
theorem Reorder.snoc (h : Reorder I t u) (e : α) : Reorder I (t.snoc e) (u.snoc e) := by
  induction h with
  | swap p z h => exact .swap p (z.snoc e) h
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- Theorem 3.8, symbolic traces. -/
theorem reorder_sym {s t : Sym} (h : Reorder Free s t) : SEq s t :=
  h.least symbolic_equivalence (fun p z _ _ free => (swap_free p free).cat z)

/-- Theorem 3.8, concrete traces. -/
theorem reorder_con {s t : Con} (h : Reorder FreeWrites s t) : CEq s t :=
  h.least concrete_equivalence (fun p z _ _ free => (swap_concrete p free).cat z)

end Papers.compositional_symbolic_por
