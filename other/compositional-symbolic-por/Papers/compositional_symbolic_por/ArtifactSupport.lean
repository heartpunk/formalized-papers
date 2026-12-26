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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_por.Composition

public section

namespace Papers.compositional_symbolic_por.Artifact

variable {α : Type}

/-- Maps.v, apply_empty. The base map is constant. -/
theorem apply_empty (x : Var) (a : α) : (fun _ : Var => a) x = a := rfl

/-- Maps.v, update_eq. -/
theorem update_eq (m : Var → α) (x : Var) (a : α) : setVar m x a x = a := by
  simp [setVar]

/-- Maps.v, update_neq. -/
theorem update_neq (m : Var → α) {x y : Var} (h : x ≠ y) (a : α) :
    setVar m x a y = m y := by simp [setVar, Ne.symm h]

/-- Maps.v, update_shadow. -/
theorem update_shadow (m : Var → α) (x : Var) (a b : α) :
    setVar (setVar m x a) x b = setVar m x b := by
  funext y
  by_cases h : y = x <;> simp [setVar, h]

/-- Maps.v, Aapply_id. -/
theorem expr_id (a : Expr) : a.sub Expr.var = a := by
  induction a <;> simp_all only [Expr.sub]

/-- Maps.v, Bapply_id. -/
theorem guard_id (g : Guard) : g.sub Expr.var = g := by
  induction g <;> simp_all only [Guard.sub, expr_id]

/-- Maps.v, comp_id. -/
theorem comp_id (v : Val) : realize v Expr.var = v := rfl

/-- Traces.v, app_nil_l. Right identity and app_comm_cons are definitional. -/
theorem empty_cat (t : Trace α) : Trace.empty.cat t = t := by
  induction t <;> simp_all only [Trace.cat]

/-- Traces.v, app_assoc. -/
theorem cat_assoc (t u z : Trace α) : t.cat (u.cat z) = (t.cat u).cat z := by
  induction z <;> simp_all only [Trace.cat]

/-- Traces.v, not_empty_cons. -/
theorem last_event (t : Trace α) (h : t ≠ .empty) : ∃ a p, t = .snoc p a := by
  cases t with
  | empty => exact False.elim (h rfl)
  | snoc p a => exact ⟨a, p, rfl⟩

/-- Traces.v, cons_neq. The other orientation follows by symmetry. -/
theorem grows (t : Trace α) (a : α) : t.snoc a ≠ t := by
  induction t generalizing a with
  | empty => intro h; cases h
  | snoc p b ih => exact fun h => ih b (Trace.snoc.inj h).1

/-- Traces.v, Apply_t. Substitute in each event without executing any updates. -/
@[expose] def applyTrace (σ : Sub) : Sym → Sym
  | .empty => .empty
  | .snoc p (.test b) => (applyTrace σ p).snoc (.test (b.sub σ))
  | .snoc p (.write w) => (applyTrace σ p).snoc (.write ⟨w.x, w.e.sub σ⟩)

/-- Identity on both kinds of events, for every prefix. -/
theorem applyTrace_id (t : Sym) : applyTrace Expr.var t = t := by
  induction t with
  | empty => rfl
  | snoc _ e ih => cases e <;> simp only [applyTrace, expr_id, guard_id, ih]

/-- Parallel.v:68–100. The residual cannot be the enclosing statement. -/
theorem disjoint (a b : Stmt) (g : Guard) :
    Stmt.seq a b ≠ b ∧ Stmt.par a b ≠ a ∧ Stmt.par a b ≠ b ∧
    Stmt.cond g a b ≠ a ∧ Stmt.cond g a b ≠ b := by
  repeat' apply And.intro
  all_goals
    intro h
    have e := congrArg sizeOf h
    simp only [Stmt.seq.sizeOf_spec, Stmt.par.sizeOf_spec, Stmt.cond.sizeOf_spec] at e
    omega

/-- No step can be lifted through a predicate admitting no contexts, even
when the original grammar accepts the identity function. -/
theorem rejects_all.{u,v} {X : Type u} {Y : Type v} {R : Y → X → Y → X → Prop}
    {s t r w} : ¬ ContextRed (fun _ => False) R s t r w := by
  rintro ⟨h, _⟩
  exact h

/-- A non-grammar predicate may erase the hole. The grammar itself cannot
turn a head step into a step out of skip. -/
theorem predicate_matters :
    ContextRed (fun f => f = fun _ => Stmt.skip) SHead .skip .empty .skip .empty ∧
    ¬ SStep .skip .empty .skip .empty := by
  have stuck {s t r w} (d : SStep s t r w) : s ≠ .skip := by
    cases d with
    | ctx c e =>
      cases c with
      | hole => cases e <;> intro h <;> cases h
      | _ => intro h; cases h
  constructor
  · exact ContextRed.lift (allowed := fun f => f = fun _ => Stmt.skip)
      (f := fun _ => Stmt.skip) rfl SHead.par
  · exact fun d => stuck d rfl

/-- InterferenceFreedom.v, no_touch_Aeval. -/
theorem eval_ignore {x : Var} {a : Expr} (h : ¬ a.reads x) (v : Val) (n : Nat) :
    a.eval (setVar v x n) = a.eval v := by
  induction a with
  | num => rfl
  | var => exact update_neq v h n
  | add a b ha hb =>
    rw [Expr.eval, Expr.eval, ha (fun e => h (.inl e)), hb (fun e => h (.inr e))]

/-- Concrete independence in InterferenceFreedom.v:242–246. -/
theorem free_writes_iff (a b : Write) :
    FreeWrites a b ↔ a.x ≠ b.x ∧ ¬ a.e.reads b.x ∧ ¬ b.e.reads a.x := by
  constructor
  · intro h
    exact ⟨h.1 _ rfl, h.2.2 _ rfl, h.2.1 _ rfl⟩
  · rintro ⟨ne, ha, hb⟩
    exact ⟨fun _ e => e.symm ▸ ne, fun _ e => e.symm ▸ hb, fun _ e => e.symm ▸ ha⟩

/-- InterferenceFreedom.v:130–133 compares a repeated increment to itself.
Compute both sides and also test the actual freedom predicate. -/
theorem increment (σ : Sub) :
    let inc := Event.write ⟨"x", .add (.var "x") (.num 1)⟩
    finalSub σ (.snoc (.snoc .empty inc) inc) =
      setVar σ "x" (.add (.add (σ "x") (.num 1)) (.num 1)) ∧ ¬ Free inc inc := by
  constructor
  · simp only [finalSub, Expr.sub, update_eq, update_shadow]
  · exact fun h => h.1 "x" rfl rfl

/-- Apply the three local Traces.v laws to actual symbolic and concrete POR
runs. The two independence relations need not be the same. -/
theorem generic_runs {J : Event → Event → Prop} {K : Write → Write → Prop}
    (sym : ∀ ⦃a b⦄, J a b → J b a) (comm : WriteCommutes J) (stable : TestStable J)
    (eval : EvalCommutes K) (v : Val) :
    Bisim (Run (POR (Reorder J) SHead)) (Run (POR (Reorder K) (CHead v)))
      (Abstracts v) (Feasible v) := by
  have sub : ∀ {s t}, Reorder J s t → SEq s t := fun h => h.symbolic sym comm stable
  exact (por_of_subrelations sub Reorder.refl (fun h => h.concrete eval) Reorder.refl v).run
    (por_prefix_of_subrelation sub v)

end Papers.compositional_symbolic_por.Artifact
