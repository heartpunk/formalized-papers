module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Supported
public import Papers.next_700_memory_models.Verification

public section

namespace Papers.next_700_memory_models.Supported

open Linear

variable {M H : Type} {D : Model M H} {θ : Env} {s : Store Val}
  {t u : Sym H} {γ : Impl} {Γ : Context} {o p : Oracle} {c : Cmd} {m : Mode}

/-- Binder-free command syntax. No calls or predicate instructions in this fragment. -/
@[expose] def Direct : Cmd → Prop
  | .seq a b | .branch _ a b => Direct a ∧ Direct b
  | .call .. | .fold .. | .unfold .. => False
  | _ => True

/-- The program-variable hypothesis from both Rocq engine theorems. -/
@[expose] def Init (t : Sym H) (c : Cmd) :=
  ∀ x ∈ c.pv, ∃ e, t.store.lookup x = some e

/-- Rocq SymbolicState.v sstate_ox_wf. -/
@[expose] def StateWF (D : Model M H) (t : Sym H) :=
  ∀ x ∈ support D t, x ∈ t.pc.flatMap (fun a => a.args.flatMap Expr.vars)

/-- The extra UX reservation on the initial symbolic store. -/
@[expose] def Clean (t : Sym H) := t.store.lookup "err" = none

theorem lookup_of_mem {α : Type} {a : Store α} {x : String}
    (h : x ∈ a.map Prod.fst) : ∃ v, a.lookup x = some v := by
  induction a with
  | nil => cases h
  | cons b bs ih =>
    by_cases e : x = b.1
    · subst x; simp [List.lookup]
    · simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using ih ((List.mem_cons.mp h).resolve_left e)

theorem zip_keys {α : Type} (xs : List String) (vs : List α) (len : vs.length = xs.length) :
    (xs.zip vs).map Prod.fst = xs := by
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs => simp [ih vs (Nat.succ.inj len)]

theorem entry_keys {f : FunctionDef} {vs : List Val} (len : vs.length = f.params.length)
    (x : String) : x ∈ (quoteStore (f.enter vs)).map Prod.fst ↔ x ∈ f.params ++ f.body.pv := by
  simp only [quoteStore, List.map_map, Function.comp_def]
  change x ∈ (f.enter vs).map Prod.fst ↔ _
  simp only [FunctionDef.enter, List.map_append, zip_keys _ _ len, List.mem_append]
  have eq : ((f.body.pv.filter (fun y => !f.params.contains y)).map
      (fun y => (y, Val.null))).map Prod.fst = f.body.pv.filter
        (fun y => !f.params.contains y) := by simp [List.map_map, Function.comp_def]
  rw [eq]
  by_cases h : x ∈ f.params <;> simp [h]

theorem production_store {a} (r : Produce D a t u) : u.store = t.store := by
  induction r with
  | emp | pure | res | pred => rfl
  | star _ _ x y => exact y.trans x
  | left _ ih | right _ ih | existsVal _ ih => exact ih

theorem initialized {f : FunctionDef} {vs : List Val} (wf : f.WellFormed)
    (len : vs.length = f.params.length) {a}
    (r : Produce D a ⟨quoteStore (f.enter vs), D.empty, [], []⟩ t) :
    Init t f.body ∧ Covered t.store f.result ∧ Clean t ∧ "err" ∉ f.body.pv := by
  have eq : t.store = quoteStore (f.enter vs) := production_store r
  have hit : ∀ x ∈ f.params ++ f.body.pv, ∃ e, t.store.lookup x = some e := by
    intro x h
    rw [eq]
    exact lookup_of_mem ((entry_keys len x).mpr h)
  refine ⟨fun x h => hit _ (List.mem_append_right _ h),
    fun x h => hit _ (wf.2.1 _ h), ?_, fun h => (wf.2.2 _ (List.mem_append_right _ h)).1 rfl⟩
  have miss : "err" ∉ t.store.map Prod.fst := by
    rw [eq, entry_keys len]
    exact fun h => (wf.2.2 _ h).1 rfl
  unfold Clean
  generalize t.store = a at miss ⊢
  induction a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    simp [List.lookup, beq_eq_false_iff_ne.mpr miss.1, ih miss.2]

theorem eval_args {es} (cov : ∀ x ∈ List.flatMap Expr.vars es, ∃ e, t.store.lookup x = some e)
    (r : Realizes θ s t.store) : vals θ (args t es) = vals (lookup s) es := by
  unfold vals args
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.mem_append] at cov
    simp only [List.map_cons, List.mapM_cons,
      eval_sub e (fun x hx => cov _ (.inl hx)) r, ih (fun x hx => cov _ (.inr hx))]

theorem invalid_iff {es : List Expr} :
    (invalidArgs es).holds θ ↔ vals θ es = none := by
  change (es.map (Expr.eval θ)).mapM id = none ↔ _
  simp [vals]

theorem assign_model {x : String} {e : Expr} {v} {a : Store Expr}
    (r : Realizes θ s a) (ev : e.eval θ = some v) :
    Realizes θ ((x,v)::s) ((x,e)::a) := by
  intro y d h
  by_cases eq : y = x
  · subst y
    simp [List.lookup] at h; subst d
    exact ⟨_, ev, by simp⟩
  · simp only [List.lookup, beq_eq_false_iff_ne.mpr eq] at h ⊢
    exact r y d h

theorem write_model {xs : List String} {es vs} {a : Store Expr}
    (r : Realizes θ s a) (ev : vals θ es = some vs) :
    Realizes θ (xs.zip vs ++ s) (xs.zip es ++ a) := by
  induction xs generalizing vs es with
  | nil => exact r
  | cons x xs ih =>
    cases es with
    | nil => cases ev; exact r
    | cons e es =>
      cases he : e.eval θ <;> cases hv : es.mapM (Expr.eval θ) <;>
        simp [vals, List.mapM_cons, he, hv] at ev
      subst vs
      exact assign_model (ih hv) he

theorem old {xs : List String} {a : Store Expr} (r : Realizes θ s a) :
    ∃ vs, vals θ (xs.filterMap fun x => a.lookup x) = some vs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨vs, hv⟩ := ih
    cases h : a.lookup x with
    | none => simp [List.filterMap, h, hv]
    | some e =>
      obtain ⟨_, he, _⟩ := r x e h
      simp only [List.filterMap_cons, h]
      unfold vals at *
      simp [List.mapM_cons, he, hv]

theorem together {es fs vs ws} (l : vals θ es = some vs) (r : vals θ fs = some ws) :
    vals θ (es ++ fs) = some (vs ++ ws) := by
  unfold vals at *
  simp [List.mapM_append, l, r]

/-- Extension of a store cannot remove a binding. -/
theorem prefix_hit {a : Store Expr} {x} (p : Store Expr)
    (h : ∃ e, a.lookup x = some e) : ∃ e, (p ++ a).lookup x = some e := by
  induction p with
  | nil => exact h
  | cons b bs ih =>
    by_cases e : x = b.1
    · subst x; simp [List.lookup]
    · simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using ih

theorem grows {k} (run : Steps .artifact D Γ m o t c k p u) (frag : Direct c) :
    ∃ l, u.store = l ++ t.store := by
  induction run with
  | skip => exact ⟨[], rfl⟩
  | assign | assignErr | evalErr | branchErr | branchType | length | nonOk =>
    exact ⟨[_], rfl⟩
  | act => exact ⟨_, rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨l, e⟩ := ih frag.1
    obtain ⟨r, d⟩ := jh frag.2
    exact ⟨r ++ l, by rw [d, e, List.append_assoc]⟩
  | seqFail _ _ ih => exact ih frag.1
  | @branch _ _ _ v _ _ _ _ _ _ ih =>
    cases v
    · exact ih frag.2
    · exact ih frag.1
  | call | callAbort | callArity | callEval | callFail | fold | foldFail | foldMissing |
      unfold | unfoldFail | foldMode | unfoldMode => exact False.elim frag

theorem stays {d k} (run : Steps .artifact D Γ m o t c k p u)
    (frag : Direct c) (cov : Init t d) : Init u d := by
  obtain ⟨l, eq⟩ := grows run frag
  intro x hx
  rw [eq]
  exact prefix_hit _ (cov _ hx)

/-- The lookup model has no folded predicates. -/
theorem bare {v : Sym Symbolic} {a} (h : Models model θ s a v) :
    Represents θ a v.mem ∧ v.preds = [] := by
  obtain ⟨x, y, j, r, bag⟩ := h.2.2
  cases e : v.preds with
  | nil =>
    rw [e, Bag] at bag
    subst y
    cases model.unique j (model.comm (model.unit _))
    exact ⟨r, rfl⟩
  | cons =>
    rw [e, Bag] at bag
    obtain ⟨_, _, _, ⟨_, _, _, _, bad⟩, _⟩ := bag
    exact False.elim bad

theorem state {v : Sym Symbolic} {a} (r : Realizes θ s v.store)
    (pc : SatPC θ v.pc) (m : Represents θ a v.mem) (nil : v.preds = []) :
    Models model θ s a v :=
  ⟨r, pc, a, _, model.comm (model.unit _), m, by rw [nil, Bag]⟩

end Papers.next_700_memory_models.Supported
