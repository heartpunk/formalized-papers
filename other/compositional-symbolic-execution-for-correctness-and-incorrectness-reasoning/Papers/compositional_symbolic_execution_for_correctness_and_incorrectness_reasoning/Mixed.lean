module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.FrameOX
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.EndToEnd
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Testing

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Mixed

open Core

/-- An internal post sees the callee store, before projecting ret or err. -/
abbrev Post := Logic → Outcome → State → Prop

/-- Evaluate the return expression or export the diagnostic. -/
@[expose] def output (g : Impl) (o : Outcome) (s : Store) (v : Val) : Prop :=
  (o = .ok ∧ g.result.eval s = some v) ∨ (o = .err ∧ s "err" = some v)

/-- Appendix D.1, hiding program variables by existentially quantifying
the private store while retaining the same heap. -/
@[expose] def hide (g : Impl) (post : Post) (θ : Logic) (o : Outcome) (v : Val)
    (h : Heap) : Prop :=
  ∃ s, post θ o ⟨s, h⟩ ∧ output g o s v

/-- A successful internal post always defines E. The other two implications
reverse between OX and UX. -/
@[expose] def Projects (g : Impl) (d : Preds) (q : Spec) (m : Mode) (post : Post) : Prop :=
  (∀ θ z, post θ .ok z → ∃ v, g.result.eval z.sto = some v) ∧
    ∀ θ o v h, final o →
      match m with
      | .ox => hide g post θ o v h → q.ensures d θ o v h
      | .ux => q.ensures d θ o v h → hide g post θ o v h

/-- The actual body starts with the formal arguments and null locals.
Parameters and the entire precondition are interpreted at the same θ. -/
@[expose] def Body (p : Policy) (γ : Core.Context) (g : Impl) (d : Preds) (q : Spec)
    (m : Mode) (post : Post) : Prop :=
  match m with
  | .ox => ∀ θ h o z, bound θ (Verify.names q) → allOf d θ q.pre h →
      Run p γ g.body ⟨Verify.entry (Verify.body p γ g) q θ, h⟩ o z →
      final o ∧ post θ o z
  | .ux => ∀ θ o z, final o → post θ o z →
      ∃ h, bound θ (Verify.names q) ∧ allOf d θ q.pre h ∧
        Run p γ g.body ⟨Verify.entry (Verify.body p γ g) q θ, h⟩ o z

/-- Existence of a valid internal specification in the two D.1 directions. -/
@[expose] def Valid (p : Policy) (γ : Core.Context) (g : Impl) (d : Preds) (q : Spec)
    (m : Mode) : Prop :=
  ∃ post, Projects g d q m post ∧ Body p γ g d q m post

/-- An external UX post must have a body execution with the correct projection.
Unlike OX, the input heap is constructed from the output model. -/
@[expose] def Reached (p : Policy) (γ : Core.Context) (g : Impl) (d : Preds) (q : Spec) : Prop :=
  ∀ θ o v k, final o → q.ensures d θ o v k →
    ∃ h s, bound θ (Verify.names q) ∧ allOf d θ q.pre h ∧
      Run p γ g.body ⟨Verify.entry (Verify.body p γ g) q θ, h⟩ o ⟨s, k⟩ ∧ output g o s v

variable {p : Policy} {γ : Core.Context} {g : Impl} {d : Preds} {q : Spec}
  {θ : Logic} {u : Store} {h : Heap} {f : String}

/-- The existential OX condition coincides with the existing verifier target.
The reverse implication constructs an internal post for every outcome. -/
theorem ox_iff : Valid p γ g d q .ox ↔ Verify.Internal p γ d g q := by
  constructor
  · rintro ⟨post, ⟨defined, project⟩, body⟩ θ h o z hb pre run
    obtain ⟨done, model⟩ := body θ h o z hb pre run
    rcases done with rfl | rfl
    · obtain ⟨v, hv⟩ := defined θ z model
      exact .inl ⟨rfl, v, hv, project θ .ok v z.heap (.inl rfl)
        ⟨z.sto, model, .inl ⟨rfl, hv⟩⟩⟩
    · obtain ⟨v, hv⟩ := error_set run
      exact .inr ⟨rfl, v, hv, project θ .err v z.heap (.inr rfl)
        ⟨z.sto, model, .inr ⟨rfl, hv⟩⟩⟩
  · intro valid
    refine ⟨Verify.internalPost g q d, ⟨?_, ?_⟩, ?_⟩
    · intro θ z hp
      rcases hp with ⟨_, v, hv, _⟩ | ⟨bad, _⟩
      · exact ⟨v, hv⟩
      · contradiction
    · rintro θ o v h _ ⟨s, hp, out⟩
      rcases hp with ⟨rfl, w, hw, ok⟩ | ⟨rfl, w, hw, ok⟩ <;>
        rcases out with ⟨eq, hv⟩ | ⟨eq, hv⟩ <;> try contradiction
      all_goals cases Option.some.inj (hw.symm.trans hv); exact ok
    · intro θ h o z hb pre run
      have hp := valid θ h o z hb pre run
      exact ⟨hp.imp And.left And.left, hp⟩

/-- The UX witness post keeps a complete store with exactly the exported
value, permitting existential projection without choosing a canonical store. -/
theorem ux_iff : Valid p γ g d q .ux ↔ Reached p γ g d q := by
  constructor
  · rintro ⟨post, ⟨_, project⟩, body⟩ θ o v k done hp
    obtain ⟨s, hs, out⟩ := project θ o v k done hp
    obtain ⟨h, hb, pre, run⟩ := body θ o _ done hs
    exact ⟨h, s, hb, pre, run, out⟩
  · intro reached
    let post : Post := fun θ o z =>
      ∃ h, bound θ (Verify.names q) ∧ allOf d θ q.pre h ∧
        Run p γ g.body ⟨Verify.entry (Verify.body p γ g) q θ, h⟩ o z ∧
        ∃ v, output g o z.sto v ∧ q.ensures d θ o v z.heap
    refine ⟨post, ⟨?_, ?_⟩, ?_⟩
    · rintro θ z ⟨_, _, _, _, v, out, _⟩
      rcases out with ⟨_, hv⟩ | ⟨bad, _⟩
      · exact ⟨v, hv⟩
      · contradiction
    · intro θ o v k done hp
      obtain ⟨h, s, hb, pre, run, out⟩ := reached θ o v k done hp
      exact ⟨s, ⟨h, hb, pre, run, v, out, hp⟩, out⟩
    · rintro θ o z _ ⟨h, hb, pre, run, _⟩
      exact ⟨h, hb, pre, run⟩

private theorem locals (xs : List String) (x : String) :
    (xs.map fun y => (y, Val.null)).lookup x = if x ∈ xs then some .null else none := by
  induction xs with
  | nil => simp
  | cons y l ih =>
    by_cases hy : x = y
    · subst x; simp
    · simp [List.lookup, hy, beq_eq_false_iff_ne.mpr hy, ih]

private theorem actuals (args : List (Nat × Expr)) (xs zs : List String)
    (len : xs.length = args.length)
    (params : ∀ a ∈ args, ∃ v, a.2.eval u = some v ∧ θ a.1 = some v) :
    ∃ vs, arguments u (args.map Prod.snd) = .ok vs ∧
      ∀ x, (xs.zip vs ++ zs.map fun y => (y, Val.null)).lookup x =
        match (xs.zip (args.map Prod.fst)).lookup x with
        | some i => θ i
        | none => if x ∈ zs then some .null else none := by
  induction args generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl, locals zs⟩
    | cons => contradiction
  | cons a l ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨v, hv, he⟩ := params a List.mem_cons_self
      obtain ⟨vs, hvs, all⟩ := ih ys (Nat.succ.inj len)
        (fun x hx => params x (List.mem_cons_of_mem _ hx))
      refine ⟨v :: vs, by simp [arguments, hv, hvs, Except.map], ?_⟩
      intro x
      by_cases hy : x = y
      · subst x; simp [he]
      · simpa [List.lookup, beq_eq_false_iff_ne.mpr hy] using all x

/-- Call setup agrees exactly with the verifier's store and null initialization. -/
theorem enter_eq (impl : γ f = some g) (arity : g.params.length = q.args.length)
    (params : q.params θ u) (h : Heap) :
    enter γ f (q.args.map Prod.snd) ⟨u, h⟩ =
      .ok (g, ⟨Verify.entry (Verify.body p γ g) q θ, h⟩) := by
  have known : q.params (restrict θ (Verify.names q)) u := by
    intro a ha
    obtain ⟨v, hv, he⟩ := params a ha
    have mem : a.1 ∈ Verify.names q :=
      List.mem_append_left _ (List.mem_map_of_mem ha)
    exact ⟨v, hv, by simp [restrict, mem, he]⟩
  obtain ⟨vs, hv, look⟩ := actuals q.args g.params g.locals arity known
  have same : Verify.entry (Verify.body p γ g) q θ =
      fun x => (g.params.zip vs ++ g.locals.map fun y => (y, Val.null)).lookup x := by
    funext x
    rw [look]
    rfl
  simp [enter, impl, arity, hv, Except.map, same]

private theorem pre_bound {xs : List Simple} (pre : allOf d θ xs h) :
    bound θ (xs.flatMap Term.vars) := by
  induction xs generalizing h with
  | nil => simp [bound]
  | cons x xs ih =>
    obtain ⟨a, b, _, head, tail⟩ := pre
    intro i hi
    rcases List.mem_append.mp hi with h1 | h2
    · cases e : x.eval θ with
      | none => simp [interp, e, meaning] at head
      | some => exact Term.defined e i h1
    exact ih tail i h2

private theorem bound_all (params : q.params θ u) (pre : allOf d θ q.pre h) :
    bound θ (Verify.names q) := by
  intro i hi
  rcases List.mem_append.mp hi with h1 | h2
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
    obtain ⟨v, _, hv⟩ := params a ha
    exact ⟨v, hv⟩
  exact pre_bound pre i h2

/-- The repaired caller keeps the callee heap for both final outcomes. -/
theorem leave_eq {o : Outcome} {s : Store} {v : Val} (out : output g o s v)
    (y : String) (u : Store) (h k : Heap) :
    leave .repaired y g ⟨u, h⟩ o ⟨s, k⟩ = (o, ⟨install y o v u, k⟩) := by
  rcases out with ⟨rfl, ok⟩ | ⟨rfl, err⟩
  · simp only [leave, ok]; rfl
  · have eq : (fun x => if x = "err" then s x else u x) = install y .err v u := by
      funext x
      by_cases hx : x = "err"
      · subst x; exact err
      · simp [hx, install]
    exact congrArg (fun sto => (Outcome.err, State.mk sto k)) eq

/-- Lift internal OX validity through a real framed call. A missing execution
after removing the frame contradicts body validity. -/
theorem call_ox (impl : γ f = some g) (arity : g.params.length = q.args.length)
    (valid : Valid .repaired γ g d q .ox) (y : String) :
    q.ox d y (Run .repaired γ (.call y f (q.args.map Prod.snd))) := by
  intro θ u h frame k o z params pre j run
  have setup := enter_eq (p := .repaired) impl arity params k
  have spec := ox_iff.mp valid θ h
  have hb := bound_all params pre
  cases run with
  | badCall err => rw [setup] at err; contradiction
  | @call _ _ _ _ _ t _ _ _ _ he body leave =>
    rw [setup] at he
    cases he
    rcases Frame.run_small body j with ⟨_, miss⟩ | ⟨sm, step, split⟩
    · rcases spec _ _ hb pre miss with ⟨bad, _⟩ | ⟨bad, _⟩ <;> contradiction
    rcases spec _ _ hb pre step with ⟨rfl, v, hv, post⟩ | ⟨rfl, v, hv, post⟩
    · rw [leave_eq (s := t.sto) (v := v) (o := .ok) (g := g) (.inl ⟨rfl, hv⟩)
        y u k t.heap] at leave
      cases leave
      exact ⟨.inl rfl, v, sm, rfl, split.symm, post⟩
    · rw [leave_eq (s := t.sto) (v := v) (o := .err) (g := g) (.inr ⟨rfl, hv⟩)
        y u k t.heap] at leave
      cases leave
      exact ⟨.inr rfl, v, sm, rfl, split.symm, post⟩

/-- UX starts from an actual external model and adds the disjoint frame
backwards through the callee execution. -/
theorem call_ux (impl : γ f = some g) (arity : g.params.length = q.args.length)
    (valid : Valid .repaired γ g d q .ux) (y : String) :
    q.ux d y (Run .repaired γ (.call y f (q.args.map Prod.snd))) := by
  intro θ u o v k frame total params done post j
  obtain ⟨h, s, _, pre, run, out⟩ := ux_iff.mp valid θ o v k done post
  have safe : o ≠ .miss := by rcases done with rfl | rfl <;> decide
  obtain ⟨a, join, lifted⟩ := Frame.run_back run safe j.symm
  exact ⟨h, a, pre, join.symm, .call (enter_eq (p := .repaired) impl arity params a)
    lifted (leave_eq out y u a total)⟩

/-- Finite support of both maps. Specifications can include both modes
at a single identifier and more than one alternative in either mode. -/
@[expose] def Environment (p : Policy) (γ : Core.Context) (d : Preds) (Γ : CSE.Context) : Prop :=
  (∃ fs : List String, ∀ name g, γ name = some g → name ∈ fs ∧ g.wellScoped) ∧
  ∀ name m q, q ∈ Γ name m → ∃ g, γ name = some g ∧ g.params.length = q.args.length ∧
    (q.args.map Prod.fst).Nodup ∧ Verify.wellScoped q ∧ Valid p γ g d q m

/-- D.1's final quantification over all compatible implementations. -/
@[expose] def InContext (d : Preds) (Γ : CSE.Context) (m : Mode) (name : String) (q : Spec)
    (p : Policy) : Prop :=
  ∀ γ, Environment p γ d Γ → ∃ g, γ name = some g ∧ Valid p γ g d q m

/-- Every listed alternative has the context-level validity property. -/
theorem member {Γ : CSE.Context} {m : Mode} (h : q ∈ Γ f m) : InContext d Γ m f q p := by
  intro ctx env
  obtain ⟨impl, found, _, _, _, valid⟩ := env.2 f m q h
  exact ⟨_, found, valid⟩

/-- The actual validity premise of the composed engine follows simultaneously
for both modes, with no framed call law supplied by the caller. -/
theorem engine {E : Full.Engine} (h : Environment .repaired E.γ E.d E.Γ) (m : Mode) :
    Full.Valid E m := by
  intro name spec mem y
  obtain ⟨impl, found, arity, _, _, valid⟩ := h.2 _ _ _ mem
  cases m with
  | ox => exact call_ox found arity valid y
  | ux => exact call_ux found arity valid y

/-- Restricting a mixed environment to OX gives the previous verifier
context, including its internalization guarantee. -/
theorem verify {Γ : CSE.Context} (h : Environment p γ d Γ) :
    Verify.Environment p γ d Γ := by
  intro name spec mem
  obtain ⟨impl, found, _, _, _, valid⟩ := h.2 _ _ _ mem
  exact ⟨_, found, ox_iff.mp valid⟩

end Mixed
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
