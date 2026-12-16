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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Consumption
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Paths

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

open Core

/-- A specification after argument evaluation, with renamed return or error variable.
The parameter equalities are evaluated by matching each expression with its logical name. -/
structure Spec where
  /-- Parameter names and corresponding caller expressions. -/
  args : List (Nat × Expr)
  /-- Precondition matrix. -/
  pre : List Simple
  /-- Success or fault postcondition in disjunctive form. -/
  post : Outcome → List (List Simple)
  /-- Existentials by outcome. -/
  witnesses : Outcome → List Nat
  /-- Logical name for the returned value or diagnostic. -/
  result : Nat

/-- Function-specification contexts can offer several alternative specifications. -/
abbrev Context := String → Mode → List Spec

/-- Successful consume relation. -/
abbrev ConsumeOp := Mode → List Simple → Sub → Sym → Sub → Sym → Prop

/-- Existence of a consume abort. -/
abbrev AbortOp := List Simple → Sub → Sym → Prop

/-- Production relation. -/
abbrev ProduceOp := List (List Simple) → Sub → Sym → Sym → Prop

/-- The interface operations abstract over matching plan, order and implementation. -/
abbrev Ops := ConsumeOp × AbortOp × ProduceOp

/-- Successful branches of consume. -/
abbrev Ops.cons (o : Ops) : ConsumeOp := o.1

/-- Aborting branches of consume. -/
abbrev Ops.abort (o : Ops) : AbortOp := o.2.1

/-- The mode-independent production relation. -/
abbrev Ops.prod (o : Ops) : ProduceOp := o.2.2

/-- Only successful and erroneous executions have postconditions. -/
@[expose] def final (o : Outcome) : Prop := o = .ok ∨ o = .err

/-- Successful calls write the result, language errors update err. -/
@[expose] def install (y : String) (o : Outcome) (v : Val) (s : Store) : Store :=
  fun x => if x = (if o = .ok then y else "err") then some v else s x

/-- Parameter equalities of the precondition, after argument evaluation. -/
@[expose] def Spec.params (q : Spec) (θ : Logic) (s : Store) : Prop :=
  ∀ a ∈ q.args, ∃ v, a.2.eval s = some v ∧ θ a.1 = some v

/-- The substitution computed in step 2 of Figure 5. This is the success branch of
argument evaluation. Argument evaluation errors are handled by the core rules. -/
@[expose] def inputs (q : Spec) (s : Sym) (θ : Sub) : Prop :=
  (∀ a ∈ q.args, a.1 ∈ θ.dom) ∧
    ∀ e u, s.pc e → s.sto e = some u → q.params (θ.val e) u

/-- The matching-plan extension retains all actual parameters. -/
theorem inputs_extend {q : Spec} {s : Sym} {θ ρ : Sub} (h : inputs q s θ)
    (ext : θ.le ρ) {z : Env} {u : Store} (hp : s.pc z) (hu : s.sto z = some u) :
    q.params (ρ.val z) u := by
  intro a ha
  obtain ⟨v, hv, he⟩ := h.2 z u hp hu a ha
  exact ⟨v, hv, ((ext a.1 (h.1 a ha)).2 z).trans he⟩

/-- Instantiate the leading existential and renamed result in a postcondition. -/
@[expose] def Spec.bind (q : Spec) (o : Outcome) (θ : Logic) (vs : List Val) : Logic :=
  fun n => if n ∈ q.result :: q.witnesses o then
    ((q.result :: q.witnesses o).zip vs).lookup n
  else θ n

/-- The external postcondition with hidden locals and a visible return value. -/
@[expose] def Spec.ensures (q : Spec) (d : Preds) (θ : Logic) (o : Outcome)
    (v : Val) (h : Heap) : Prop :=
  ∃ ws, ws.length = (q.witnesses o).length ∧
    anyOf d (q.bind o θ (v :: ws)) (q.post o) h

/-- Concrete caller transitions, including outcomes without a valid specification. -/
abbrev Transition := State → Outcome → State → Prop

/-- OX validity with explicit frame as used for calls (extended version App. D.3).
The precondition may be split out of any larger compatible heap. -/
@[expose] def Spec.ox (q : Spec) (d : Preds) (y : String) (run : Transition) : Prop :=
  ∀ θ u h f k o z, q.params θ u → allOf d θ q.pre h → Join h f k →
    run ⟨u, k⟩ o z → final o ∧
      ∃ v h', z.sto = install y o v u ∧ Join f h' z.heap ∧ q.ensures d θ o v h'

/-- UX validity with explicit frame. A result satisfying the external postcondition
must be attainable with the frame intact. -/
@[expose] def Spec.ux (q : Spec) (d : Preds) (y : String) (run : Transition) : Prop :=
  ∀ θ u o v h' f k, q.params θ u → final o → q.ensures d θ o v h' → Join f h' k →
    ∃ h a, allOf d θ q.pre h ∧ Join f h a ∧ run ⟨u, a⟩ o ⟨install y o v u, k⟩

/-- Steps 4–7. Use consecutive fresh variable names for the return and witnesses. -/
@[expose] def freshSub (q : Spec) (o : Outcome) (ρ : Sub) (i : Nat) : Sub :=
  ⟨q.result :: q.witnesses o ++ ρ.dom, fun e =>
    q.bind o (ρ.val e) ((e.drop i).take ((q.witnesses o).length + 1))⟩

/-- Definedness of all fresh variables and the caller-store update. -/
@[expose] def finish (q : Spec) (y : String) (o : Outcome) (i : Nat) (u : Sym) : Sym :=
  { u with
    sto := fun e => do
      let st ← u.sto e
      let v ← e[i]?
      return install y o v st
    pc := fun e => u.pc e ∧ (q.witnesses o).length + 1 ≤ (e.drop i).length }

/-- Figure 5 after successful argument evaluation, including the analogous error case.
The frontier bounds all names already in use. Abort is tested separately as in Figure 6. -/
inductive Invoke (ops : Ops) (m : Mode) (q : Spec) (y : String) (θ : Sub)
    (s : Sym) (frontier : Nat) : Outcome → Sym → Prop where
  | make {o : Outcome} {ρ : Sub} {t u : Sym} {i : Nat}
      (ho : final o) (fresh : frontier ≤ i)
      (pre : ops.cons m q.pre θ s ρ t)
      (post : ops.prod (q.post o) (freshSub q o ρ i) t u) :
      Invoke ops m q y θ s frontier o (finish q y o i u)

/-- The seven Figure 4 obligations instantiated for a call. -/
@[expose] def Contract (ops : Ops) (d : Preds) (m : Mode) (q : Spec)
    (θ : Sub) (s : Sym) (n : Nat) : Prop :=
  ConsumptionContract d m q.pre θ s (ops.cons m q.pre θ s) (ops.abort q.pre θ s) ∧
  ∀ ρ t, ops.cons m q.pre θ s ρ t → ∀ o, final o → ∀ i, n ≤ i →
    ProductionContract d (q.post o) (freshSub q o ρ i) t
      (ops.prod (q.post o) (freshSub q o ρ i) t)

/-- Stability at defined valuations, the denotational form of freshness for a
symbolic frame and substitution. -/
@[expose] def Stable (d : Preds) (ρ : Sub) (t : Sym) : Prop :=
  ∀ e δ σ, Extends e δ → t.holds d e σ → t.holds d δ σ ∧ ρ.val δ = ρ.val e

variable {ops : Ops} {q : Spec} {d : Preds} {m : Mode} {s t : Sym} {θ ρ : Sub}
  {n : Nat} {run : Transition} {o : Outcome} {e : Env} {y : String} {σ z : State}

/-- Assign values to an arbitrary finite block of fresh names. -/
theorem fresh_block (e : Env) (n : Nat) (vs : List Val) :
    ∃ i δ, n ≤ i ∧ Extends e δ ∧ δ.drop i = vs := by
  let i := max n e.length
  let gap := List.replicate (i - e.length) Val.null
  refine ⟨i, (e ++ gap) ++ vs, Nat.le_max_left .., ⟨gap ++ vs, List.append_assoc ..⟩, ?_⟩
  have hg : (e ++ gap).length = i := by
    simp only [List.length_append, gap, List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_max_right ..)
  rw [← hg, List.drop_left]

/-- Theorem 3, OX call case. Use only the existence of a matching frame at ε,
then split the specific concrete input using the resource part of Property 4. -/
theorem call_ox (spec : q.ox d y run) (args : inputs q s θ)
    (laws : Contract ops d .ox q θ s n)
    (stable : ∀ ρ t, ops.cons .ox q.pre θ s ρ t → Stable d ρ t)
    (safe : ¬ops.abort q.pre θ s) (hs : s.holds d e σ) (hr : run σ o z) :
    ∃ u δ, Invoke ops .ox q y θ s n o u ∧ Extends e δ ∧ u.holds d δ z := by
  obtain ⟨ρ, t, _, pre, mt⟩ := laws.1.2 rfl safe _ _ hs
  have rem := laws.1.1 ρ t pre
  obtain ⟨h, f, j, hpre, hf⟩ := rem.decompose mt.1 hs
  have arg := inputs_extend args rem.2.2.2.2.1 hs.1 hs.2.1
  obtain ⟨ho, v, h', sto, jf, ws, len, hm⟩ := spec _ _ _ _ _ _ _ arg hpre j hr
  obtain ⟨i, δ, fresh, ext, block⟩ := fresh_block e n (v :: ws)
  obtain ⟨hf', eq⟩ := stable ρ t pre e δ _ ext hf
  have mem : (freshSub q o ρ i).val δ = q.bind o (ρ.val e) (v :: ws) := by
    simp [freshSub, block, ← len, eq]
  rw [← mem] at hm
  obtain ⟨r, p, produce, hp, mh⟩ :=
    (laws.2 _ _ pre o ho i fresh).2 _ _ _ _ hf' hm jf
  have w := Sym.compose hf' mh hp jf
  refine ⟨_, δ, .make ho fresh pre produce, ext, ⟨w.1, ?_⟩, ?_, w.2.2⟩
  · simp [block, len]
  · have value : δ[i]? = some v := by rw [← List.head?_drop, block]; rfl
    change ((t.add r p).sto δ).bind _ = _
    rw [w.2.1]
    simp [value, sto]

/-- Theorem 3, UX call case. The witnesses are read back from ε. Property 6 reassembles
the caller's input using the pre-heap supplied by UX validity. -/
theorem call_ux (spec : q.ux d y run) (args : inputs q s θ)
    (laws : Contract ops d .ux q θ s n) (hi : Invoke ops .ux q y θ s n o t)
    (hz : t.holds d e z) : ∃ σ, s.holds d e σ ∧ run σ o z := by
  cases hi with
  | @make ρ t u i ho fresh pre post =>
    obtain ⟨sto, _, _, inc, le, _, a, _, _, rebuild⟩ := laws.1.1 ρ t pre
    obtain ⟨sto', _, inc', b, split, ma⟩ := (laws.2 _ _ pre o ho i fresh).1 _ post
    obtain ⟨⟨hp, len⟩, st, mh⟩ := hz
    change models d e u.res z.heap at mh
    rw [split, models_append] at mh
    obtain ⟨f, h', jf, mf, mb⟩ := mh
    change (u.sto e).bind _ = _ at st
    obtain ⟨caller, hst, hst'⟩ := Option.bind_eq_some_iff.mp st
    obtain ⟨v, val, ret⟩ := Option.bind_eq_some_iff.mp hst'
    have out : z.sto = install y o v caller := (Option.some.inj ret).symm
    rw [sto'] at hst
    have caller' : s.sto e = some caller := sto ▸ hst
    have arg := inputs_extend args le (inc _ (inc' _ hp)) caller'
    have ens : q.ensures d (ρ.val e) o v h' := by
      have test := ma _ _ hp mb
      change anyOf d (q.bind o (ρ.val e) _) _ _ at test
      rw [← List.head?_drop] at val
      cases h : e.drop i with
      | nil => rw [h] at val; contradiction
      | cons w ws =>
        rw [h] at val len test
        cases Option.some.inj val
        refine ⟨ws.take (q.witnesses o).length, ?_, test⟩
        simp only [List.length_take, Nat.min_eq_left (Nat.le_of_succ_le_succ len)]
    obtain ⟨h, a, ma', j, rr⟩ := spec _ _ _ _ _ _ _ arg ho ens jf
    have ht : t.holds d e ⟨caller, f⟩ := ⟨inc' _ hp, hst, mf⟩
    have hs := (rebuild rfl e h ht.1 ma').2 _ _ ht j
    exact ⟨_, hs, by cases z; cases out; exact rr⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
