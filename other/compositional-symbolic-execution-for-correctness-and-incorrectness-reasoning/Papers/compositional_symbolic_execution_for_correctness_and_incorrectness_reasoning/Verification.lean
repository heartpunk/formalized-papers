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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Calls

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Verify

open Core

/-- The body and return assignment have been compiled into one transition relation.
The callee's parameter and local variables stay distinct from logical variable names. -/
abbrev Function := List String × List String × Transition

/-- Formal argument names. -/
abbrev Function.params (f : Function) : List String := f.1

/-- Local variables initialized to null. -/
abbrev Function.locals (f : Function) : List String := f.2.1

/-- The concrete body followed by the return assignment. -/
abbrev Function.run (f : Function) : Transition := f.2.2

/-- Instantiate the procedure on an implementation in §3's concrete language. -/
@[expose] def body (p : Policy) (γ : Core.Context) (f : Impl) : Function :=
  ⟨f.params, f.locals, Run p γ (.seq f.body (.atom (.assign "ret" f.result)))⟩

/-- All logical names in the parameter equations and precondition. -/
@[expose] def names (q : Spec) : List Nat :=
  q.args.map Prod.fst ++ q.pre.flatMap Term.vars

/-- The procedure starts with one distinct symbolic variable for each logical name. -/
@[expose] def seedSub (q : Spec) : Sub :=
  ⟨names q, fun ε => restrict (fun x => ε[x]?) (names q)⟩

/-- Bind parameter names in order and initialize every local to null. -/
@[expose] def entry (f : Function) (q : Spec) (θ : Logic) : Store :=
  fun x =>
    match (f.params.zip (q.args.map Prod.fst)).lookup x with
    | some i => restrict θ (names q) i
    | none => if x ∈ f.locals then some .null else none

/-- Step 1. The domain guard represents true on valuations defining the input symbols. -/
@[expose] def seed (f : Function) (q : Spec) : Sym where
  sto ε := some (entry f q ((seedSub q).val ε))
  res := []
  pc ε := bound ((seedSub q).val ε) (names q)

/-- The compiler has already represented the postcondition's observable program variable
by the fresh logical slot q.result. Error postconditions read err from the terminal store. -/
@[expose] def observe (o : Outcome) : String := if o = .ok then "ret" else "err"

/-- Step 3b in the renamed representation used by Spec. -/
@[expose] def postSub (q : Spec) (o : Outcome) (t : Sym) : Sub where
  dom := q.result :: names q
  val ε x := if x = q.result then (t.sto ε).bind (· (observe o)) else (seedSub q).val ε x

/-- All free logical variables in the postcondition must be known or quantified. -/
@[expose] def wellScoped (q : Spec) : Prop :=
  q.result ∉ names q ∧ ∀ o, final o → ∀ qs ∈ q.post o, ∀ a ∈ qs, ∀ x ∈ a.vars,
    x ∈ q.result :: q.witnesses o ∨ x ∈ names q

/-- Step 3c,d. Handle a prenex post by consuming its matrix. For an explicitly disjunctive
post a whole disjunct must work on that path. Every residual resource must be empty. -/
@[expose] def check (ops : Ops) (q : Spec) (o : Outcome) (t : Sym) : Prop :=
  ∃ qs ∈ q.post o, ¬ops.abort qs (postSub q o t) t ∧
    ∀ ρ u, ops.cons .ox qs (postSub q o t) t ρ u → u.res = []

/-- Symbolic execution of the fixed function body and its return assignment. -/
abbrev Engine := Sym → Outcome → Sym → Prop

/-- Success of verifyOX covers every produced branch and every executed outcome. -/
@[expose] def verifyOX (ops : Ops) (engine : Engine) (f : Function) (q : Spec) : Prop :=
  ∀ s, ops.prod [q.pre] (seedSub q) (seed f q) s → ∀ o t,
    engine s o t → final o ∧ check ops q o t

/-- Theorem 3's OX condition for the body, conditional on absence of abort. -/
@[expose] def Sound (d : Preds) (engine : Engine) (f : Function) : Prop :=
  ∀ s, s.wf → (∀ t, ¬engine s .abort t) → ∀ ε σ o z, s.holds d ε σ → f.run σ o z →
    ∃ t δ, engine s o t ∧ Extends ε δ ∧ t.holds d δ z

/-- Figure 4 on the operations that can actually be reached by the procedure. -/
@[expose] def Laws (d : Preds) (ops : Ops) (engine : Engine) (f : Function) (q : Spec) : Prop :=
  ProductionContract d [q.pre] (seedSub q) (seed f q)
    (ops.prod [q.pre] (seedSub q) (seed f q)) ∧
  ∀ s, ops.prod [q.pre] (seedSub q) (seed f q) s → ∀ o t, engine s o t →
    final o → ∀ qs ∈ q.post o,
      ConsumptionContract d .ox qs (postSub q o t) t
        (ops.cons .ox qs (postSub q o t) t) (ops.abort qs (postSub q o t) t)

/-- OX validity of the internal body specification, including evaluation of the return
expression. The only program value visible to the caller is the outcome's observable. -/
@[expose] def Valid (d : Preds) (f : Function) (q : Spec) : Prop :=
  ∀ θ h o z, bound θ (names q) → allOf d θ q.pre h → f.run ⟨entry f q θ, h⟩ o z →
    final o ∧ ∃ v, z.sto (observe o) = some v ∧ q.ensures d θ o v z.heap

variable {θ θ' : Logic} {q : Spec} {d : Preds} {ops : Ops} {engine : Engine}
  {f : Function} {o : Outcome} {s t : Sym} {ε δ : Env} {σ z : State}

/-- Supply an arbitrary finite family of values to the initial symbolic variables. -/
theorem realize {xs : List Nat} (hb : bound θ xs) :
    ∃ ε : Env, ∀ i ∈ xs, ε[i]? = θ i := by
  have large : ∃ n, ∀ i ∈ xs, i < n := by
    clear hb
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max (a + 1) n, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.le_max_left ..
      · exact Nat.lt_of_lt_of_le (hn i h) (Nat.le_max_right ..)
  obtain ⟨n, hn⟩ := large
  refine ⟨List.ofFn fun i : Fin n => (θ i.val).getD .null, ?_⟩
  intro i hi
  obtain ⟨v, hv⟩ := hb i hi
  simp [hn i hi, hv]

/-- Restricting to the free variables of a matrix does not change its denotation. -/
theorem allOf_congr {qs : List Simple}
    (ag : ∀ a ∈ qs, ∀ x ∈ a.vars, θ x = θ' x) : allOf d θ qs = allOf d θ' qs := by
  induction qs with
  | nil => rfl
  | cons a qs ih =>
    have eq : a.eval θ = a.eval θ' := by
      let ρ : Sub := ⟨a.vars, fun _ => θ'⟩
      let ρ' : Sub := ⟨a.vars, fun _ => θ⟩
      have le : ρ.le ρ' := fun x h => ⟨h, fun _ => ag a List.mem_cons_self x h⟩
      exact Sub.stable (q := a) le (fun _ h => h) []
    have eq' := ih (fun b hb => ag b (List.mem_cons_of_mem _ hb))
    change star (interp d θ a) (allOf d θ qs) = star (interp d θ' a) (allOf d θ' qs)
    rw [eq', interp, interp, eq]

/-- A seed model for every concrete precondition valuation, retaining agreement at
all freshly allocated names in the input substitution. -/
theorem seed_model (hb : bound θ (names q)) (f : Function) (d : Preds) :
    ∃ ε, (seed f q).holds d ε ⟨entry f q θ, empty⟩ ∧
      ∀ i ∈ names q, ε[i]? = θ i := by
  obtain ⟨ε, hv⟩ := realize hb
  have eq : restrict ((seedSub q).val ε) (names q) = restrict θ (names q) := by
    funext x
    by_cases hx : x ∈ names q
    · simp [seedSub, restrict, hx, hv _ hx]
    · simp [restrict, hx]
  refine ⟨ε, ⟨?_, ?_, rfl⟩, hv⟩
  · intro i hi
    obtain ⟨v, he⟩ := hb i hi
    exact ⟨v, by simp [seedSub, restrict, hi, hv _ hi, he]⟩
  · change some (entry f q ((seedSub q).val ε)) = some (entry f q θ)
    unfold entry
    rw [eq]

/-- A value present in the input remains present after any OX extension. -/
theorem seed_stable (hb : bound θ (names q)) (hv : ∀ i ∈ names q, ε[i]? = θ i)
    (ext : Extends ε δ) (i : Nat) (hi : i ∈ names q) : (seedSub q).val δ i = θ i := by
  obtain ⟨v, he⟩ := hb i hi
  have h := ext.read ((hv i hi).trans he)
  simp [seedSub, restrict, hi, h, he]

/-- A zipped list of witnesses binds every listed variable to its selected value. -/
theorem lookup_zip (g : Nat → Val) {xs : List Nat} {i : Nat} (hi : i ∈ xs) :
    (xs.zip (xs.map g)).lookup i = some (g i) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : i = a
    · subst a
      simp
    · have hm := (List.mem_cons.mp hi).resolve_left h
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih hm]

/-- Recover the witnesses by reading the substitution after postcondition consumption.
Agreement of each matrix variable is proved before hiding locals. -/
theorem recover {qs : List Simple} {ρ : Sub} {u : Sym}
    (sc : wellScoped q) (ho : final o) (inPost : qs ∈ q.post o)
    (agree : ∀ i ∈ names q, (seedSub q).val δ i = θ i)
    (rem : Removed d .ox qs (postSub q o t) t ρ u)
    (hu : u.pc δ) (hs : t.sto δ = some z.sto) (ma : allOf d (ρ.val δ) qs z.heap) :
    ∃ v, z.sto (observe o) = some v ∧ q.ensures d θ o v z.heap := by
  obtain ⟨_, _, wf, _, le, cov, _⟩ := rem
  have eq := (le q.result List.mem_cons_self).2 δ
  obtain ⟨v, hv⟩ := wf δ hu q.result (le q.result List.mem_cons_self).1
  have read : z.sto (observe o) = some v := by
    simpa [postSub, hs] using eq.symm.trans hv
  let g := fun n => (ρ.val δ n).getD .null
  have vg : v = g q.result := by simp [g, hv]
  refine ⟨v, read, (q.witnesses o).map g, List.length_map g, qs, inPost, ?_⟩
  suffices h : ∀ a ∈ qs, ∀ x ∈ a.vars,
      q.bind o θ (v :: (q.witnesses o).map g) x = ρ.val δ x by
    rw [allOf_congr h]
    exact ma
  intro a ha x hx
  unfold Spec.bind
  split
  · rename_i hb
    have binding := lookup_zip g hb
    rw [vg]
    change ((q.result :: q.witnesses o).zip ((q.result :: q.witnesses o).map g)).lookup x = _
    obtain ⟨w, hw⟩ := wf δ hu x (cov a ha x hx)
    exact binding.trans (by simp [g, hw])
  · rename_i hn
    have hi := (sc.2 o ho qs inPost a ha x hx).resolve_left hn
    have ne : x ≠ q.result := fun he => hn (List.mem_cons.mpr (Or.inl he))
    have ext := (le x (List.mem_cons_of_mem q.result hi)).2 δ
    simpa [postSub, ne] using (ext.trans (by simp [postSub, ne, agree x hi])).symm

/-- Property 5 chooses a branch at the concrete valuation. Empty residual resources force
the matched part to be the whole post-heap. -/
theorem post_sound (laws : Laws d ops engine f q) (sc : wellScoped q)
    (prod : ops.prod [q.pre] (seedSub q) (seed f q) s) (hs : engine s o t)
    (ho : final o) (hc : check ops q o t) (hz : t.holds d δ z)
    (agree : ∀ i ∈ names q, (seedSub q).val δ i = θ i) :
    ∃ v, z.sto (observe o) = some v ∧ q.ensures d θ o v z.heap := by
  obtain ⟨qs, inPost, safe, emptyRes⟩ := hc
  have contract := laws.2 s prod o t hs ho qs inPost
  obtain ⟨ρ, u, _, run, model⟩ := contract.2 rfl safe δ z hz
  have rem := contract.1 ρ u run
  obtain ⟨a, b, j, ma, mb⟩ := rem.decompose model.1 hz
  have rest := mb.2.2
  rw [emptyRes ρ u run] at rest
  change b = empty at rest
  subst b
  apply recover sc ho inPost agree rem model.1 hz.2.1
  exact j.drop.symm ▸ ma

/-- §8.2, corresponding to the new-function case of Appendix G.2. This uses the body
simulation and the abstract interface, independently of any particular matching plan. -/
theorem verifyOX_sound (laws : Laws d ops engine f q) (sc : wellScoped q)
    (sound : Sound d engine f) (verified : verifyOX ops engine f q) : Valid d f q := by
  intro θ h o z hb hp hr
  obtain ⟨ε, initial, hv⟩ := seed_model hb f d
  have pre : allOf d ((seedSub q).val ε) q.pre h := by
    have eq : ∀ a ∈ q.pre, ∀ x ∈ a.vars, (seedSub q).val ε x = θ x := by
      intro a ha x hx
      exact seed_stable hb hv (.refl ε) x
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩))
    rw [allOf_congr eq]
    exact hp
  obtain ⟨r, p, prod, guard, m⟩ := laws.1.2 _ _ _ _ initial
    ⟨q.pre, List.mem_cons_self, pre⟩ (left_unit h)
  have mh := Sym.compose initial m guard (left_unit h)
  have valid := (laws.1.1 _ prod).2.1
  have safe : ∀ t, ¬ engine ((seed f q).add r p) .abort t := by
    intro t ht
    rcases (verified _ prod _ _ ht).1 with h | h <;> contradiction
  obtain ⟨t, δ, hs, ext, hz⟩ := sound _ valid safe ε _ o z mh hr
  obtain ⟨ho, hc⟩ := verified _ prod _ _ hs
  exact ⟨ho, post_sound laws sc prod hs ho hc hz (seed_stable hb hv ext)⟩

/-- The defined-return obligation in D.1 applies whenever C succeeds, before executing
ret := E. Record it separately from success of the verifier. -/
@[expose] def SafeReturn (p : Policy) (γ : Core.Context) (d : Preds) (g : Impl)
    (q : Spec) : Prop :=
  ∀ θ h z, bound θ (names q) → allOf d θ q.pre h →
    Run p γ g.body ⟨entry (body p γ g) q θ, h⟩ .ok z → ∃ v, g.result.eval z.sto = some v

/-- The internal postcondition hides all locals. A successful body must permit evaluation
of its return expression. An erroneous body must expose the diagnostic. -/
@[expose] def internalPost (g : Impl) (q : Spec) (d : Preds)
    (θ : Logic) (o : Outcome) (z : State) : Prop :=
  (o = .ok ∧ ∃ v, g.result.eval z.sto = some v ∧ q.ensures d θ o v z.heap) ∨
  (o = .err ∧ ∃ v, z.sto "err" = some v ∧ q.ensures d θ o v z.heap)

/-- Internal OX validity for a function body with D.1's return condition. -/
@[expose] def Internal (p : Policy) (γ : Core.Context) (d : Preds) (g : Impl)
    (q : Spec) : Prop :=
  ∀ θ h o z, bound θ (names q) → allOf d θ q.pre h →
    Run p γ g.body ⟨entry (body p γ g) q θ, h⟩ o z → internalPost g q d θ o z

variable {p : Policy} {γ : Core.Context} {g : Impl}

/-- Every valid internalization must satisfy this condition. -/
theorem Internal.safe (valid : Internal p γ d g q) : SafeReturn p γ d g q := by
  intro θ h z hb hp hr
  rcases valid θ h .ok z hb hp hr with ⟨_, v, hv, _⟩ | ⟨ho, _⟩
  · exact ⟨v, hv⟩
  · contradiction

/-- Remove the return assignment from a checked procedure when it is defined. -/
theorem internalize (verified : Valid d (body p γ g) q) (safe : SafeReturn p γ d g q) :
    Internal p γ d g q := by
  intro θ h o z hb hp hr
  by_cases ho : o = .ok
  · subst o
    obtain ⟨v, hv⟩ := safe θ h z hb hp hr
    have step : Run p γ (.atom (.assign "ret" g.result)) z .ok (put z "ret" v) :=
      .atom (w := .null) (by simp [Atom.step, hv])
    obtain ⟨_, u, hu, post⟩ := verified θ h .ok _ hb hp (.next hr step)
    change some v = some u at hu
    cases hu
    exact Or.inl ⟨rfl, v, hv, post⟩
  · obtain ⟨done, v, hv, post⟩ := verified θ h o z hb hp (.stop ho hr)
    have he := done.resolve_left ho
    subst o
    exact Or.inr ⟨rfl, v, hv, post⟩

/-- Validity of all OX specifications in an implementation context. -/
@[expose] def Environment (p : Policy) (γ : Core.Context) (d : Preds)
    (Γ : CSE.Context) : Prop :=
  ∀ name q, q ∈ Γ name .ox → ∃ g, γ name = some g ∧ Internal p γ d g q

/-- Add one checked specification to the context. -/
@[expose] def addSpec (Γ : CSE.Context) (name : String) (q : Spec) : CSE.Context
  | y, .ox => if y = name then q :: Γ y .ox else Γ y .ox
  | y, .ux => Γ y .ux

/-- §8.2 context extension under a fixed implementation context. No old specification
is discarded, so this version also allows the addition of another verified alternative. -/
theorem extend_context {Γ : CSE.Context} {name : String}
    (old : Environment p γ d Γ) (member : γ name = some g)
    (laws : Laws d ops engine (body p γ g) q) (sc : wellScoped q)
    (sound : Sound d engine (body p γ g)) (verified : verifyOX ops engine (body p γ g) q)
    (safe : SafeReturn p γ d g q) : Environment p γ d (addSpec Γ name q) := by
  intro y r hr
  by_cases hy : y = name
  · subst y
    simp only [addSpec, ↓reduceIte, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨_, member, internalize (verifyOX_sound laws sc sound verified) safe⟩
    · exact old name r hr
  · exact old y r (by simpa [addSpec, hy] using hr)

end Verify

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
