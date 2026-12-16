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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Biabduction
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Verification

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

open Core

namespace Synthesis

/-- The assertions generated from each cell or predicate. Unlike explicit addresses,
folded predicates can have more than one model. -/
@[expose] def resources (d : Preds) (e : Env) : Res → HP
  | [] => emp
  | c :: cs => star (meaning d (c e)) (resources d e cs)

/-- The resource part of toAsrt preserves and reflects satisfaction. -/
theorem resources_iff (d : Preds) (e : Env) (r : Res) :
    resources d e r = models d e r := by
  induction r with
  | nil => rfl
  | cons c cs ih => rw [resources, ih]; rfl

/-- The store is converted to a collection of equality assertions on the visible
bindings. An unmentioned program variable is unconstrained. -/
@[expose] def equations (visible : String → Prop) (s u : Store) : Prop :=
  ∀ x, visible x → ∀ v, s x = some v → u x = some v

/-- The assertion produced in step 4c, interpreted after turning symbolic variables into
the corresponding logical variables. The pure part consumes exactly the empty heap. -/
@[expose] def toAsrt (d : Preds) (visible : String → Prop) (t : Sym)
    (e : Env) (σ : State) : Prop :=
  ∃ s, t.sto e = some s ∧ star
    (fun h => t.pc e ∧ equations visible s σ.sto ∧ emp h)
    (resources d e t.res) σ.heap

/-- Theorem G.3 in the projected-store form needed at the function boundary. -/
theorem toAsrt_iff {d : Preds} {vis : String → Prop} {t : Sym} {e : Env} {σ : State} :
    toAsrt d vis t e σ ↔
    ∃ s, t.holds d e ⟨s, σ.heap⟩ ∧ equations vis s σ.sto := by
  unfold toAsrt
  rw [resources_iff]
  constructor
  · rintro ⟨s, eq, _, h, j, ⟨hp, he, rfl⟩, hm⟩
    exact ⟨s, ⟨hp, eq, j.symm.drop.symm ▸ hm⟩, he⟩
  · rintro ⟨s, ⟨hp, eq, hm⟩, he⟩
    exact ⟨s, eq, empty, σ.heap, left_unit _, ⟨hp, he, rfl⟩, hm⟩

/-- One execution produces one candidate specification. It records the outcome, the
anti-frame to be added to the precondition, and the symbolic result. -/
structure Candidate where
  /-- Successful or erroneous exit. -/
  outcome : Outcome
  /-- Abduced resources to add to the precondition. -/
  anti : Res
  /-- State before projecting away locals. -/
  result : Sym

/-- Support of an anti-frame. It includes logical names occurring in cell contents
and predicate *outs*, beyond the ins and addresses used for Biab-Seq. -/
@[expose] def Supported (a : Res) (xs : List Nat) : Prop :=
  ∀ e δ : Env, (∀ x ∈ xs, e[x]? = δ[x]?) → ∀ c ∈ a, c e = c δ

/-- The interpretation of the generated anti-frame depends only on its free variables. -/
theorem support_eq {a : Res} {xs : List Nat} {e δ : Env} {d : Preds}
    (h : Supported a xs) (agree : ∀ x ∈ xs, e[x]? = δ[x]?) :
    resources d e a = resources d δ a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    have h' : Supported cs xs := fun z u w x hx => h z u w x (List.mem_cons_of_mem c hx)
    rw [resources, resources, h e δ agree c List.mem_cons_self, ih h']

/-- Step 4a. Parameter equalities are handled by the entry store of the procedure. -/
@[expose] def Candidate.pre (g : Candidate) (d : Preds) (q : Spec) (e : Env) : HP :=
  star (allOf d ((Verify.seedSub q).val e) q.pre) (resources d e g.anti)

/-- Steps 4b–d. Hide all logical names except those free in the strengthened precondition.
The quantification over environments is the denotation of ∃(lv(Q) ∖ lv(P)). -/
@[expose] def Candidate.post (g : Candidate) (d : Preds) (q : Spec)
    (xs : List Nat) (e : Env) (σ : State) : Prop :=
  ∃ δ : Env, (∀ x ∈ Verify.names q ++ xs, δ[x]? = e[x]?) ∧
    toAsrt d (fun x => x = Verify.observe g.outcome) g.result δ σ

/-- Steps 1–3 range over every successful production branch and every bi-abductive
execution of the function body followed by the return assignment. -/
@[expose] def synthesise {α : Type} (ops : Ops) (act : Action α) (fix : Repair)
    (names : Names) (c : Tree α) (f : Verify.Function) (q : Spec) (g : Candidate) : Prop :=
  ∃ s, ops.prod [q.pre] (Verify.seedSub q) (Verify.seed f q) s ∧
    Biab act fix names c s g.outcome g.result g.anti

/-- Property 4 and path strengthening on the initial production. -/
@[expose] def SeedLaws (d : Preds) (ops : Ops) (f : Verify.Function) (q : Spec) : Prop :=
  ProductionContract d [q.pre] (Verify.seedSub q) (Verify.seed f q)
    (ops.prod [q.pre] (Verify.seedSub q) (Verify.seed f q))

variable {α : Type} {act : Action α} {fix : Repair} {names : Names} {c : Tree α}
  {ops : Ops} {d : Preds} {f : Verify.Function} {q : Spec} {g : Candidate}
  {s : Sym} {σ : State} {e δ : Env} {xs : List Nat}

/-- Extract the original resource and the anti-frame from a concrete input witness. -/
theorem pre_of_seed (laws : SeedLaws d ops f q)
    (prod : ops.prod [q.pre] (Verify.seedSub q) (Verify.seed f q) s)
    (hs : (frame s g.anti).holds d δ σ) :
    σ.sto = Verify.entry f q ((Verify.seedSub q).val δ) ∧
      (Verify.seed f q).pc δ ∧ g.pre d q δ σ.heap := by
  obtain ⟨sto, _, inc, r, split, sound⟩ := laws.1 s prod
  have eq : s.res = r := split
  have hm : models d δ (s.res ++ g.anti) σ.heap := hs.2.2
  rw [models_append, eq] at hm
  obtain ⟨a, b, j, ha, hb⟩ := hm
  obtain ⟨qs, mem, ma⟩ := sound δ _ hs.1.1 ha
  obtain rfl := List.mem_singleton.mp mem
  have st : s.sto δ = some σ.sto := hs.2.1
  rw [sto] at st
  refine ⟨(Option.some.inj st).symm, inc _ hs.1.1, a, b, j, ma, ?_⟩
  rw [resources_iff]
  exact hb

/-- The internal, operational form of UX validity for the compiled body. The witness
retains the whole local store even though the caller sees only the return or error. -/
@[expose] def Candidate.valid (g : Candidate) (d : Preds) (q : Spec)
    (f : Verify.Function) (xs : List Nat) : Prop :=
  ∀ e σ, g.post d q xs e σ →
    (Verify.seed f q).pc e ∧
    ∃ h u, g.pre d q e h ∧
      f.run ⟨Verify.entry f q ((Verify.seedSub q).val e), h⟩ g.outcome ⟨u, σ.heap⟩ ∧
      equations (fun x => x = Verify.observe g.outcome) u σ.sto

/-- Theorem 8 for a fixed implementation context. This proof goes through the concrete UX
frame property, avoiding a requirement that retry preserve an identical symbolic syntax. -/
theorem theorem8 {run : α → Transition} (laws : SeedLaws d ops f q)
    (ok : Under d act run) (fr : ConcreteFrame run)
    (body : ∀ τ o z, RunTree run c τ o z → f.run τ o z)
    (support : Supported g.anti xs)
    (generated : synthesise ops act fix names c f q g) :
    final g.outcome ∧ g.valid d q f xs := by
  obtain ⟨s, prod, bi⟩ := generated
  refine ⟨bi.terminal, ?_⟩
  rintro e σ ⟨δ, agree, post⟩
  obtain ⟨u, hm, vis⟩ := toAsrt_iff.mp post
  obtain ⟨τ, ht, hr⟩ := biab_semantic ok fr bi hm
  obtain ⟨st, hp, pre⟩ := pre_of_seed (g := g) laws prod ht
  have eq : (Verify.seedSub q).val δ = (Verify.seedSub q).val e := by
    funext x
    by_cases hx : x ∈ Verify.names q
    · simp [Verify.seedSub, restrict, hx, agree x (List.mem_append_left _ hx)]
    · simp [Verify.seedSub, restrict, hx]
  have anti := support_eq (d := d) support
    (e := δ) (δ := e) (fun x hx => agree x (List.mem_append_right _ hx))
  change bound ((Verify.seedSub q).val δ) (Verify.names q) at hp
  unfold Candidate.pre at pre
  rw [anti, eq] at pre
  rw [eq] at hp st
  refine ⟨hp, τ.heap, u, pre, ?_, vis⟩
  rw [← st]
  exact body _ _ _ hr

/-- Instantiate the sequence projection on the paper's concrete command grammar. -/
@[expose] def tree : Cmd → Tree Cmd
  | .seq c d => .seq (tree c) (tree d)
  | other => .leaf other

/-- The semantic run reconstructed by §7 is a run of the original program. -/
theorem tree_run {p : Policy} {γ : Core.Context} {cmd : Cmd} {τ z : State} {o : Outcome}
    (h : RunTree (Run p γ) (tree cmd) τ o z) : Run p γ cmd τ o z := by
  induction cmd generalizing τ z o with
  | seq c d ih₁ ih₂ =>
    rw [tree] at h
    cases h with
    | next h k => exact .next (ih₁ h) (ih₂ k)
    | stop h k => exact .stop k (ih₁ h)
  | atom | call | branch => simp only [tree] at h; cases h with | base hr => exact hr

/-- Coalescing specifications with a shared precondition preserves UX validity.
No exclusivity of the postcondition disjuncts is necessary (Remark 11). -/
theorem coalesce {P Q R : State → Prop} {T : State → State → Prop}
    (left : ∀ z, Q z → ∃ s, P s ∧ T s z)
    (right : ∀ z, R z → ∃ s, P s ∧ T s z) :
    ∀ z, (Q z ∨ R z) → ∃ s, P s ∧ T s z := by
  intro z hz
  exact hz.elim (left z) (right z)

end Synthesis

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
