module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic SOS
and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.Rules

public section

namespace Papers.arxiv_2606_21698

/-- Configuration on the concrete side. Termination is a distinguished term. -/
structure Concrete (L : Language) where
  /-- Program remaining to execute. -/
  prog : Program L
  /-- Current values. -/
  store : State L

/-- A symbolic configuration retains the path condition as a formula. -/
structure Symbolic (L : Language) where
  /-- Program remaining to execute. -/
  prog : Program L
  /-- Expressions for current values in terms of initial ones. -/
  store : Store L
  /-- Constraint on the initial state. -/
  pc : Condition L

variable {L : Language}

/-- Interpret a symbolic configuration in the initial state. -/
@[expose] def realize (v : State L) (x : Symbolic L) : Concrete L :=
  ⟨x.prog, after L.alg v x.store⟩

/-- The initial state satisfies the path condition. -/
@[expose] def Feasible (v : State L) (x : Symbolic L) : Prop := truth v x.pc = true

/-- Start the concrete machine in the given store. -/
@[expose] def start (p : Program L) (v : State L) : Concrete L := ⟨p, v⟩

/-- Start the symbolic machine with identity substitution and the true condition. -/
@[expose] def initial (p : Program L) : Symbolic L := ⟨p, .var, top L⟩

theorem realize_initial (p : Program L) (v : State L) :
    realize v (initial p) = start p v := rfl

theorem feasible_initial (p : Program L) (v : State L) : Feasible v (initial p) := rfl

/-- Definition 4. Select the concrete rule by the premise targets and the guard. -/
@[expose] def applyConcrete (D : Specification L) (f : L.F)
    (args : Fin (L.arity f) → Program L) (v : State L)
    (out : Fin (L.arity f) → Concrete L) : Concrete L :=
  let r := D.rule f (fun i => (out i).prog.progressive) (truth v (D.guard f))
  ⟨targetOf args (fun i => (out i).prog) r,
    concreteOutput L.alg (inputs v (fun i => (out i).store)) r.output⟩

/-- Compute one transition by structural recursion on the source, including every premise. -/
@[expose] def concrete (D : Specification L) (p : Program L) (v : State L)
    (h : Enabled p) : Concrete L :=
  match p with
  | .stop => False.elim h
  | .node f args => applyConcrete D f args v (fun i => concrete D (args i) v (h i))

/-- Definition 7. Fire one of the two rules. Even unused premises contribute their conditions. -/
@[expose] def applySymbolic (D : Specification L) (f : L.F)
    (args : Fin (L.arity f) → Program L) (σ : Store L) (φ : Condition L)
    (out : Fin (L.arity f) → Symbolic L) (b : Bool) : Symbolic L :=
  let r := D.rule f (fun i => (out i).prog.progressive) b
  ⟨targetOf args (fun i => (out i).prog) r,
    symbolicOutput (inputs σ (fun i => (out i).store)) r.output,
    conj (conj φ (polarity b ((D.guard f).subst σ))) (premises fun i => (out i).pc)⟩

/-- The image of the product of the premise successor sets and the two trigger choices.
Infeasible outcomes remain in this relation. -/
@[expose] def symbolic (D : Specification L) (p : Program L) (σ : Store L)
    (φ : Condition L) (y : Symbolic L) : Prop :=
  match p with
  | .stop => False
  | .node f args =>
    ∃ (out : Fin (L.arity f) → Symbolic L) (b : Bool),
      (∀ i, symbolic D (args i) σ φ (out i)) ∧ y = applySymbolic D f args σ φ out b

/-- The concrete transition relation. Terminated configurations have no successors. -/
@[expose] def CStep (D : Specification L) (x y : Concrete L) : Prop :=
  ∃ h : Enabled x.prog, concrete D x.prog x.store h = y

/-- The symbolic transition relation, with the same termination convention. -/
@[expose] def SStep (D : Specification L) (x y : Symbolic L) : Prop :=
  symbolic D x.prog x.store x.pc y

theorem deterministic {D : Specification L} {c d e : Concrete L}
    (hd : CStep D c d) (he : CStep D c e) : d = e := by
  obtain ⟨_, rfl⟩ := hd
  obtain ⟨_, rfl⟩ := he
  rfl

/-- The graph of the recursive function is exactly the premise rule of Definition 4.
In particular, the domain proof in `concrete` imposes no extra restriction on derivations. -/
theorem concrete_rule (D : Specification L) (f : L.F) (args : Fin (L.arity f) → Program L)
    (v : State L) (y : Concrete L) :
    CStep D (start (.node f args) v) y ↔
      ∃ out : Fin (L.arity f) → Concrete L, (∀ i, CStep D (start (args i) v) (out i)) ∧
        applyConcrete D f args v out = y := by
  constructor
  · rintro ⟨h, rfl⟩
    change Enabled (.node f args) at h
    exact ⟨fun i => concrete D (args i) v (h i), fun i => ⟨h i, rfl⟩, rfl⟩
  · rintro ⟨out, steps, rfl⟩
    have hp : Enabled (.node f args) := fun i => (steps i).elim fun h _ => h
    refine ⟨hp, ?_⟩
    change concrete D (.node f args) v hp = _
    rw [concrete]
    apply congrArg (applyConcrete D f args v)
    funext i
    obtain ⟨_, he⟩ := steps i
    exact he

/-- The branch is feasible exactly for the corresponding concrete trigger, the original
condition and the entire premise tuple. The choice of rule itself is independent of v. -/
theorem feasible_rule (D : Specification L) (f : L.F)
    (args : Fin (L.arity f) → Program L) (σ : Store L) (φ : Condition L)
    (out : Fin (L.arity f) → Symbolic L) (b : Bool) (v : State L) :
    Feasible v (applySymbolic D f args σ φ out b) ↔
      truth v φ = true ∧ truth (after L.alg v σ) (D.guard f) = b ∧
        ∀ i, Feasible v (out i) := by
  have hg : truth v (polarity b ((D.guard f).subst σ)) = true ↔
      truth (after L.alg v σ) (D.guard f) = b := by
    unfold truth
    rw [formula_eval_after]
    cases b
    · change (!Formula.eval _ _ _ _ _) = true ↔ _
      simp
    · exact Iff.rfl
  change ((truth v φ && truth v (polarity b ((D.guard f).subst σ))) &&
    truth v (premises fun i => (out i).pc)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, hg, truth_premises, and_assoc]
  rfl

/-- Instantiation of the whole rule commutes with evaluation. In particular, realizing a
target does not change whether the premise is progressive. -/
theorem realize_rule (D : Specification L) (f : L.F)
    (args : Fin (L.arity f) → Program L) (σ : Store L) (φ : Condition L)
    (out : Fin (L.arity f) → Symbolic L) (v : State L) :
    realize v (applySymbolic D f args σ φ out (truth (after L.alg v σ) (D.guard f))) =
      applyConcrete D f args (after L.alg v σ) (fun i => realize v (out i)) := by
  let r := D.rule f (fun i => (out i).prog.progressive) (truth (after L.alg v σ) (D.guard f))
  apply congrArg (Concrete.mk (targetOf args (fun i => (out i).prog) r))
  apply meta_substitution L.alg v (inputs (after L.alg v σ) fun i => (realize v (out i)).store)
    (inputs σ fun i => (out i).store) r.output
  intro b _
  cases b <;> rfl

end Papers.arxiv_2606_21698
