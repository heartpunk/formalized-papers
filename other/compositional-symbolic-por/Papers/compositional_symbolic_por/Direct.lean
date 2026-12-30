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

public import Papers.compositional_symbolic_por.Syntax

public section

namespace Papers.compositional_symbolic_por

/-- Left sequencing and either side of parallel composition, as on p. 9:5. -/
inductive Context where
  | hole
  | seq (c : Context) (b : Stmt)
  | left (c : Context) (b : Stmt)
  | right (a : Stmt) (c : Context)

/-- Place a statement into a context. -/
@[expose] def Context.plug : Context → Stmt → Stmt
  | .hole, s => s
  | .seq c b, s => .seq (c.plug s) b
  | .left c b, s => .par (c.plug s) b
  | .right a c, s => .par a (c.plug s)

/-- A relation between two configurations, written with curried arguments. -/
abbrev Rel (α : Type) := Stmt → α → Stmt → α → Prop

variable {α β : Type}

/-- Figure 3, the two in-context rules. The head relation is a parameter. -/
inductive Under (R : Rel α) : Rel α where
  | ctx (c : Context) {s t r u} (step : R s t r u) : Under R (c.plug s) t (c.plug r) u

/-- TraceSemantics.v:26–29, curried as in Rel. Neither the state nor the
statement type is fixed. The same admitted function surrounds both endpoints. -/
inductive ContextRed.{u,v} {X : Type u} {Y : Type v} (allowed : (Y → Y) → Prop)
    (head : Y → X → Y → X → Prop) : Y → X → Y → X → Prop where
  | lift {f : Y → Y} (ok : allowed f) {s t r w} (step : head s t r w) :
      ContextRed allowed head (f s) t (f r) w

/-- Parallel.v: the grammar as a predicate on functions. -/
inductive IsContext : (Stmt → Stmt) → Prop where
  | hole : IsContext (fun s => s)
  | seq {f} (h : IsContext f) (b : Stmt) : IsContext (fun s => .seq (f s) b)
  | left {f} (h : IsContext f) (b : Stmt) : IsContext (fun s => .par (f s) b)
  | right (a : Stmt) {f} (h : IsContext f) : IsContext (fun s => .par a (f s))

/-- Every syntactic context gives an admitted function. -/
theorem Context.admitted (c : Context) : IsContext c.plug := by
  induction c with
  | hole => exact .hole
  | seq _ b ih => exact .seq ih b
  | left _ b ih => exact .left ih b
  | right a _ ih => exact .right a ih

/-- The function grammar adds no new contexts. -/
theorem IsContext.represented {f} (h : IsContext f) : ∃ c : Context, f = c.plug := by
  induction h with
  | hole => exact ⟨.hole, rfl⟩
  | seq _ b ih => obtain ⟨c, rfl⟩ := ih; exact ⟨.seq c b, rfl⟩
  | left _ b ih => obtain ⟨c, rfl⟩ := ih; exact ⟨.left c b, rfl⟩
  | right a _ ih => obtain ⟨c, rfl⟩ := ih; exact ⟨.right a c, rfl⟩

/-- Parallel.v, context_comp. -/
theorem IsContext.comp {f g} (hf : IsContext f) (hg : IsContext g) :
    IsContext (fun s => f (g s)) := by
  induction hf with
  | hole => exact hg
  | seq _ b ih => exact .seq ih b
  | left _ b ih => exact .left ih b
  | right a _ ih => exact .right a ih

/-- TraceSemantics.v, context_injective. -/
theorem IsContext.injective {f} (h : IsContext f) {s r} (eq : f s = f r) : s = r := by
  induction h with
  | hole => exact eq
  | seq _ _ ih => exact ih (Stmt.seq.inj eq).1
  | left _ _ ih => exact ih (Stmt.par.inj eq).1
  | right _ _ ih => exact ih (Stmt.par.inj eq).2

/-- TraceSemantics.v, under_C. Only the grammar instance needs composition. -/
theorem ContextRed.under {R : Rel α} {s t r w f}
    (d : ContextRed IsContext R s t r w) (hf : IsContext f) :
    ContextRed IsContext R (f s) t (f r) w := by
  cases d with
  | lift hg step => exact .lift (hf.comp hg) step

/-- The specialization is exact for every head relation, including POR heads. -/
theorem under_iff {R : Rel α} {s t r w} :
    Under R s t r w ↔ ContextRed IsContext R s t r w := by
  constructor
  · rintro ⟨c, e⟩
    exact .lift c.admitted e
  · rintro ⟨h, e⟩
    obtain ⟨c, rfl⟩ := h.represented
    exact .ctx c e

/-- Figure 3, left column. The two symbolic branch choices have no premises. -/
inductive SHead : Rel Sym where
  | assign {t x e} :
      SHead (.assign x e) t .skip (t.snoc (.write ⟨x, e⟩))
  | yes {t b p q} : SHead (.cond b p q) t p (t.snoc (.test b))
  | no {t b p q} : SHead (.cond b p q) t q (t.snoc (.test (.neg b)))
  | enter {t b p} : SHead (.loop b p) t (.seq p (.loop b p)) (t.snoc (.test b))
  | exit {t b p} : SHead (.loop b p) t .skip (t.snoc (.test (.neg b)))
  | seq {t p} : SHead (.seq .skip p) t p t
  | par {t} : SHead (.par .skip .skip) t .skip t

/-- Figure 3, right column. Branch choices inspect the final valuation. -/
inductive CHead (v : Val) : Rel Con where
  | assign {t x e} : CHead v (.assign x e) t .skip (t.snoc ⟨x, e⟩)
  | yes {t b p q} (h : Guard.eval (finalVal v t) b = true) :
      CHead v (.cond b p q) t p t
  | no {t b p q} (h : Guard.eval (finalVal v t) b = false) :
      CHead v (.cond b p q) t q t
  | enter {t b p} (h : Guard.eval (finalVal v t) b = true) :
      CHead v (.loop b p) t (.seq p (.loop b p)) t
  | exit {t b p} (h : Guard.eval (finalVal v t) b = false) :
      CHead v (.loop b p) t .skip t
  | seq {t p} : CHead v (.seq .skip p) t p t
  | par {t} : CHead v (.par .skip .skip) t .skip t

/-- Definition 2.8, symbolic transition. -/
abbrev SStep := Under SHead

/-- Definition 2.8, concrete transition. -/
abbrev CStep (v : Val) := Under (CHead v)

/-- The stepwise reflexive transitive closure of §5.2. -/
inductive Run (R : Rel α) : Rel α where
  | refl {s t} : Run R s t s t
  | snoc {s t r u p w} (front : Run R s t r u) (last : R r u p w) : Run R s t p w

/-- Simulation with a side condition on the outgoing source trace. -/
@[expose] def Matches (R : Rel α) (S : Rel β) (A : α → β → Prop) (P : α → Prop) : Prop :=
  ∀ ⦃s r t u t'⦄, A t u → R s t r t' → P t' → ∃ u', S s u r u' ∧ A t' u'

/-- Backwards propagation of the side condition. -/
@[expose] def PrefixClosed (R : Rel α) (P : α → Prop) : Prop :=
  ∀ ⦃s t r u⦄, R s t r u → P u → P t

variable {R : Rel α} {S : Rel β} {A : α → β → Prop} {P : α → Prop}

/-- Head simulation lifts for any shared predicate, even without injectivity. -/
theorem Matches.liftContext (h : Matches R S A P) (allowed : (Stmt → Stmt) → Prop) :
    Matches (ContextRed allowed R) (ContextRed allowed S) A P := by
  intro s r t u t' a step ok
  cases step with
  | lift hf e =>
    obtain ⟨u', d, b⟩ := h a e ok
    exact ⟨u', .lift hf d, b⟩

/-- Figure 3 specializes the general lifting to the function grammar. -/
theorem Matches.context (h : Matches R S A P) : Matches (Under R) (Under S) A P := by
  intro s r t u t' a step ok
  obtain ⟨u', d, b⟩ := h.liftContext IsContext a (under_iff.mp step) ok
  exact ⟨u', under_iff.mpr d, b⟩

/-- Induction on the last step, preserving the statement at every matched endpoint. -/
theorem Matches.run (h : Matches R S A P) (mono : PrefixClosed R P) :
    Matches (Run R) (Run S) A P := by
  intro s r t u t' a path ok
  induction path with
  | refl => exact ⟨u, .refl, a⟩
  | snoc _ last ih =>
    obtain ⟨w, front, b⟩ := ih a (mono last ok)
    obtain ⟨w', final, c⟩ := h b last ok
    exact ⟨w', .snoc front final, c⟩

/-- A correspondence of computations, with feasibility required on the symbolic side. -/
structure Bisim (R : Rel α) (S : Rel β) (A : α → β → Prop) (P : α → Prop) : Prop where
  /-- A feasible symbolic computation admits a matching concrete computation. -/
  sound : Matches R S A P
  /-- Every concrete computation admits a matching symbolic computation. -/
  complete : Matches S R (fun u t => A t u) (fun _ => True)

/-- When the side condition propagates backwards, both directions lift to runs. -/
theorem Bisim.run (h : Bisim R S A P) (mono : PrefixClosed R P) :
    Bisim (Run R) (Run S) A P :=
  ⟨Matches.run h.sound mono, Matches.run h.complete (by intro _ _ _ _ _ _; trivial)⟩

variable {v : Val} {t : Sym} {u : Con}

/-- Lemma 2.11 lifted to Figure 3. -/
theorem direct_prefix (v : Val) : PrefixClosed SStep (Feasible v) := by
  intro s t r u step ok
  cases step with
  | ctx _ e =>
    cases e <;> first | exact ok | exact feasible_prefix ok

/-- Matching assignment events preserve abstraction. -/
theorem Abstracts.write (h : Abstracts v t u) (w : Write) :
    Abstracts v (t.snoc (.write w)) (u.snoc w) := by
  refine ⟨h.1, ?_⟩
  change setVar (finalVal v u) w.x (w.e.eval (finalVal v u)) =
    realize v (setVar (subst t) w.x (w.e.sub (subst t)))
  rw [realize_set, h.2]

/-- Concrete guards can be tested using the symbolic store. -/
theorem Abstracts.guard (h : Abstracts v t u) (b : Guard) :
    b.eval (finalVal v u) = b.eval (realize v (subst t)) := by rw [h.2]

/-- Feasible symbolic heads have matching concrete heads. -/
theorem head_sound (v : Val) : Matches SHead (CHead v) (Abstracts v) (Feasible v) := by
  intro s r t u t' a e ok
  cases e with
  | assign => exact ⟨_, .assign, a.write _⟩
  | yes =>
    exact ⟨_, .yes ((a.guard _).trans (feasible_test.mp ok).2), ok, a.2⟩
  | no =>
    exact ⟨_, .no ((a.guard _).trans (feasible_neg.mp ok).2), ok, a.2⟩
  | enter =>
    exact ⟨_, .enter ((a.guard _).trans (feasible_test.mp ok).2), ok, a.2⟩
  | exit =>
    exact ⟨_, .exit ((a.guard _).trans (feasible_neg.mp ok).2), ok, a.2⟩
  | seq => exact ⟨_, .seq, a⟩
  | par => exact ⟨_, .par, a⟩

/-- Every concrete head chooses a feasible symbolic head. -/
theorem head_complete (v : Val) :
    Matches (CHead v) SHead (fun u t => Abstracts v t u) (fun _ => True) := by
  intro s r u t u' a e _
  cases e with
  | assign => exact ⟨_, .assign, a.write _⟩
  | yes g =>
    exact ⟨_, .yes, feasible_test.mpr ⟨a.1, (a.guard _).symm.trans g⟩, a.2⟩
  | no g =>
    exact ⟨_, .no, feasible_neg.mpr ⟨a.1, (a.guard _).symm.trans g⟩, a.2⟩
  | enter g =>
    exact ⟨_, .enter, feasible_test.mpr ⟨a.1, (a.guard _).symm.trans g⟩, a.2⟩
  | exit g =>
    exact ⟨_, .exit, feasible_neg.mpr ⟨a.1, (a.guard _).symm.trans g⟩, a.2⟩
  | seq => exact ⟨_, .seq, a⟩
  | par => exact ⟨_, .par, a⟩

/-- Theorem 2.13. Traces are typed according to the two displayed step clauses. -/
theorem direct_bisim (v : Val) : Bisim SStep (CStep v) (Abstracts v) (Feasible v) :=
  ⟨Matches.context (head_sound v), Matches.context (head_complete v)⟩

/-- Definition 2.12 version of trace correctness. See Printed for Corollary 2.14. -/
theorem direct_correct {s r : Stmt} {t' : Sym} (path : Run SStep s t r t')
    (a : Abstracts v t u) (ok : Feasible v t') :
    ∃ u', Run (CStep v) s u r u' ∧ Abstracts v t' u' :=
  ((direct_bisim v).run (direct_prefix v)).sound a path ok

/-- Corollary 2.15. -/
theorem direct_complete {s r : Stmt} {u' : Con} (path : Run (CStep v) s u r u')
    (a : Abstracts v t u) : ∃ t', Run SStep s t r t' ∧ Abstracts v t' u' :=
  ((direct_bisim v).run (direct_prefix v)).complete a path trivial

end Papers.compositional_symbolic_por
