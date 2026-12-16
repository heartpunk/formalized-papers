module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Recursion

public section

namespace Papers.symbolic_execution_formally_explained.Recursion

variable {L : Signature} {G U P : Type}

/-- No variable leaf is a local name. This is a syntactic test, even under a constant
operation that ignores its arguments. -/
@[expose] def GlobalExpr : Expr L (G ⊕ U) → Prop
  | .var (.inl _) => True
  | .var (.inr _) => False
  | .app _ args => ∀ i, GlobalExpr (args i)

/-- Local names do not appear in any atomic predicate of the condition. -/
@[expose] def GlobalCond : Cond L (G ⊕ U) → Prop
  | .top => True
  | .atom _ args => ∀ i, GlobalExpr (args i)
  | .neg b => GlobalCond b
  | .conj a b => GlobalCond a ∧ GlobalCond b

/-- The main statement has no local variables, including in actual parameters and
untaken branches. The bodies of the procedures themselves may use the formals. -/
inductive Main : Code L G U P → Prop where
  | nil : Main []
  | setG {x e s} : GlobalExpr e → Main s → Main (.setG x e :: s)
  | call {p args s} : (∀ u, GlobalExpr (args u)) → Main s → Main (.call p args :: s)
  | branch {b t f s} :
      GlobalCond b → Main t → Main f → Main s → Main (.branch b t f :: s)
  | loop {b body s} : GlobalCond b → Main body → Main s → Main (.loop b body :: s)

private theorem Main.append {s t : Code L G U P} (hs : Main s) (ht : Main t) :
    Main (s ++ t) := by
  induction hs with
  | nil => exact ht
  | setG h _ ih => exact .setG h ih
  | call h _ ih => exact .call h ih
  | branch h hp hq _ _ _ k => exact .branch h hp hq k
  | loop h hp _ _ j => exact .loop h hp j

/-- The bottom frame is main and still carries the identity on local names, which
its remaining code never reads. Every other frame binds all its parameters. -/
@[expose] def ScopedFrame (τ : U → Expr L (G ⊕ U)) (s : Code L G U P)
    (rest : List ((U → Expr L (G ⊕ U)) × Code L G U P)) : Prop :=
  (rest = [] → τ = (fun u => .var (.inr u)) ∧ Main s) ∧
  (rest ≠ [] → ∀ u, GlobalExpr (τ u))

/-- The invariant includes suspended callers. Returning exposes a frame that
already satisfies it. -/
@[expose] def ScopedStack : List ((U → Expr L (G ⊕ U)) × Code L G U P) → Prop
  | [] => True
  | (τ, s) :: rest => ScopedFrame τ s rest ∧ ScopedStack rest

/-- The reachable scope invariant of the symbolic machine. -/
@[expose] def Scoped (x : Symbolic L G U P) : Prop :=
  ScopedStack x.stack ∧ (∀ g, GlobalExpr (x.globals g)) ∧ GlobalCond x.pc

variable {τ : U → Expr L (G ⊕ U)} {σ : G → Expr L (G ⊕ U)}
  {s : Code L G U P} {rest : List ((U → Expr L (G ⊕ U)) × Code L G U P)}

private theorem ScopedFrame.continueWith {t : Code L G U P} (h : ScopedFrame τ s rest)
    (k : Main s → Main t) : ScopedFrame τ t rest :=
  ⟨fun e => ⟨(h.1 e).1, k (h.1 e).2⟩, h.2⟩

private theorem ScopedFrame.expr (h : ScopedFrame τ s rest) (hg : ∀ g, GlobalExpr (σ g))
    (e : Expr L (G ⊕ U)) (k : Main s → GlobalExpr e) :
    GlobalExpr (e.subst (Sum.elim σ τ)) := by
  induction e with
  | var x =>
    cases x with
    | inl g => exact hg g
    | inr u => exact h.2 (fun z => k (h.1 z).2) u
  | app f args ih => exact fun i => ih i fun m => k m i

private theorem ScopedFrame.cond (h : ScopedFrame τ s rest) (hg : ∀ g, GlobalExpr (σ g))
    (b : Cond L (G ⊕ U)) (k : Main s → GlobalCond b) :
    GlobalCond (b.subst (Sum.elim σ τ)) := by
  induction b with
  | top => exact True.intro
  | atom p args => exact fun i => h.expr hg (args i) fun m => k m i
  | neg _ ih => exact ih k
  | conj _ _ i j => exact ⟨i (fun m => (k m).1), j (fun m => (k m).2)⟩

private theorem global_update {X : Type} [DecidableEq X] {f : X → Expr L (G ⊕ U)}
    (h : ∀ x, GlobalExpr (f x)) (x : X) {e : Expr L (G ⊕ U)} (he : GlobalExpr e) :
    ∀ y, GlobalExpr (update f x e y) := by
  intro y
  unfold update
  split
  · exact he
  · exact h y

private theorem scoped_initial (hs : Main s) : Scoped (initial s) :=
  ⟨⟨⟨fun _ => ⟨rfl, hs⟩, fun h => (h rfl).elim⟩, True.intro⟩,
    fun _ => True.intro, True.intro⟩

private theorem eval_global_expr {e : Expr L (G ⊕ U)} (h : GlobalExpr e)
    (g : G → L.V) (l l' : U → L.V) :
    e.eval (Sum.elim g l) = e.eval (Sum.elim g l') := by
  induction e with
  | var x =>
    cases x with
    | inl => rfl
    | inr => exact False.elim h
  | app f args ih => exact congrArg (L.op f) (funext fun i => ih i (h i))

private theorem eval_global_cond {b : Cond L (G ⊕ U)} (h : GlobalCond b)
    (g : G → L.V) (l l' : U → L.V) :
    b.eval (Sum.elim g l) = b.eval (Sum.elim g l') := by
  induction b with
  | top => rfl
  | atom p args =>
    exact congrArg (L.test p) (funext fun i => eval_global_expr (h i) g l l')
  | neg b ih => exact congrArg Bool.not (ih h)
  | conj a b i j => simp only [Cond.eval, i h.1, j h.2]

variable [DecidableEq G] [DecidableEq U] {D : Decl L G U P} {x y : Symbolic L G U P}

/-- Every symbolic rule preserves scope, including both outcomes of an infeasible guard. -/
theorem scoped_step (hx : Scoped x) (step : SStep D x y) : Scoped y := by
  cases step with
  | @setG τ k rest σ φ x e =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨h.continueWith ?_, tail⟩, global_update hg x (h.expr hg e ?_), pc⟩
    · intro m
      cases m with | setG _ hk => exact hk
    · intro m
      cases m with | setG he _ => exact he
  | @setL τ k rest σ φ u e =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    have hn : rest ≠ [] := fun z => nomatch (h.1 z).2
    exact ⟨⟨⟨fun z => (hn z).elim,
      fun _ => global_update (h.2 hn) u (h.expr hg e (fun m => nomatch m))⟩, tail⟩, hg, pc⟩
  | @call τ k rest σ φ p args =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨⟨fun e => (nomatch e), fun _ u => h.expr hg (args u) ?_⟩,
      ⟨h.continueWith ?_, tail⟩⟩, hg, pc⟩
    · intro m
      cases m with | call ha _ => exact ha u
    · intro m
      cases m with | call _ hk => exact hk
  | ret => exact ⟨hx.1.2, hx.2⟩
  | @branchT τ k rest σ φ b yes no =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨h.continueWith ?_, tail⟩, hg, pc, h.cond hg b ?_⟩
    · intro m
      cases m with | branch _ ht _ hk => exact ht.append hk
    · intro m
      cases m with | branch hb _ _ _ => exact hb
  | @branchF τ k rest σ φ b yes no =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨h.continueWith ?_, tail⟩, hg, pc, h.cond hg b ?_⟩
    · intro m
      cases m with | branch _ _ hf hk => exact hf.append hk
    · intro m
      cases m with | branch hb _ _ _ => exact hb
  | @loopT τ k rest σ φ b body =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨h.continueWith ?_, tail⟩, hg, pc, h.cond hg b ?_⟩
    · intro m
      cases m with | loop hb hp hk => exact hp.append (.loop hb hp hk)
    · intro m
      cases m with | loop hb _ _ => exact hb
  | @loopF τ k rest σ φ b body =>
    obtain ⟨⟨h, tail⟩, hg, pc⟩ := hx
    refine ⟨⟨h.continueWith ?_, tail⟩, hg, pc, h.cond hg b ?_⟩
    · intro m
      cases m with | loop _ _ hk => exact hk
    · intro m
      cases m with | loop hb _ _ => exact hb

/-- Every reachable stack, including the empty stack, satisfies the scope invariant. -/
theorem reachable_scoped (hs : Main s) (run : Star (SStep D) (initial s) x) : Scoped x := by
  induction run with
  | refl => exact scoped_initial hs
  | tail _ step ih => exact scoped_step ih step

/-- Proposition 3.1 under the total-map interpretation of τ. Global images never contain
local names. Each τ(u) is local-free exactly when this is a procedure activation, that
is, when it has a caller. In the main frame τ is still the identity. -/
theorem substitution_scope {k : Code L G U P} {φ : Cond L (G ⊕ U)} (hs : Main s)
    (run : Star (SStep D) (initial s) ⟨(τ, k) :: rest, σ, φ⟩) :
    (∀ g, GlobalExpr (σ g)) ∧ (∀ u, GlobalExpr (τ u) ↔ rest ≠ []) := by
  obtain ⟨⟨h, _⟩, hg, _⟩ := reachable_scoped hs run
  refine ⟨hg, fun u => ⟨?_, fun hn => h.2 hn u⟩⟩
  intro hu z
  rw [(h.1 z).1] at hu
  exact hu

/-- Corollary 3.2. No local name occurs in the path condition at any reachable point. -/
theorem path_scope (hs : Main s) (run : Star (SStep D) (initial s) x) :
    GlobalCond x.pc := (reachable_scoped hs run).2.2

/-- A nonempty main statement x := y followed by a procedure call. The callee
mentions its formal but main only names the two globals. After exactly one step the
total local map still sends that formal to itself, despite the absence of locals in
the global assignment. This tests the domain proviso in Proposition 3.1. -/
theorem main_counterexample (K : Signature) :
    let d : Decl K Bool Unit Unit := fun _ => [.setG true (.var (.inr ()))]
    let k : Code K Bool Unit Unit := [.call () fun _ => .var (.inl false)]
    let p := Cmd.setG false (.var (.inl true)) :: k
    Main p ∧ ∃ t g, SStep d (initial p) ⟨[(t, k)], g, .top⟩ ∧
      t () = .var (.inr ()) ∧ ¬ GlobalExpr (t ()) := by
  intro d k p
  refine ⟨.setG True.intro (.call (fun _ => True.intro) .nil), ?_⟩
  exact ⟨_, _, .setG, rfl, fun z => z⟩

/-- The initial globals alone determine both path feasibility and the realized
global environment, even at points where main has regained control. -/
theorem local_independence (hs : Main s) (run : Star (SStep D) (initial s) x)
    (g : G → L.V) (l l' : U → L.V) :
    x.pc.eval (Sum.elim g l) = x.pc.eval (Sum.elim g l') ∧
    denote (Sum.elim g l) x.globals = denote (Sum.elim g l') x.globals := by
  obtain ⟨_, hg, pc⟩ := reachable_scoped hs run
  exact ⟨eval_global_cond pc g l l', funext fun i => eval_global_expr (hg i) g l l'⟩

end Papers.symbolic_execution_formally_explained.Recursion
