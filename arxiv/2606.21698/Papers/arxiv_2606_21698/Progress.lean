module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted adaptation checks the termination
convention and extensions. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2606_21698.WhileExamples

/-! Preservation and Example 7 adapt the checks offered in the review for @jtheory
(https://github.com/heartpunk/formalized-papers/pull/6#issuecomment-7823975539).
-/

public section

namespace Papers.arxiv_2606_21698.Progress

section Reserve
open While

/-- Figure 1, except that skip moves to the raw term `seq ✓ ✓`.
Definition 1 as modelled allows this target, because ✓ ∈ Σ. -/
@[expose] def badRule : (f : Cmd) → (w : Fin (While.arity f) → Bool) → Bool → Rule lang w
  | .skip, _, _ =>
    ⟨.app (o := Cmd.seq) (fun _ => .var .stop), fun y => .var (none, y)⟩
  | f, w, b => While.rule f w b

/-- The specification with the altered Skip conclusion. -/
@[expose] def badSpec : Specification lang := ⟨While.guard, badRule⟩

/-- A nonterminal program that cannot step. -/
@[expose] def stuck : Stmt := .node .seq fun _ => .stop

/-- The source contains no ✓, yet after one step the run is neither finished nor able to move. -/
theorem enabled_not_preserved (v : State lang) :
    Enabled skip ∧ CStep badSpec (start skip v) (start stuck v) ∧ stuck ≠ .stop ∧
      ¬ Enabled stuck ∧ ∀ c, ¬ CStep badSpec (start stuck v) c := by
  have h : Enabled skip := fun i => Fin.elim0 i
  have hs : ¬ Enabled stuck := fun h => h (0 : Fin 2)
  exact ⟨h, ⟨h, rfl⟩, nofun, hs, fun _ hc => hs hc.1⟩

end Reserve

section Preserve
variable {L : Language}

/-- No ✓ strictly inside a rule target. -/
@[expose] def StopFree {n : Nat} {w : Fin n → Bool} : Expr L.arity (Ref w) → Prop
  | .var .stop => False
  | .var _ => True
  | .app _ args => ∀ i, StopFree (args i)

/-- Every target is either ✓ itself or free of ✓. -/
@[expose] def Reserved (D : Specification L) : Prop :=
  ∀ f w b, (D.rule f w b).target = .var .stop ∨ StopFree (D.rule f w b).target

theorem eval_enabled {n : Nat} {src dst : Fin n → Program L}
    (hs : ∀ i, Enabled (src i)) (hd : ∀ i, dst i = .stop ∨ Enabled (dst i))
    (t : Expr L.arity (Ref fun i => (dst i).progressive)) (ht : StopFree t) :
    Enabled (t.eval Program.node fun
      | .stop => .stop
      | .inl i => src i
      | .inr j => dst j.val) := by
  induction t with
  | var r =>
    cases r with
    | stop => exact ht.elim
    | inl i => exact hs i
    | inr j =>
      rcases hd j.val with h | h
      · have := j.property
        rw [h] at this
        cases this
      · exact h
  | app f args ih => exact fun i => ih i (ht i)

/-- With ✓ reserved in the rules as well, a concrete step ends in ✓ or an enabled program. -/
theorem step_enabled {D : Specification L} (hD : Reserved D) (p : Program L) (v : State L)
    (h : Enabled p) : (concrete D p v h).prog = .stop ∨ Enabled (concrete D p v h).prog := by
  induction p with
  | stop => exact h.elim
  | node f args ih =>
    rw [concrete]
    unfold applyConcrete targetOf
    rcases hD f (fun i => (concrete D (args i) v (h i)).prog.progressive)
      (truth v (D.guard f)) with ht | ht
    · left
      simp only [ht]
      rfl
    · exact .inr (eval_enabled h (fun i => ih i (h i)) _ ht)

/-- The same for symbolic steps, including infeasible ones. -/
theorem sstep_enabled {D : Specification L} (hD : Reserved D) (p : Program L) (σ : Store L)
    (φ : Condition L) (y : Symbolic L) (hy : symbolic D p σ φ y) :
    y.prog = .stop ∨ Enabled y.prog := by
  have h := symbolic_enabled hy
  induction p generalizing y with
  | stop => exact h.elim
  | node f args ih =>
    rw [symbolic] at hy
    obtain ⟨out, b, hs, rfl⟩ := hy
    unfold applySymbolic targetOf
    rcases hD f (fun i => (out i).prog.progressive) b with ht | ht
    · left
      simp only [ht]
      rfl
    · exact .inr (eval_enabled h (fun i => ih i _ (hs i) (h i)) _ ht)

/-- Figure 1 satisfies the condition. -/
theorem while_reserved : Reserved While.spec := by
  have two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
    intro i; exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => k.elim0) j) i
  intro f w b
  cases f with
  | skip | assign => exact .inl rfl
  | seq =>
    right
    change StopFree (if h : w (0 : Fin 2) = true then _ else _)
    split
    · exact two trivial trivial
    · trivial
  | ite => exact .inr trivial
  | loop g =>
    cases b
    · exact .inl rfl
    · exact .inr (two trivial fun _ => trivial)

/-- Nonfinal nodes along any raw path, including infeasible branches, retain coverage. -/
theorem path_coverage {D : Specification L} (safe : Reserved D) {x : Symbolic L}
    {xs : List (Symbolic L)} (hx : x.prog = .stop ∨ Enabled x.prog)
    (run : Path (SStep D) x xs) :
    ∀ y ∈ x :: xs, y.prog ≠ .stop → ∀ v,
      (∃ b, Outgoing D y b ∧ truth v b = true) ↔ truth v y.pc = true := by
  induction run with
  | nil x =>
    intro y hy
    have e : y = x := by simpa using hy
    subst y
    exact fun h => coverage_enabled D _ _ _ (hx.resolve_left h)
  | @cons x z zs step _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact fun h => coverage_enabled D _ _ _ (hx.resolve_left h)
    · exact ih (sstep_enabled safe _ _ _ _ step) y h

/-- Figure 1 permits iteration from every ordinary While program. -/
theorem while_coverage {p : While.Stmt} (hp : Enabled p) {xs : List (Symbolic While.lang)}
    (run : Path (SStep While.spec) (initial p) xs) :
    ∀ y ∈ initial p :: xs, y.prog ≠ .stop → ∀ v,
      (∃ b, Outgoing While.spec y b ∧ truth v b = true) ↔ truth v y.pc = true :=
  path_coverage while_reserved (.inr hp) run

end Preserve

section Example7
open While

private theorem leaf_only (b : Bool) (φ : Test) (y : Symbolic lang)
    (h : symbolic spec (if b then negateX else skip) .var φ y) : ∃ t, y = absLeaf b φ t := by
  cases b
  · change symbolic spec skip .var φ y at h
    unfold skip symbolic at h
    obtain ⟨out, t, _, rfl⟩ := h
    have : out = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨t, by rw [this]; rfl⟩
  · change symbolic spec negateX .var φ y at h
    unfold negateX assign symbolic at h
    obtain ⟨out, t, _, rfl⟩ := h
    have : out = Fin.elim0 := funext fun i => Fin.elim0 i
    exact ⟨t, by rw [this]; rfl⟩

/-- The first step has no successors besides `absBranch`. -/
theorem abs_first (y : Symbolic lang) :
    SStep spec (initial absProgram) y ↔ ∃ b a k, y = absBranch b a k := by
  constructor
  · intro h
    change symbolic spec absProgram .var (top lang) y at h
    unfold absProgram While.ite symbolic at h
    obtain ⟨out, b, hs, rfl⟩ := h
    obtain ⟨a, ha⟩ := leaf_only true (top lang) (out (0 : Fin 2)) (hs (0 : Fin 2))
    obtain ⟨k, hk⟩ := leaf_only false (top lang) (out (1 : Fin 2)) (hs (1 : Fin 2))
    refine ⟨b, a, k, ?_⟩
    have : out = pair (absLeaf true (top lang) a) (absLeaf false (top lang) k) := by
      funext i
      change Fin 2 at i
      exact Fin.cases ha (fun j => Fin.cases hk (fun l => l.elim0) j) i
    rw [this]; rfl
  · rintro ⟨b, a, k, rfl⟩
    exact abs_branch_step b a k

/-- Exactly the two terminal triggers for each raw first-step choice. -/
theorem abs_second (b a k : Bool) (z : Symbolic lang) :
    SStep spec (absBranch b a k) z ↔ ∃ t, z = absLeaf b (absBranch b a k).pc t := by
  constructor
  · intro h
    cases b <;> exact leaf_only _ _ _ h
  · rintro ⟨t, rfl⟩
    exact (abs_final (fun _ => 0) b a k t).1

/-- The transformation as syntax, before realizing it at any input. -/
theorem abs_substitution (b t : Bool) (φ : Test) :
    (absLeaf b φ t).store = fun y =>
      if b ∧ y = 0 then sub (lit 0) (.var 0) else .var y := by
  funext y
  cases b <;> cases y <;> try rfl
  have lift (e : Term) (θ : Option (Fin 0) → Nat → Term) (h : θ none = Expr.var) :
      (e.subst (fun z => .var ((none : Option (Fin 0)), z))).subst
        (fun z => θ z.1 z.2) = e := by
    induction e with
    | var x => exact congrFun h x
    | app o args ih => exact congrArg (Expr.app o) (funext ih)
  exact lift (sub (lit 0) (.var 0)) (inputs .var (fun i => (Fin.elim0 i : Symbolic lang).store)) rfl

/-- The final stores are x ↦ 0 − x and the identity, on every variable and every input. -/
theorem abs_store (v : State lang) (b : Bool) (φ : Test) (t : Bool) :
    (realize v (absLeaf b φ t)).store = fun y => if b ∧ y = 0 then 0 - v 0 else v y := by
  funext y
  cases b
  · rfl
  · cases y <;> rfl

/-- Examples 4 and 7. Realize the two symbolic transitions at every input store.
The negative branch changes only x. This includes every store mapping x to −42. -/
theorem abs_execution (v : State lang) :
    Path (CStep spec) (start absProgram v)
      [start (if v 0 < 0 then negateX else skip) v,
       start .stop (fun y => if v 0 < 0 ∧ y = 0 then 0 - v 0 else v y)] := by
  let b := decide (v 0 < 0)
  let y := absBranch b true true
  let z := absLeaf b y.pc true
  obtain ⟨last, stop, _, ok⟩ := abs_final v b true true true
  have run : Path (SStep spec) (initial absProgram) [y, z] :=
    .cons (abs_branch_step b true true) (.cons last (.nil _))
  have h := (correctness spec absProgram v [y, z] run
    (ok.mpr ⟨⟨rfl, rfl, rfl⟩, rfl⟩)).2.1
  have first : realize v y = start (if v 0 < 0 then negateX else skip) v := by
    have eq : realize v y = start (if b then negateX else skip) v := by
      unfold y absBranch
      cases b <;> rfl
    simpa only [b, decide_eq_true_eq] using eq
  have final : realize v z = start (L := lang) .stop
      (fun i => if v 0 < 0 ∧ i = 0 then 0 - v 0 else v i) := by
    change Concrete.mk (L := lang) z.prog (realize v z).store = _
    change z.prog = .stop at stop
    rw [stop, abs_store v b y.pc true]
    simp only [b, decide_eq_true_eq, start]
  simpa only [List.map_cons, List.map_nil, first, final] using h

end Example7

end Papers.arxiv_2606_21698.Progress
