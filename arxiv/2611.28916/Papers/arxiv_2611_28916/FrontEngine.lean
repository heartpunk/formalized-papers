module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontConcrete

public section

namespace Papers.arxiv_2611_28916.Front

/-! ## Symbolic execution (§§3.4 and 4.1)

At a primitive the extensional image groups all visible branches of one outcome.
A raw-memory operation blocked by predicate resources gets a separate miss flag.
At a call we use the contract, without executing the body. Correctness is proved
by matching actual depth-bounded derivations with these symbolic steps.
-/

/-- Ordinary verification and the mode checking termination. -/
inductive Mode where
  | ox | oxt
  deriving DecidableEq

/-- Static operands of symbolic execution. -/
structure Engine (W S : Type) where
  /-- The resources used when interpreting assertions. -/
  resources : Resources S
  /-- Available function specifications. -/
  specs : Specs W S
  /-- Available, previously verified ghost lemmas. -/
  lemmas : Lemmas W S
  /-- The evaluation of the distinguished measure in the current logical environment. -/
  measure : Measure W
  /-- Whether to impose the totality and decrease checks. -/
  mode : Mode

variable {W S : Type}

/-- Image of the visible models under a primitive with the specified outcome. -/
@[expose] def image (a : Primitive S) (p : Path W S) (k : Outcome) : Path W S :=
  fun θ t => ∃ s, p θ s ∧ ¬ a.hidden s ∧ a.step s k t

/-- A miss leaving a predicate chunk is kept separate from concrete misses. -/
@[expose] def concealed (a : Primitive S) (p : Path W S) : Path W S :=
  fun θ s => p θ s ∧ a.hidden s

/-- Program branch guard. -/
@[expose] def branchPath (p : Path W S) (test : S → Bool) (b : Bool) : Path W S :=
  fun θ s => p θ s ∧ test s = b

/-- A contract application checks its precondition on the actual entry state.
The body need not have been verified at the current depth. -/
@[expose] def Ready (e : Engine W S) (p : Path W S) (f : Site W S) : Prop :=
  e.specs f.spec ∧ (∀ θ s, p θ s → f.spec.pre (f.args θ s) (f.enter s)) ∧
  (e.mode = .oxt → f.spec.total = true ∧ (f.spec.measured = true →
    ∀ θ s, p θ s → Decrease (e.measure (f.args θ s)) (e.measure θ)))

/-- Existentially hide the callee's locals after producing the selected postcondition. -/
@[expose] def summarize (p : Path W S) (f : Site W S) (k : Outcome) : Path W S :=
  fun θ t => ∃ s q, p θ s ∧ f.spec.post k (f.args θ s) q ∧ t = f.leave s k q

/-- The final Boolean records the presence of hidden predicates on a miss.
No depth or induction index occurs in these rules. -/
inductive Exec (e : Engine W S) :
    Cmd W S → Path W S → Outcome → Bool → Path W S → Prop where
  | prim {a p k} : k ≠ .abort → Exec e (.prim a) p k false (image a p k)
  | miss {a p} : Exec e (.prim a) p .miss true (concealed a p)
  | ghost {p g k u} : GExec e.resources e.lemmas e.measure g p k u →
      Exec e (.ghost g) p k false u
  | seq {a b p u k flag v} : Exec e a p .ok false u → Exec e b u k flag v →
      Exec e (.seq a b) p k flag v
  | stop {a b p u k flag} : Exec e a p k flag u → k ≠ .ok →
      Exec e (.seq a b) p k flag u
  | branch {a b t p k flag u} (v : Bool) :
      Exec e (if v then a else b) (branchPath p t v) k flag u →
      Exec e (.branch t a b) p k flag u
  | call {f p k} : Ready e p f → (k = .ok ∨ k = .err) →
      Exec e (.call f) p k false (summarize p f k)
  | badCall {f p} : ¬ Ready e p f → Exec e (.call f) p .abort false p

/-- §3.4. An abort or a miss with a remaining predicate may only occur on an infeasible path. -/
@[expose] def Safe (e : Engine W S) (c : Cmd W S) (p : Path W S) : Prop :=
  ∀ k flag u, Exec e c p k flag u → Sat u → k ≠ .abort ∧ (k = .miss → flag = false)

variable {γ : Impl W S} {c : Cmd W S} {s t : S} {e : Engine W S} {p : Path W S}
  {θ : W} {k : Outcome} {n : Nat}

/-- Real commands can never report a symbolic abort. -/
theorem Run.real {d : Option Nat} (run : Run γ d s c k t) : k ≠ .abort := by
  induction run with
  | @prim _ _ a _ _ r => exact a.real r
  | ghost => decide
  | seq _ _ _ ih | stop _ _ ih | call _ _ _ ih | branch _ ih => exact ih

/-- Failure of the contract application would give a satisfiable abort. -/
theorem Safe.ready {f : Site W S} (h : p θ s) (safe : Safe e (.call f) p) :
    Ready e p f :=
  Classical.byContradiction fun bad =>
    (safe _ _ _ (.badCall bad) ⟨_, _, h⟩).1 rfl

/-- Aborting and missing outcomes propagate unchanged through sequencing. -/
theorem Safe.first {a b : Cmd W S} (safe : Safe e (.seq a b) p) : Safe e a p := by
  intro k flag u r sat
  by_cases h : k = .ok
  · subst k
    simp
  · exact safe _ _ _ (.stop r h) sat

/-- Every successor reached on an ok branch inherits the side condition. -/
theorem Safe.second {a b : Cmd W S} {u : Path W S} (safe : Safe e (.seq a b) p)
    (run : Exec e a p .ok false u) : Safe e b u :=
  fun _ _ _ r => safe _ _ _ (.seq run r)

/-- Theorem 3.1 with the depth indexing from §4.1. Agreement on the original logical
variables follows by keeping θ fixed and projecting away fresh internal names. -/
theorem ox_indexed (valid : ValidAt γ e.specs n) (lemmas : ValidLemmas e.lemmas)
    (run : Run γ (some n) s c k t) (h : p θ s) (safe : Safe e c p) :
    ∃ u, Exec e c p k false u ∧ u θ t := by
  induction c generalizing s t k p with
  | prim a =>
    cases run with
    | prim r =>
      have vis : ¬ a.hidden s := by
        intro bad
        cases (safe _ _ _ .miss ⟨_, _, h, bad⟩).2 rfl
      exact ⟨_, .prim (a.real r), s, h, vis, r⟩
  | ghost g =>
    cases run
    have below : Below e.lemmas e.measure (numify (e.measure θ)) :=
      fun l member ρ _ => (lemmas l member).2 ρ
    have noFail : GhostSafe e.resources e.lemmas e.measure g p :=
      fun _ r sat => (safe _ _ _ (.ghost r) sat).1 rfl
    obtain ⟨u, r, hu⟩ := ghost_ox below h noFail
    exact ⟨_, .ghost r, hu⟩
  | seq a b i j =>
    cases run with
    | seq r r' =>
      obtain ⟨u, z, m⟩ := i r h safe.first
      obtain ⟨v, z', m'⟩ := j r' m (safe.second z)
      exact ⟨_, .seq z z', m'⟩
    | stop r bad =>
      obtain ⟨u, z, m⟩ := i r h safe.first
      exact ⟨_, .stop z bad, m⟩
  | branch test a b i j =>
    cases run with
    | branch r =>
      have h' : branchPath p test (test s) θ s := ⟨h, rfl⟩
      have safe' : Safe e (if test s then a else b) (branchPath p test (test s)) :=
        fun _ _ _ z => safe _ _ _ (.branch _ z)
      cases v : test s <;> rw [v] at r safe' h'
      · obtain ⟨u, z, m⟩ := j r h' safe'
        exact ⟨_, .branch false z, m⟩
      · obtain ⟨u, z, m⟩ := i r h' safe'
        exact ⟨_, .branch true z, m⟩
  | call f =>
    have good := safe.ready h
    cases run with
    | call dep lookup r =>
      cases dep with
      | bounded m =>
        obtain ⟨b, found, sl⟩ := valid m (Nat.lt_succ_self _) f.spec good.1
        rw [lookup] at found
        cases found
        obtain ⟨nm, post⟩ := sl _ _ _ _ (good.2.1 _ _ h) r
        have yes : k = .ok ∨ k = .err := by
          have na := r.real
          cases k <;> simp_all
        exact ⟨_, .call good yes, s, _, h, post, rfl⟩

/-- Theorem 3.1. Only executions with a finite derivation are quantified. -/
theorem ox (valid : Valid γ e.specs) (lemmas : ValidLemmas e.lemmas)
    (run : Run γ none s c k t) (h : p θ s) (safe : Safe e c p) :
    ∃ u, Exec e c p k false u ∧ u θ t := by
  obtain ⟨m, r⟩ := depth_iff.mp run
  exact ox_indexed (valid_iff.mp valid m) lemmas r h safe

end Papers.arxiv_2611_28916.Front
