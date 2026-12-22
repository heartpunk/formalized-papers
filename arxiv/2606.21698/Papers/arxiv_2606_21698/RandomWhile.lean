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

public import Papers.arxiv_2606_21698.Sampling
public import Papers.arxiv_2606_21698.While
public import Papers.arxiv_2606_21698.Paths

/-! # The sampling index for every rule of While (§7, pp. 14–15) -/

public section

namespace Papers.arxiv_2606_21698.RandomWhile

/-- The left summand keeps the source syntax over ordinary names. The right samples into x. -/
abbrev Command := While.Cmd ⊕ Nat

/-- Only the stores and the command alphabet grow. -/
abbrev lang : Language :=
  { While.lang with
    X := Nat ⊕ Nat
    F := Command
    arity := fun f => Sum.elim While.arity (fun _ => 0) f }

/-- Guards are While tests embedded over ordinary names. Sampling has the true guard. -/
@[expose] def guard : Command → Condition lang
  | .inl f => (While.guard f).subst fun x => .var (.inl x)
  | .inr _ => top lang

/-- Embed Figure 1 targets and ordinary outputs. Only sequencing forwards a premise store.
The sampling output comes directly from §7, including for the infeasible polarity. -/
@[expose] def rule : (f : Command) → (w : Fin (lang.arity f) → Bool) → Bool → Rule lang w
  | .inr x, _, _ => ⟨.var .stop, Sampling.output While.opArity x⟩
  | .inl f, w, b =>
    let r := While.rule f w b
    ⟨r.target.eval (fun op args => .app (.inl op) args) Expr.var,
      fun y => match y with
      | .inl x => (r.output x).subst fun p => .var (p.1, .inl p.2)
      | .inr i => match f with
        | .seq => .var (some (0 : Fin 2), .inr i)
        | _ => .var (none, .inr i)⟩

/-- The entire specification supplied to Definitions 4 and 7. -/
abbrev spec : Specification lang := ⟨guard, rule⟩

/-- Identify the action whose store is committed. Testing a loop or conditional does
not execute its body or branches, even though Definition 7 requires their premises. -/
@[expose] def draw : Program lang → Option Nat
  | .stop => none
  | .node (.inr x) _ => some x
  | .node (.inl .seq) args => draw (args (0 : Fin 2))
  | .node (.inl _) _ => none

/-- The unconsumed tail consists of the original names beginning at k. -/
@[expose] def Tail (σ : Store lang) (k : Nat) : Prop :=
  ∀ i, σ (.inr i) = .var (.inr (k + i))

/-- A single committed sample consumes exactly one name. -/
@[expose] def advance (p : Program lang) (k : Nat) : Nat :=
  if (draw p).isSome then k + 1 else k

/-- The sample destination gets precisely the next name. The rest of X is unchanged. -/
@[expose] def Effect (p : Program lang) (σ τ : Store lang) (k : Nat) : Prop :=
  Tail τ (advance p k) ∧ ∀ x, draw p = some x →
    τ (.inl x) = .var (.inr k) ∧ ∀ y, y ≠ x → τ (.inl y) = σ (.inl y)

/-- The invariant is preserved by every raw successor, for every progression mask and
polarity admitted by the semantics. No feasibility or termination premise is used. -/
theorem step (p : Program lang) (σ : Store lang) (φ : Condition lang)
    (z : Symbolic lang) (k : Nat) (h : Tail σ k) (s : symbolic spec p σ φ z) :
    Effect p σ z.store k := by
  induction p generalizing z with
  | stop => exact False.elim s
  | node f args ih =>
    rw [symbolic] at s
    obtain ⟨out, b, hs, rfl⟩ := s
    cases f with
    | inr x =>
      have e : out = Fin.elim0 := funext fun i => Fin.elim0 i
      subst out
      obtain ⟨head, tail⟩ := Sampling.sample_index x σ k h
      refine ⟨tail, ?_⟩
      intro y hy
      change some x = some y at hy
      cases hy
      exact ⟨head, (Sampling.symbolic_sample x σ).2.1⟩
    | inl f =>
      cases f with
      | seq =>
        have eq : (applySymbolic spec (.inl .seq) args σ φ out b).store =
            (out (0 : Fin 2)).store := by
          funext y
          cases y <;> rfl
        rw [eq]
        exact ih (0 : Fin 2) (out (0 : Fin 2)) (hs (0 : Fin 2))
      | skip | assign | ite | loop =>
        exact ⟨h, fun _ e => nomatch e⟩

/-- Follow the actual sources of a finite path, excluding the residual program. -/
@[expose] def index (x : Symbolic lang) (k : Nat) : List (Symbolic lang) → Nat
  | [] => k
  | y :: ys => index y (advance x.prog k) ys

/-- The stream invariant at the end of any prefix, from any valid offset. -/
theorem path {x : Symbolic lang} {xs : List (Symbolic lang)}
    (run : Path (SStep spec) x xs) (k : Nat) (h : Tail x.store k) :
    Tail (xs.getLastD x).store (index x k xs) := by
  induction run generalizing k with
  | nil => exact h
  | cons s _ ih =>
    rw [List.getLastD_cons, index]
    exact ih _ (step _ _ _ _ _ h s).1

/-- From identity, every finite symbolic path computes its own offset. -/
theorem from_initial {p : Program lang} {xs : List (Symbolic lang)}
    (run : Path (SStep spec) (initial p) xs) :
    Tail (xs.getLastD (initial p)).store (index (initial p) 0 xs) :=
  path run 0 (fun i => by rw [Nat.zero_add]; rfl)

/-- Realizing a feasible prefix recovers every concrete step and the exact stream tail. -/
theorem sound (p : Program lang) (v : State lang) (xs : List (Symbolic lang))
    (run : Path (SStep spec) (initial p) xs)
    (ok : Feasible v (xs.getLastD (initial p))) :
    Path (CStep spec) (start p v) (xs.map (realize v)) ∧
    ∀ i, (realize v (xs.getLastD (initial p))).store (.inr i) =
      v (.inr (index (initial p) 0 xs + i)) := by
  refine ⟨(correctness spec p v xs run ok).2.1, ?_⟩
  intro i
  unfold realize after
  simp only [from_initial run i, Expr.eval]

/-- Every concrete prefix has a feasible indexed witness with all intermediate stores. -/
theorem complete (p : Program lang) (v : State lang) (cs : List (Concrete lang))
    (run : Path (CStep spec) (start p v) cs) :
    ∃ xs, Path (SStep spec) (initial p) xs ∧ (∀ z ∈ initial p :: xs, Feasible v z) ∧
      xs.map (realize v) = cs ∧ Tail (xs.getLastD (initial p)).store (index (initial p) 0 xs) := by
  obtain ⟨xs, r, h, e, _⟩ := completeness spec p v cs run
  exact ⟨xs, r, h, e, from_initial r⟩

/-- Draw first into variable 0 and then into variable 1. -/
@[expose] def twice : Program lang :=
  .node (.inl .seq) (While.pair (.node (.inr 0) Fin.elim0) (.node (.inr 1) Fin.elim0))

/-- Both premises of the first step sample. Only the left one commits its output.
Every initial valuation admits a feasible execution with the two distinct names. -/
theorem two_draws (v : State lang) :
    ∃ a b, Path (SStep spec) (initial twice) [a, b] ∧ Feasible v b ∧
      a.prog = .node (.inr 1) Fin.elim0 ∧ b.prog = .stop ∧
      a.store (.inl 0) = .var (.inr 0) ∧ Tail a.store 1 ∧
      b.store (.inl 0) = .var (.inr 0) ∧ b.store (.inl 1) = .var (.inr 1) ∧
      Tail b.store 2 := by
  let out := fun i : Fin 2 =>
    applySymbolic spec (.inr i.val) Fin.elim0 .var (top lang) Fin.elim0 true
  let a := applySymbolic spec (.inl .seq)
    (While.pair (.node (.inr 0) Fin.elim0) (.node (.inr 1) Fin.elim0))
    .var (top lang) out true
  let b := applySymbolic spec (.inr 1) Fin.elim0 a.store a.pc Fin.elim0 true
  have first : SStep spec (initial twice) a := by
    change symbolic spec twice .var (top lang) a
    unfold twice symbolic
    refine ⟨out, true, ?_, rfl⟩
    intro i
    change Fin 2 at i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) i
    · exact ⟨Fin.elim0, true, fun k => k.elim0, rfl⟩
    · exact ⟨Fin.elim0, true, fun k => k.elim0, rfl⟩
  have second : SStep spec a b := ⟨Fin.elim0, true, fun k => k.elim0, rfl⟩
  have run := Path.cons first (.cons second (.nil _))
  exact ⟨a, b, run, rfl, rfl, rfl, rfl, from_initial (.cons first (.nil _)), rfl, rfl,
    from_initial run⟩

end Papers.arxiv_2606_21698.RandomWhile
