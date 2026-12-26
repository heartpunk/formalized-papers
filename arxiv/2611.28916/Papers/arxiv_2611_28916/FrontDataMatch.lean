module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.FrontDataLogic
public import Papers.arxiv_2611_28916.FrontGhost

public section

namespace Papers.arxiv_2611_28916.Front.Data.Match

open Enc

/-! ## Figure 6 and Appendix B.1. Lowering a ghost match to ordered branches

The branch bodies are functions of the extended logical environment, so binding a
pattern never mutates a program variable. The tests below inspect a symbolic
scrutinee at each model. A failed test restricts all later branches.
-/

/-- The value of the scrutinee at a model, or an evaluation error. -/
abbrev Scrutinee (D : Decl) (W S : Type) := W → S → Option (Val D)

/-- A branch's logical environment, including the pattern substitution. -/
abbrev Scope (D : Decl) (W S : Type) := W → S → Bindings D

/-- A ghost branch parameterized by its local variables. -/
abbrev Arm (D : Decl) (W S : Type) := Pattern × (Scope D W S → Ghost W S)

variable {D : Decl} {W S : Type}

/-- Evaluate the scrutinee under a fixed valid logical function context. -/
@[expose] noncomputable def scrutinee {Ψ : Functions D} (h : Valid Ψ) (e : LExp D)
    (ρ : Scope D W S) (store : S → Bindings D) : Scrutinee D W S :=
  fun θ s => eval h (e (ρ θ s) (store s))

/-- A constructor key is available only at the declared ADT. -/
@[expose] def key (d : String) (r : Option (Val D)) : Option String :=
  match r.map Subtype.val with
  | some (.ctor a c _) => if a = d then some c else none
  | _ => none

/-- Every constructor pre-value underlying a genuine value has a declared signature. -/
theorem constructor_inv {v : V} {t : Ty} (hv : HasType D v t) {d c : String} {vs : List V}
    (eq : v = .ctor d c vs) :
    D.declared d ∧ ∃ ts, D.ctor c = some (ts, d) ∧ Args D vs ts := by
  induction hv using HasType.rec (motive_2 := fun _ _ _ => True) with
  | null | bool | nat | rat | str | listArgs => cases eq
  | ctor hd hc ha _ =>
    cases eq
    exact ⟨hd, _, hc, ha⟩
  | dyn _ ih => exact ih eq
  | nil | cons => trivial

/-- All constructor fields can be recovered at their original order and arity. -/
theorem fields {vs : List V} {ts : List Ty} (ha : Args D vs ts) :
    ∃ xs : List (Val D), vs = xs.map Subtype.val := by
  induction ha using Args.rec (motive_1 := fun _ _ _ => True) with
  | null | bool | nat | rat | str | listArgs | ctor | dyn => trivial
  | nil => exact ⟨[], rfl⟩
  | @cons v t vs ts hv _ _ ih =>
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨⟨v, .dyn hv⟩ :: xs, rfl⟩

/-- The datatype test used by the two branch rules and the Type abort is exact. -/
theorem key_correct {v : Val D} {d : String} :
    (key d (some v)).isSome = true ↔ HasType D v.val (.adt d) := by
  constructor
  · intro h
    cases he : v.val with
    | ctor a c vs =>
      simp [key, he] at h
      subst a
      obtain ⟨hd, ts, hc, ha⟩ := constructor_inv v.property he
      exact .ctor hd hc ha
    | _ => simp [key, he] at h
  · intro h
    unfold key
    rw [Option.map_some]
    generalize v.val = y at *
    cases h
    simp

/-- The branch input is well formed even when it came from an external valuation. -/
theorem key_fields {v : Val D} {d c : String} (h : key d (some v) = some c) :
    ∃ xs : List (Val D), v.val = .ctor d c (xs.map Subtype.val) := by
  have hv := (key_correct (v := v) (d := d)).mp (by rw [h]; rfl)
  generalize eq : v.val = a at hv
  cases hv with
  | ctor _ _ ha =>
    simp [key, eq] at h
    obtain ⟨xs, hx⟩ := fields ha
    exact ⟨xs, by rw [h, hx]⟩

/-- Extend local variables. The default is unobservable on a successful branch. -/
@[expose] noncomputable def opened (ρ : Scope D W S) (x : Scrutinee D W S)
    (pat : Pattern) : Scope D W S := fun θ s =>
  match x θ s with
  | some v =>
    match v.val with
    | .ctor _ _ fields =>
      match fields.mapM (checked D) with
      | some vs => pat.bind (ρ θ s) v vs
      | none => ρ θ s
    | _ => ρ θ s
  | none => ρ θ s

/-- Ordered symbolic tests implement the negative guards from every earlier branch. -/
@[expose] noncomputable def branches (ρ : Scope D W S) (x : Scrutinee D W S)
    (d : String) : List (Arm D W S) → Ghost W S
  | [] => .fail "NoMatch"
  | (pat, body) :: tail =>
    .branch (fun θ s => some ((key d (x θ s)).any (fun c => pat.accepts c)))
      (body (opened ρ x pat)) (branches ρ x d tail)

/-- The two outer checks and final fallback distinguish all three aborts in B.1. -/
@[expose] noncomputable def compile (ρ : Scope D W S) (x : Scrutinee D W S)
    (d : String) (bs : List (Arm D W S)) : Ghost W S :=
  .branch (fun θ s => some (x θ s).isSome)
    (.branch (fun θ s => some (key d (x θ s)).isSome) (branches ρ x d bs) (.fail "Type"))
    (.fail "ExprEval")

/-- The simple specification of the dispatched branch at one concrete model. -/
@[expose] noncomputable def chosen (ρ : Scope D W S) (x : Scrutinee D W S)
    (d : String) (bs : List (Arm D W S)) (θ : W) (s : S) : Ghost W S :=
  match x θ s with
  | none => .fail "ExprEval"
  | some v =>
    match key d (some v) with
    | none => .fail "Type"
    | some c =>
      match Data.select c bs with
      | none => .fail "NoMatch"
      | some (pat, body) => body (opened ρ x pat)

/-- Entering a branch retains this model and lifts every result to the whole match. -/
@[expose] def Enters (θ : W) (s : S) (p : Path W S) (g a : Ghost W S) : Prop :=
  ∃ u, u θ s ∧ ∀ {r : Resources S} {Λ M k v}, GExec r Λ M a u k v → GExec r Λ M g p k v

variable {θ : W} {s : S} {p : Path W S} {g a b : Ghost W S}

/-- Entering an already selected body needs no further restriction. -/
theorem Enters.self (h : p θ s) : Enters θ s p a a := ⟨p, h, fun r => r⟩

/-- A successful branch test adds precisely its path guard. -/
theorem Enters.left {t : Test W S}
    (k : Enters θ s (restrict p t (some true)) a g) :
    Enters θ s p (.branch t a b) g := by
  obtain ⟨v, h, lift⟩ := k
  exact ⟨v, h, fun r => .branch true (lift r)⟩

/-- The negative test on the unchosen pattern accumulates on the path. -/
theorem Enters.right {t : Test W S}
    (k : Enters θ s (restrict p t (some false)) b g) :
    Enters θ s p (.branch t a b) g := by
  obtain ⟨v, h, lift⟩ := k
  exact ⟨v, h, fun r => .branch false (lift r)⟩

variable {ρ : Scope D W S} {x : Scrutinee D W S} {d c : String} {bs : List (Arm D W S)}

/-- All the instantiations of a branch use the same field values as the logical match. -/
theorem open_fields {v : Val D} {vs : List (Val D)} {pat : Pattern} (scr : x θ s = some v)
    (fields : v.val = .ctor d c (vs.map Subtype.val)) :
    opened ρ x pat θ s = pat.bind (ρ θ s) v vs := by
  simp only [opened, scr, fields, checked_fields]

/-- The ordered test tree implements the least-index selection of B.1. -/
theorem first_branch (h : p θ s) (tag : key d (x θ s) = some c) :
    Enters θ s p (branches ρ x d bs)
      (match Data.select c bs with
       | none => .fail "NoMatch"
       | some (pat, body) => body (opened ρ x pat)) := by
  induction bs generalizing p with
  | nil => exact .self h
  | cons arm tail ih =>
    obtain ⟨pat, body⟩ := arm
    rw [branches]
    cases m : pat.accepts c with
    | true =>
      have sel : Data.select c ((pat, body) :: tail) = some (pat, body) := by
        simp [Data.select, m]
      rw [sel]
      exact .left (.self ⟨h, by simp [tag, m]⟩)
    | false =>
      have sel : Data.select c ((pat, body) :: tail) = Data.select c tail := by
        simp [Data.select, m]
      rw [sel]
      apply Enters.right
      apply ih
      exact ⟨h, by simp [tag, m]⟩

/-- Coverage includes both successful branch rules and all three failure rules. -/
theorem coverage (h : p θ s) :
    Enters θ s p (compile ρ x d bs) (chosen ρ x d bs θ s) := by
  unfold compile chosen
  cases scr : x θ s with
  | none => exact .right (.self ⟨h, by simp [scr]⟩)
  | some v =>
    apply Enters.left
    simp only
    cases tag : key d (some v) with
    | none =>
      apply Enters.right
      apply Enters.self
      exact ⟨⟨h, by simp [scr]⟩, by simp [scr, tag]⟩
    | some c =>
      apply Enters.left
      apply first_branch
      · exact ⟨⟨h, by simp [scr]⟩, by simp [scr, tag]⟩
      · rw [scr, tag]

variable {r : Resources S} {Λ : Lemmas W S} {M : Measure W}

/-- A failed dispatch creates a satisfiable abort even if the other branches succeed. -/
theorem abort (h : p θ s) {reason : String}
    (failure : chosen ρ x d bs θ s = .fail reason) :
    ∃ u, GExec r Λ M (compile ρ x d bs) p .abort u ∧ u θ s := by
  obtain ⟨u, k, lift⟩ := coverage (ρ := ρ) (x := x) (d := d) (bs := bs) h
  rw [failure] at lift
  exact ⟨u, lift .fail, k⟩

/-- Applying Theorem 4.2 to the actual selected branch preserves this same model. -/
theorem match_ox (valid : Below Λ M (numify (M θ))) (h : p θ s)
    (safe : GhostSafe r Λ M (compile ρ x d bs) p) :
    ∃ u v, u θ s ∧ GExec r Λ M (chosen ρ x d bs θ s) u .ok v ∧
      GExec r Λ M (compile ρ x d bs) p .ok v ∧ v θ s := by
  obtain ⟨u, k, lift⟩ := coverage (ρ := ρ) (x := x) (d := d) (bs := bs) h
  obtain ⟨v, run, m⟩ := ghost_ox valid k
    (fun _ exec => safe _ (lift exec))
  exact ⟨u, v, k, run, lift run, m⟩

end Papers.arxiv_2611_28916.Front.Data.Match
