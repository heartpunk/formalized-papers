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

public import Papers.arxiv_2611_28916.FrontLinear

public section

namespace Papers.arxiv_2611_28916.Front.Linear

open Enc Data

/-! ## Appendix A.1. Assertion denotations at a valid logical context -/

/-- The two sorts of variable are separate, even when the strings agree. -/
inductive Assertion (D : Decl) where
  | emp
  | top
  | pure (e : LExp D)
  | cell (a v : LExp D)
  | pred (name : String) (args : List (LExp D))
  | star (a b : Assertion D)
  | either (a b : Assertion D)
  | imp (a b : Assertion D)
  | existsVal (x : String) (body : Assertion D)

/-- A predicate is independent of the caller's program store. -/
abbrev Predicates (D : Decl) := String → List (Val D) → Mem D → Prop

/-- Predicate declarations with parameters and bodies. -/
abbrev Definitions (D : Decl) := String → Option (List String × Assertion D)

variable {D : Decl} {Ψ : Functions D}

/-- The concrete store as a partial lookup function. -/
@[expose] def asStore (s : Store D) : Bindings D := fun k => s.lookup k

/-- One cell with the specified address and value. -/
@[expose] def single (n : Nat) (v : Val D) : Mem D := (emptyMem D).set n (some v)

/-- Semantics of assertions relative to a predicate interpretation. -/
@[expose] noncomputable def Holds (ok : Data.Valid Ψ) (π : Predicates D) :
    Assertion D → Path (Bindings D) (State D)
  | .emp, _, s => s.2 = emptyMem D
  | .top, _, _ => True
  | .pure e, θ, s => eval ok (e θ (asStore s.1)) = some (boolean true) ∧ s.2 = emptyMem D
  | .cell a v, θ, s =>
    ∃ n w, (eval ok (a θ (asStore s.1))).map Subtype.val = some (.nat n) ∧
      eval ok (v θ (asStore s.1)) = some w ∧ s.2 = single n w
  | .pred name args, θ, s =>
    ∃ vs, args.mapM (fun e => eval ok (e θ (asStore s.1))) = some vs ∧ π name vs s.2
  | .star a b, θ, s =>
    ∃ m n, Union m n s.2 ∧ Holds ok π a θ (s.1, m) ∧ Holds ok π b θ (s.1, n)
  | .either a b, θ, s => Holds ok π a θ s ∨ Holds ok π b θ s
  | .imp a b, θ, s => Holds ok π a θ s → Holds ok π b θ s
  | .existsVal x a, θ, s => ∃ v, Holds ok π a (update θ [x] [v]) s

/-- User definitions must satisfy their unfolding equations. Bodies are instantiated in
a fresh scope with only the predicate parameters and no program variables. -/
@[expose] def Interprets (ok : Data.Valid Ψ) (defs : Definitions D) (π : Predicates D) : Prop :=
  ∀ name vs m, π name vs m ↔ ∃ xs a, defs name = some (xs, a) ∧
    xs.Nodup ∧ xs.length = vs.length ∧ Holds ok π a (update empty xs vs) ([], m)

/-- A predicate application can be folded or unfolded with the same concrete memory. -/
theorem predicate_iff {ok : Data.Valid Ψ} {defs : Definitions D} {π : Predicates D}
    (wf : Interprets ok defs π) (name : String) (args : List (LExp D))
    (θ : Bindings D) (s : State D) :
    Holds ok π (.pred name args) θ s ↔
      ∃ vs xs a, args.mapM (fun e => eval ok (e θ (asStore s.1))) = some vs ∧
        defs name = some (xs, a) ∧ xs.Nodup ∧ xs.length = vs.length ∧
        Holds ok π a (update empty xs vs) ([], s.2) := by
  rw [Holds]
  constructor
  · rintro ⟨vs, ev, h⟩
    obtain ⟨xs, a, d, rest⟩ := (wf _ _ _).mp h
    exact ⟨vs, xs, a, ev, d, rest⟩
  · rintro ⟨vs, xs, a, ev, rest⟩
    exact ⟨vs, ev, (wf _ _ _).mpr ⟨xs, a, rest⟩⟩

/-- On this instance the abstract production operation realizes separating conjunction. -/
theorem star_iff (ok : Data.Valid Ψ) (π : Predicates D) (a b : Assertion D)
    (θ : Bindings D) (s : State D) :
    Holds ok π (.star a b) θ s ↔
      produce (resources D) (Holds ok π b) (Holds ok π a) θ s := by
  rw [Holds]
  constructor
  · rintro ⟨m, n, j, ha, hb⟩
    exact ⟨(s.1, m), (s.1, n), ⟨rfl, rfl, j⟩, ha, hb⟩
  · rintro ⟨⟨sa, m⟩, ⟨sb, n⟩, ⟨rfl, rfl, j⟩, ha, hb⟩
    exact ⟨m, n, j, ha, hb⟩

/-- §4.1. Local variables distinct from parameters are initialized to null. -/
@[expose] def entry (params locals : List String) (vs : List (Val D)) : Store D :=
  params.zip vs ++ (locals.filter (fun x => x ∉ params)).map
    (fun x => (x, ⟨.null, .dyn .null⟩))

/-- Successful function entry installs actual arguments in front of the initialized locals.
The `args` interpretation is instantiated once at the caller's symbolic state. -/
@[expose] def site {W : Type} (f : Spec W (State D)) (params locals : List String)
    (vs : Store D → List (Val D)) (args : W → State D → W) (x : String)
    (ret : Store D → Val D) : Site W (State D) where
  spec := f
  enter s := (entry params locals (vs s.1), s.2)
  args := args
  leave s k t :=
    match k with
    | .ok => put (s.1, t.2) x (ret t.1)
    | _ => (("err", (t.1.lookup "err").getD ⟨.null, .dyn .null⟩) :: s.1, t.2)

/-- Displayed successful call rule of §4.1, including transfer of the resulting heap. -/
theorem call_ok {W : Type} {γ : Impl W (State D)} {f : Spec W (State D)} {n : Nat}
    {c : Cmd W (State D)} {params locals : List String} {s t : State D}
    {vs : Store D → List (Val D)} {args : W → State D → W} {x : String}
    {ret : Store D → Val D} (found : γ f.name = some c)
    (body : Run γ (some n) (entry params locals (vs s.1), s.2) c .ok t) :
    Run γ (some (n+1)) s (.call (site f params locals vs args x ret)) .ok
      (put (s.1, t.2) x (ret t.1)) :=
  .call (.bounded n) found body

/-- The displayed call rule specialized to source expressions. The fallback values
in the total entry and exit functions are unreachable under the two evaluation premises. -/
theorem call_evaluated {W : Type} {γ : Impl W (State D)} {f : Spec W (State D)} {n : Nat}
    {c : Cmd W (State D)} {params locals : List String} {s t : State D}
    {es : List (PExp D)} {vs : List (Val D)} {args : W → State D → W} {x : String}
    {ret : PExp D} {v : Val D} (found : γ f.name = some c)
    (actual : es.mapM (PExp.eval s.1) = some vs)
    (body : Run γ (some n) (entry params locals vs, s.2) c .ok t)
    (returned : ret.eval t.1 = some v) :
    Run γ (some (n+1)) s
      (.call (site f params locals (fun u => (es.mapM (PExp.eval u)).getD []) args x
        (fun u => (ret.eval u).getD ⟨.null, .dyn .null⟩))) .ok (put (s.1, t.2) x v) := by
  have h := call_ok (s := s) (f := f) (t := t) (args := args) (x := x)
    (params := params) (locals := locals) (vs := fun u => (es.mapM (PExp.eval u)).getD [])
    (ret := fun u => (ret.eval u).getD ⟨.null, .dyn .null⟩) found
    (by rw [actual]; exact body)
  rwa [returned] at h

end Papers.arxiv_2611_28916.Front.Linear
