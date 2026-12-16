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

public import Papers.arxiv_2611_28916.FrontVerify
public import Papers.arxiv_2611_28916.FrontDataLogic

public section

namespace Papers.arxiv_2611_28916.Front.Linear

open Enc Data

/-! ## Figures 5 and 6. Concrete, finite stores and the linear memory model -/

/-- Finite stores with leftmost binding taking priority. -/
abbrev Store (D : Decl) := List (String × Val D)

/-- A finite partial heap, with an upper bound on the allocated addresses. -/
structure Mem (D : Decl) where
  /-- The contents, if any, at each address. -/
  get : Nat → Option (Val D)
  finite : ∃ bound, ∀ n ≥ bound, get n = none

/-- §3.2. A store and a heap. -/
abbrev State (D : Decl) := Store D × Mem D

variable {D : Decl}

/-- Extensionality for finite heaps. -/
theorem Mem.ext {a b : Mem D} (h : ∀ n, a.get n = b.get n) : a = b := by
  cases a
  cases b
  exact congrArg (fun x => x) (by congr; exact funext h)

/-- Empty memory. -/
@[expose] def emptyMem (D : Decl) : Mem D :=
  ⟨fun _ => none, 0, fun _ _ => rfl⟩

/-- Point updates include deallocation. -/
@[expose] def Mem.set (m : Mem D) (k : Nat) (v : Option (Val D)) : Mem D where
  get n := if n = k then v else m.get n
  finite := by
    obtain ⟨b, bounded⟩ := m.finite
    refine ⟨max b (k+1), fun n hn => ?_⟩
    rw [ite_eq_right (by omega : n ≠ k)]
    exact bounded n (by omega)

/-- Empty outside a finite interval, except for the untouched old contents. -/
@[expose] def Mem.alloc (m : Mem D) (k size : Nat) : Mem D where
  get n := if k ≤ n ∧ n < k + size then some ⟨.null, .dyn .null⟩ else m.get n
  finite := by
    obtain ⟨b, bounded⟩ := m.finite
    refine ⟨max b (k+size), fun n hn => ?_⟩
    rw [ite_eq_right (by omega : ¬(k ≤ n ∧ n < k + size))]
    exact bounded n (by omega)

/-- A candidate allocation is fresh at each requested address. -/
@[expose] def Fresh (m : Mem D) (k size : Nat) : Prop :=
  ∀ n, k ≤ n → n < k + size → m.get n = none

/-- Disjoint partial map union. -/
@[expose] def Union (a b m : Mem D) : Prop :=
  ∀ i, (a.get i = none ∧ m.get i = b.get i) ∨ (b.get i = none ∧ m.get i = a.get i)

/-- The program store is shared. Only heaps are split in separating conjunction. -/
@[expose] def resources (D : Decl) : Resources (State D) where
  join a b m := a.1 = m.1 ∧ b.1 = m.1 ∧ Union a.2 b.2 m.2
  empty f := f.2 = emptyMem D
  intro s := ⟨(s.1, emptyMem D), rfl, rfl, rfl, fun _ => .inr ⟨rfl, rfl⟩⟩
  elim := by
    intro x f s j h
    apply Prod.ext j.1
    apply Mem.ext
    intro i
    rcases j.2.2 i with ⟨empty, eq⟩ | ⟨_, eq⟩
    · rw [empty, eq, h]; rfl
    · exact eq.symm

/-- Figure 5, program expressions with partial primitive operators. -/
inductive PExp (D : Decl) where
  | lit (v : Val D)
  | var (x : String)
  | un (op : Val D → Option (Val D)) (e : PExp D)
  | bin (op : Val D → Val D → Option (Val D)) (e f : PExp D)

/-- Strict, store-only evaluation. -/
@[expose] def PExp.eval (s : Store D) : PExp D → Option (Val D)
  | .lit v => some v
  | .var x => s.lookup x
  | .un op e => (e.eval s).bind op
  | .bin op e f => do op (← e.eval s) (← f.eval s)

/-- Standard partial natural-number division. -/
@[expose] def divide (a b : Val D) : Option (Val D) :=
  match a.val, b.val with
  | .nat x, .nat (n + 1) => some ⟨.nat (x / (n + 1)), .dyn .nat⟩
  | _, _ => none

/-- Store update shadows any older binding. -/
@[expose] def put (s : State D) (x : String) (v : Val D) : State D :=
  ((x, v) :: s.1, s.2)

/-- The single-string diagnostic vector of an evaluation or type error. -/
@[expose] def fault (s : State D) (reason : String) : State D :=
  put s "err" ⟨.list [.str reason], .dyn (.list (t := .dyn) trivial (by
    intro v hv
    rw [List.mem_singleton] at hv
    subst v
    exact .dyn .str))⟩

/-- The address is part of the missing-cell diagnostic. -/
@[expose] def missing (s : State D) (n : Nat) : State D :=
  put s "err" ⟨.list [.str "MissingCell", .nat n], .dyn (.list (t := .dyn) trivial (by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact .dyn .str
    · exact .dyn .nat))⟩

/-- Actual transitions always have one of these three results. -/
inductive Result (D : Decl) where
  | ok (s : State D)
  | err (s : State D)
  | miss (s : State D)

/-- Lift concrete results to the common outcome alphabet. -/
@[expose] def Result.Is (k : Outcome) (t : State D) : Result D → Prop
  | .ok s => k = .ok ∧ t = s
  | .err s => k = .err ∧ t = s
  | .miss s => k = .miss ∧ t = s

/-- Every concrete result determines an observable outcome. -/
theorem Result.exists (r : Result D) : ∃ k t, r.Is k t := by
  cases r <;> exact ⟨_, _, rfl, rfl⟩

/-- No result is an analysis failure. -/
theorem Result.real {k : Outcome} {t : State D} {r : Result D} (h : r.Is k t) :
    k ≠ .abort := by
  cases r <;> cases h <;> subst k <;> decide

/-- Lift a deterministic instruction to the relational interface. -/
@[expose] def atom (a : State D → Result D) : Primitive (State D) where
  step s k t := (a s).Is k t
  hidden _ := False
  real := Result.real
  progress s := (a s).exists

/-- Type and evaluation failures precede the heap operation. -/
@[expose] def location (s : State D) (e : PExp D) (action : Nat → Result D) : Result D :=
  match e.eval s.1 with
  | none => .err (fault s "ExprEval")
  | some v =>
    match v.val with
    | .nat n => action n
    | _ => .err (fault s "Type")

/-- §3.2. Distinguish value, type failure, absent address and evaluation failure. -/
@[expose] def lookup (x : String) (e : PExp D) (s : State D) : Result D :=
  location s e fun n =>
    match s.2.get n with
    | some v => .ok (put s x v)
    | none => .miss (missing s n)

/-- Assignment in Figure 5. -/
@[expose] def assign (x : String) (e : PExp D) (s : State D) : Result D :=
  match e.eval s.1 with
  | some v => .ok (put s x v)
  | none => .err (fault s "ExprEval")

/-- Deallocation removes a binding in the OX linear memory. -/
@[expose] def free (e : PExp D) (s : State D) : Result D :=
  location s e fun n =>
    match s.2.get n with
    | some _ => .ok (s.1, s.2.set n none)
    | none => .miss (missing s n)

/-- Mutation checks that its right hand side is defined. -/
@[expose] def mutate (e rhs : PExp D) (s : State D) : Result D :=
  location s e fun n =>
    match rhs.eval s.1 with
    | none => .err (fault s "ExprEval")
    | some v =>
      match s.2.get n with
      | none => .miss (missing s n)
      | some _ => .ok (s.1, s.2.set n (some v))

/-- Any fresh contiguous interval may be returned. -/
@[expose] def allocate (x : String) (e : PExp D) : Primitive (State D) where
  step s k t := ∃ base, (location s e fun size =>
      .ok (put (s.1, s.2.alloc base size) x ⟨.nat base, .dyn .nat⟩)).Is k t ∧
    ∀ size, (e.eval s.1).map Subtype.val = some (.nat size) → Fresh s.2 base size
  hidden _ := False
  real := by
    rintro _ _ _ ⟨_, h, _⟩
    exact Result.real h
  progress s := by
    obtain ⟨base, hb⟩ := s.2.finite
    obtain ⟨k, t, ht⟩ := (location s e fun size =>
      .ok (put (s.1, s.2.alloc base size) x ⟨.nat base, .dyn .nat⟩)).exists
    exact ⟨k, t, base, ht, fun _ _ n hn _ => hb n hn⟩

/-- Conditionals in Figure 5 expand into a defined Boolean test and an explicit fault. -/
@[expose] def cond {W : Type} (e : PExp D) (a b : Cmd W (State D)) : Cmd W (State D) :=
  let test := fun s : State D => match (e.eval s.1).map Subtype.val with
    | some (.bool v) => some v
    | _ => none
  .branch (fun s => (test s).isSome) (.branch (fun s => (test s).getD false) a b)
    (.prim (atom fun s => .err (fault s (if (e.eval s.1).isSome then "Type" else "ExprEval"))))

end Papers.arxiv_2611_28916.Front.Linear
