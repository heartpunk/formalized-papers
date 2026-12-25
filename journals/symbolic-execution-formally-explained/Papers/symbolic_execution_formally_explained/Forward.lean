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
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Calculate
public import Papers.symbolic_execution_formally_explained.FieldArrays
public import Papers.symbolic_execution_formally_explained.Generation

/-! # Section 4.1, p. 634. Online substitution with field arrays.
Each action receives only the current substitution and accumulated guards.
Allocation acts on whole observations, since the name alone has no residual.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Heap.Forward

/-- Read through an array of term-indexed writes, retaining both strict branches. -/
@[expose] def get (a : Arrays.ArrayExpr Nat Term Term) (i : Term) : Term :=
  match a with
  | .var f => .read i f
  | .write old j v => .ite (.eq i j) v (get old i)

/-- Array substitution for one action. Both operands are pre-state expressions. -/
@[expose] def field (h : Location) (e : Term) (g : Nat) : Arrays.ArrayExpr Nat Term Term :=
  match h with
  | .var _ => .var g
  | .field j f => if g = f then .write (.var g) j e else .var g

/-- Process all expression forms, including nested reads and primitive arguments. -/
@[expose] def applyWrite (h : Location) (e : Term) : Term → Term
  | .nil => .nil
  | .bool b => .bool b
  | .var y => match h with
    | .var x => if y = x then e else .var y
    | .field _ _ => .var y
  | .read a g => get (field h e g) (applyWrite h e a)
  | .app p args => .app p fun i => applyWrite h e (args i)
  | .eq a b => .eq (applyWrite h e a) (applyWrite h e b)
  | .neg a => .neg (applyWrite h e a)
  | .conj a b => .conj (applyWrite h e a) (applyWrite h e b)
  | .ite g a b => .ite (applyWrite h e g) (applyWrite h e a) (applyWrite h e b)

theorem write_eq (h : Location) (e t : Term) : applyWrite h e t = t.subst h e := by
  induction t with
  | read a g ih =>
    cases h with
    | var => simp only [applyWrite, ih, Term.subst, field, get]
    | field j f => by_cases hg : g = f <;> simp [applyWrite, ih, Term.subst, field, hg, get]
  | var => cases h <;> rfl
  | app p args ih => simp only [applyWrite, Term.subst, funext ih]
  | _ => simp_all only [applyWrite, Term.subst]

/-- Substitution on observations and a stack of already translated path tests. -/
structure Prefix where
  /-- Partial precisely because the printed fresh-name elimination is partial. -/
  subst : Term → Option Term
  /-- Newest guard first. -/
  guards : List Term

/-- A single left-to-right step. An allocation initializes every observed field
through NewSub.here, as in select_created. No object identity is selected. -/
@[expose] def push (m : Policy) (p : Prefix) : Action → Option Prefix
  | .test b => (p.subst b).map fun t => ⟨p.subst, t :: p.guards⟩
  | .assign h e =>
    (p.subst (.conj h.term.delta e.delta)).map fun t =>
      ⟨fun r => p.subst (applyWrite h e r), t :: p.guards⟩
  | .alloc x _ => some ⟨fun r => (substituteNew m x r).bind p.subst, p.guards⟩

/-- Close the accumulated guards in the association order of Definition 4.2. -/
@[expose] def close (gs : List Term) (t : Term) : Term := gs.foldl Term.conj t

/-- Streaming consumer. Only the guard stack remains to be joined at the end. -/
@[expose] def scan (m : Policy) (p : Prefix) : List Action → Option Term
  | [] => some (close p.guards (.bool true))
  | a :: rest => (push m p a).bind fun q => scan m q rest

/-- Process an arbitrary trace from the identity substitution. -/
@[expose] def run (m : Policy) (ρ : List Action) : Option Term :=
  scan m ⟨some, []⟩ ρ

private def join (a b : Option Term) : Option Term :=
  a.bind fun u => b.map (.conj u)

private theorem alloc_join (m : Policy) (x : Nat) (a b : Term) :
    substituteNew m x (.conj a b) = join (substituteNew m x a) (substituteNew m x b) := by
  have graph (r : Term) : substituteNew m x (.conj a b) = some r ↔
      join (substituteNew m x a) (substituteNew m x b) = some r := by
    simp only [join, Option.bind_eq_some_iff, Option.map_eq_some_iff, substituteNew_iff]
    constructor
    · intro h
      cases h with
      | conj i j => exact ⟨_, i, _, j, rfl⟩
    · rintro ⟨_, i, _, j, rfl⟩
      exact .conj i j
  exact Option.ext graph

private structure Law (σ : Term → Option Term) : Prop where
  unit : σ (.bool true) = some (.bool true)
  both : ∀ a b, σ (.conj a b) = join (σ a) (σ b)

private theorem extend {σ : Term → Option Term} (l : Law σ) (m : Policy) (x : Nat) :
    Law (fun r => (substituteNew m x r).bind σ) := by
  constructor
  · rw [substituteNew_iff.mpr (NewSub.bool true), Option.bind_some, l.unit]
  · intro a b
    rw [alloc_join]
    cases substituteNew m x a <;> cases substituteNew m x b <;>
      simp only [join, Option.bind_none, Option.map_none, Option.map_some,
        Option.bind_some, l.both]
    rename_i v
    cases σ v <;> rfl

private theorem append_guard {σ : Term → Option Term} (l : Law σ)
    (f : Term → Term) (gs : List Term) (b : Term) (r : Option Term) :
    (σ b).bind (fun t => (r.bind fun a => σ (f a)).map (close (t :: gs))) =
      ((r.map fun u => Term.conj (f u) b).bind σ).map (close gs) := by
  cases r with
  | none => cases σ b <;> rfl
  | some v =>
    simp only [Option.map_some, Option.bind_some, l.both, join]
    cases σ b <;> cases σ (f v) <;> rfl

private theorem invariant (m : Policy) (ρ : List Action) (p : Prefix) (l : Law p.subst) :
    scan m p ρ = ((calculate m ρ).bind p.subst).map (close p.guards) := by
  induction ρ generalizing p with
  | nil => simp only [scan, calculate, Option.bind_some, l.unit, Option.map_some]
  | cons a rest ih =>
    cases a with
    | alloc x c =>
      simp only [scan, push, Option.bind_some, calculate, Option.bind_assoc]
      exact ih _ (extend l m x)
    | test b =>
      rw [scan, push, calculate, ← append_guard l (fun t => t)]
      cases h : p.subst b with
      | none => rfl
      | some t => exact ih ⟨_, t :: p.guards⟩ l
    | assign h e =>
      have w : Law (fun r => p.subst (applyWrite h e r)) := by
        constructor
        · exact l.unit
        · intro a b
          exact l.both _ _
      simp only [scan, push, calculate, ← write_eq]
      rw [← append_guard l (applyWrite h e)]
      cases p.subst (.conj h.term.delta e.delta) with
      | none => rfl
      | some t => exact ih ⟨_, t :: p.guards⟩ w

/-- Syntactic agreement includes failure, for both printed and checked substitutions. -/
theorem exact_path (m : Policy) (ρ : List Action) : run m ρ = calculate m ρ := by
  unfold run
  rw [invariant m ρ _ ⟨rfl, fun _ _ => rfl⟩]
  cases calculate m ρ <;> rfl

/-- A successful online checked run decides the execution criterion. -/
theorem checked {s : State} {ρ : List Action} {r : Term} (hs : Consistent s)
    (typing : Sorted s ρ) (h : run .checked ρ = some r) :
    (∃ s', Star Step (s, ρ) (s', [])) ↔ Holds s r :=
  calculated_checked hs typing ((exact_path _ _).symm.trans h)

private theorem args_free {x : Nat} {n : Nat} {a : Fin n → Term} :
    x ∉ (List.ofFn fun i => (a i).names).flatten ↔ ∀ i, x ∉ (a i).names := by
  simp [List.mem_flatten, List.mem_ofFn]

private theorem all_free {x : Nat} {n : Nat} (a : Fin n → Term)
    (h : ∀ i, x ∉ (a i).names) : x ∉ (Term.allArgs a).names := by
  induction n with
  | zero => simp [Term.allArgs, Term.names]
  | succ n ih =>
    simp only [Term.allArgs, Term.names, List.mem_append, not_or]
    exact ⟨h 0, ih _ fun i => h i.succ⟩

private theorem delta_free {x : Nat} (a : Term) (h : x ∉ a.names) :
    x ∉ a.delta.names := by
  induction a with
  | app p args ih =>
    rw [Term.delta]
    exact all_free _ fun i => ih i (args_free.mp h i)
  | _ => simp_all [Term.names, Term.delta]

private theorem sub_free {x : Nat} {e : Term} {h : Location}
    (hh : x ∉ h.term.names) (he : x ∉ e.names) (t : Term) (ht : x ∉ t.names) :
    x ∉ (t.subst h e).names := by
  induction t with
  | app p args ih =>
    rw [Term.subst, Term.names]
    exact args_free.mpr fun i => ih i (args_free.mp ht i)
  | var y =>
    cases h with
    | var z => by_cases e : y = z <;> simp [Term.subst, e, he, ht]
    | field => exact ht
  | read a g ih =>
    cases h with
    | var => exact ih ht
    | field j f =>
      have hj : x ∉ j.names := hh
      have ha := ih ht
      by_cases eq : g = f <;> simp [Term.subst, eq, Term.names, hj, ha, he]
  | _ => simp_all [Term.names, Term.subst]

theorem new_free {m : Policy} {x y : Nat} {t r : Term} (d : NewSub m y t r)
    (h : x = y ∨ x ∉ t.names) : x ∉ r.names := by
  induction d with
  | app p a ih =>
    rw [Term.names]
    exact args_free.mpr fun i => ih i (h.imp_right fun ht => args_free.mp ht i)
  | left _ ih | right _ ih =>
    cases m <;> rcases h with rfl | h <;> simp_all [Term.names, Policy.different]
  | var ne =>
    rcases h with rfl | h
    · simp [Term.names, Ne.symm ne]
    · exact h
  | _ => rcases h with rfl | h <;> simp_all [Term.names]

/-- No earlier use of the allocation name. In particular the create rule's
reserved-name check gives this premise even if the continuation uses x. -/
theorem eliminated (m : Policy) (pre rest : List Action) (x c : Nat) {r : Term}
    (fresh : x ∉ pre.flatMap Action.names)
    (h : run m (pre ++ .alloc x c :: rest) = some r) : x ∉ r.names := by
  rw [exact_path, calculate_iff] at h
  induction pre generalizing r with
  | nil =>
    cases h with
    | alloc _ _ d => exact new_free d (.inl rfl)
  | cons a pre ih =>
    rw [List.flatMap_cons, List.mem_append, not_or] at fresh
    rw [List.cons_append] at h
    cases h with
    | test _ tail => exact not_or.mpr ⟨ih fresh.2 tail, fresh.1⟩ ∘ List.mem_append.mp
    | alloc _ tail d => exact new_free d (.inr (ih fresh.2 tail))
    | assign loc e tail =>
      have both := not_or.mp (fresh.1 ∘ List.mem_append.mpr)
      simp only [Term.names, List.mem_append, not_or]
      exact ⟨sub_free both.1 both.2 _ (ih fresh.2 tail),
        delta_free _ both.1, delta_free _ both.2⟩

private def FreshTrace (ρ : List Action) : Prop :=
  ∀ x c, Action.alloc x c ∈ ρ →
    ∃ pre rest, ρ = pre ++ .alloc x c :: rest ∧ x ∉ pre.flatMap Action.names

private theorem keep {ρ : List Action} (h : FreshTrace ρ) (more : List Action)
    (ok : ∀ x c, Action.alloc x c ∈ more → ∃ rest,
      more = .alloc x c :: rest ∧ x ∉ ρ.flatMap Action.names) :
    FreshTrace (ρ ++ more) := by
  intro x c mem
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨pre, rest, rfl, fresh⟩ := h _ _ old
    exact ⟨pre, rest ++ more, by simp, fresh⟩
  · obtain ⟨rest, rfl, fresh⟩ := ok x c new
    exact ⟨ρ, rest, rfl, fresh⟩

private theorem calls (e : Term) (ys : List Nat) (args : List Term) (x c : Nat) :
    Action.alloc x c ∉ callActions e ys args := by
  induction ys generalizing args with
  | nil => simp [callActions]
  | cons y ys ih =>
    cases args with
    | nil => simp [callActions]
    | cons a args => simpa [callActions] using ih args

private theorem preserve {D : Nat → Option Method} {p q : Code × List Action}
    (step : Generate D p q) (h : FreshTrace p.2) : FreshTrace q.2 := by
  cases step with
  | create fresh =>
    apply keep h
    · intro x c hx
      simp at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, rfl, fun mem => fresh (by simp [reserved, mem])⟩
  | call =>
    apply keep h
    · intro x c hx
      exact (calls _ _ _ x c hx).elim
  | _ => apply keep h <;> simp

/-- Every allocation emitted by a complete unfolding disappears from the
result, including those inside loops, nested calls and field destinations. -/
theorem generated {D : Nat → Option Method} {code : Code} {ρ : List Action}
    {m : Policy} {r : Term} (gen : Emits D ρ (code, [])) (h : run m ρ = some r)
    (x c : Nat) (mem : Action.alloc x c ∈ ρ) : x ∉ r.names := by
  have go {p : Code × List Action} (g : Emits D ρ p) (hp : FreshTrace p.2) :
      FreshTrace ρ := by
    induction g with
    | done => exact hp
    | step s _ ih => exact ih (preserve s hp)
  obtain ⟨pre, rest, eq, fresh⟩ := go gen (by simp [FreshTrace]) x c mem
  rw [eq] at h
  exact eliminated m pre rest x c fresh h

end Papers.symbolic_execution_formally_explained.Heap.Forward
