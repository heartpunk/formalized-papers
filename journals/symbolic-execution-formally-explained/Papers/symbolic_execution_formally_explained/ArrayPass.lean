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

public import Papers.symbolic_execution_formally_explained.Forward
public import Papers.symbolic_execution_formally_explained.FieldAllocation

/-! # The explicit §4.1 field-array pass, p. 634

Use the consecutive allocation and copy emitted by Generate.create. Reads
at the very variable just written select that value directly. This syntactic
choice matters to the partial domain of the final fresh-name substitution.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Heap.ArrayPass

/-- Each field denotes an entire array, with both indices and cells symbolic. -/
abbrev Arr := Arrays.ArrayExpr Nat Term Term

/-- Syntactically identical variable indices need no conditional. -/
@[expose] def same : Term → Term → Bool
  | .var i, .var j => i == j
  | _, _ => false

/-- There is no unique-name assumption on distinct indices. -/
@[expose] def read (j : Term) : Arr → Term
  | .var g => .read j g
  | .write old i v => if same i j then v else .ite (.eq i j) v (read j old)

/-- The substitution, conjunction of old-state obligations and pending binders. -/
structure Env where
  /-- Symbolic locals. -/
  vars : Nat → Term
  /-- Current expression of every field array. -/
  arrays : Nat → Arr
  /-- Path tests translated at their point of use. -/
  pc : Term
  /-- Newest allocation first. -/
  temps : List Nat

/-- No assumptions on the initial heap or aliasing. -/
abbrev start : Env := ⟨.var, .var, .bool true, []⟩

/-- The translation A on general expressions. -/
@[expose] def translate (s : Env) : Term → Term
  | .nil => .nil
  | .bool b => .bool b
  | .var x => s.vars x
  | .read a f => read (translate s a) (s.arrays f)
  | .app p args => .app p fun i => translate s (args i)
  | .neg b => .neg (translate s b)
  | .eq a b => .eq (translate s a) (translate s b)
  | .conj a b => .conj (translate s a) (translate s b)
  | .ite g a b => .ite (translate s g) (translate s a) (translate s b)

/-- Write to a variable or one array, evaluating all operands before the update. -/
@[expose] def assign (s : Env) (h : Location) (e : Term) : Env :=
  let t := { s with pc := .conj s.pc (translate s (.conj h.term.delta e.delta)) }
  match h with
  | .var x => { t with vars := fun y => if y = x then translate s e else s.vars y }
  | .field a f => { t with arrays := fun g =>
      if g = f then (s.arrays g).write (translate s a) (translate s e) else s.arrays g }

/-- Internal nil initializations do not introduce receiver tests on the fresh name. -/
@[expose] def initArrays (x : Nat) (fs : List Nat) (s : Env) : Env :=
  let init (g : Nat) (a : Arr) (f : Nat) := if g = f then a.write (.var x) .nil else a
  { s with arrays := fun g => fs.foldl (init g) (s.arrays g) }

/-- Bind the new name without selecting a concrete object. -/
abbrev bindName (s : Env) (x : Nat) : Env :=
  { s with vars := fun y => if y = x then .var x else s.vars y, temps := x :: s.temps }

/-- Copy to the destination first, then initialize the declared fields. -/
abbrev create (s : Env) (x : Nat) (fs : List Nat) (h : Location) : Env :=
  initArrays x fs (assign (bindName s x) h (.var x))

/-- For unpaired allocations initialize immediately. The paired case is the
actual two-action output of the source creation rule. -/
@[expose] def process (decl : Nat → List Nat) (s : Env) : List Action → Env
  | [] => s
  | .test b :: rest => process decl { s with pc := .conj s.pc (translate s b) } rest
  | .assign h e :: rest => process decl (assign s h e) rest
  | .alloc x c :: .assign h (.var y) :: rest =>
    let t := if y = x then create s x (decl c) h
      else assign (initArrays x (decl c) (bindName s x)) h (.var y)
    process decl t rest
  | .alloc x c :: rest => process decl (initArrays x (decl c) (bindName s x)) rest

/-- Remove fresh names from the accumulated condition, failing outside the
domain of p. 630. Neither policy silently normalizes strict conditionals. -/
@[expose] def erase (m : Policy) (p : Term) : List Nat → Option Term
  | [] => some p
  | x :: xs => (substituteNew m x p).bind fun q => erase m q xs

/-- One traversal of the emitted actions, followed by residual substitution. -/
@[expose] def run (m : Policy) (decl : Nat → List Nat) (ρ : List Action) : Option Term :=
  let s := process decl start ρ
  erase m s.pc s.temps

private theorem call_chunk (decl : Nat → List Nat) (ys : List Nat) (args : List Term)
    (s : Env) (tail : List Action) :
    let chunk := List.zipWith (fun y a => Action.assign (.var y) a) ys args
    process decl s (chunk ++ tail) = process decl (process decl s chunk) tail := by
  induction ys generalizing args s with
  | nil => rfl
  | cons y ys ih =>
    cases args with
    | nil => rfl
    | cons a args => exact ih args (assign s (.var y) a)

/-- A generation step emits an indivisible chunk. In particular, the copy
after allocation cannot be mistaken for the start of another chunk. -/
private theorem chunk {D : Nat → Option Method} {p q : Code × List Action}
    (step : Generate D p q) (decl : Nat → List Nat) :
    ∃ more, q.2 = p.2 ++ more ∧ ∀ s tail,
      process decl s (more ++ tail) = process decl (process decl s more) tail := by
  cases step with
  | call =>
    refine ⟨_, rfl, ?_⟩
    intro s tail
    simp only [callActions, List.cons_append, process]
    exact call_chunk _ _ _ _ _
  | _ => exact ⟨_, rfl, fun _ _ => rfl⟩

/-- At every reachable program boundary the current environment suffices to
resume on any future actions. This avoids rescanning the prefix. Arbitrary
cuts between an allocation and its copy would not justify this equation. -/
theorem resume {D : Nat → Option Method} {code rest : Code} {ρ : List Action}
    (gen : Star (Generate D) (code, []) (rest, ρ)) (decl : Nat → List Nat)
    (s : Env) (tail : List Action) :
    process decl s (ρ ++ tail) = process decl (process decl s ρ) tail := by
  suffices ∀ q, Star (Generate D) (code, []) q → ∀ t,
      process decl s (q.2 ++ t) = process decl (process decl s q.2) t from
    this _ gen tail
  intro q steps
  induction steps with
  | refl => intro t; rfl
  | tail _ step ih =>
    intro t
    obtain ⟨more, eq, ok⟩ := chunk step decl
    rw [eq, List.append_assoc, ih, ih more, ok]

private theorem initialized (a : Arr) (x g : Nat) (fs : List Nat) (mem : g ∈ fs) :
    read (.var x) (fs.foldl (fun b f => if g = f then b.write (.var x) .nil else b) a) =
      .nil := by
  have go (bs : List Nat) (b : Arr) (h : g ∈ bs ∨ read (.var x) b = .nil) :
      read (.var x) (bs.foldl (fun c f => if g = f then c.write (.var x) .nil else c) b) =
        .nil := by
    induction bs generalizing b with
    | nil => exact h.resolve_left (by simp)
    | cons f bs ih =>
      rw [List.foldl_cons]
      apply ih
      by_cases he : g = f
      · exact .inr (by simp [he, read, same])
      · simpa [he] using h
  exact go fs a (.inl mem)

/-- The displayed f[x] clause on p. 634 holds after *any* prior writes,
for both kinds of destination and every declared field, duplicates included. -/
theorem create_read (s : Env) (x g : Nat) (fs : List Nat) (h : Location) (mem : g ∈ fs) :
    translate (create s x fs h) (.read (.var x) g) = .nil := by
  have hx : (create s x fs h).vars x = .var x := by
    cases h <;> simp [create, initArrays, assign, translate, bindName]
  rw [translate, translate, hx]
  exact initialized _ x g fs mem

/-- Embedding of the earlier variable-indexed field arrays. -/
@[expose] def embed : FieldExpr → Arr
  | .var g => .var g
  | .write a i v =>
    .write (embed a) (.var i) (match v with | none => .nil | some x => .var x)

theorem read_embed (j : Nat) (a : FieldExpr) : read (.var j) (embed a) = selectField j a := by
  induction a with
  | var => rfl
  | write old i v ih => cases v <;> simp [embed, read, selectField, same, ih]

private theorem init_embed (x g : Nat) (fs : List Nat) (a : FieldExpr) :
    fs.foldl (fun b f => if g = f then b.write (.var x) .nil else b) (embed a) =
      embed (initFields x g fs a) := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih =>
    by_cases e : g = f
    · simpa [initFields, e, embed] using ih (a.write x none)
    · simpa [initFields, e] using ih a

/-- The actual streamed update is the earlier construction for every field,
including the field assigned to and repeated declarations. -/
theorem arrays_eq (decl : Nat → List Nat) (x c y f g : Nat) :
    (process decl start [.alloc x c, .assign (.field (.var y) f) (.var x)]).arrays g =
      embed (createField y f x (decl c) g) := by
  rw [process, ite_eq_left rfl, process]
  unfold createField
  rw [← init_embed]
  by_cases eq : y = x <;> by_cases fg : g = f <;>
    simp [create, initArrays, assign, translate, eq, fg, embed]

theorem fresh_read_eq (decl : Nat → List Nat) (x c y f g : Nat) (hg : g ∈ decl c)
    (m : Policy) (r : Term) :
    translate (process decl start [.alloc x c, .assign (.field (.var y) f) (.var x)])
      (.read (.var x) g) = r ↔ NewSub m x (.read (.var x) g) r := by
  rw [translate, translate, arrays_eq, ← select_created x y f g (decl c) hg, ← read_embed]
  have hx : (process decl start [.alloc x c, .assign (.field (.var y) f) (.var x)]).vars x =
      .var x := by simp [process, create, initArrays, assign, bindName]
  rw [hx]

private theorem erased (m : Policy) (xs : List Nat) (p r : Term)
    (h : erase m p xs = some r) (x : Nat) (mem : x ∈ xs ∨ x ∉ p.names) : x ∉ r.names := by
  induction xs generalizing p with
  | nil =>
    cases h
    exact mem.resolve_left (by simp)
  | cons y ys ih =>
    rw [erase, Option.bind_eq_some_iff] at h
    obtain ⟨q, sub, ok⟩ := h
    apply ih q ok
    rcases mem with head | old
    · rcases List.mem_cons.mp head with same | tail
      · exact .inr (Forward.new_free (substituteNew_iff.mp sub) (.inl same))
      · exact .inl tail
    · exact .inr (Forward.new_free (substituteNew_iff.mp sub) (.inr old))

private theorem temps_assign (s : Env) (h : Location) (e : Term) :
    (assign s h e).temps = s.temps := by cases h <;> rfl

private theorem tracks (decl : Nat → List Nat) (s : Env) (ρ : List Action) (x : Nat) :
    x ∈ (process decl s ρ).temps ↔ x ∈ s.temps ∨ ∃ c, Action.alloc x c ∈ ρ := by
  fun_induction process <;>
    simp_all [temps_assign, initArrays, exists_or, or_assoc, or_left_comm]
  case case4 =>
    rename_i s y c h z rest t ih
    unfold t
    split <;> simp [create, initArrays, temps_assign, bindName, or_assoc]

/-- Every allocated name disappears, regardless of the class table and number
of intervening writes. Failed eliminations remain explicit. -/
theorem eliminated (m : Policy) (decl : Nat → List Nat) (ρ : List Action) (r : Term)
    (h : run m decl ρ = some r) (x c : Nat) (mem : Action.alloc x c ∈ ρ) : x ∉ r.names :=
  erased m (process decl start ρ).temps _ r h x
    (.inl ((tracks decl start ρ x).mpr (.inr ⟨c, mem⟩)))

/-- A class with field 0 holds a reference to a new object of class 1 with
field 1. The two-step copy from Generate.create puts x directly in array 0. -/
abbrev fields (c : Nat) : List Nat := [c]

/-- Create into y.f and take the non-nil branch. -/
abbrev exampleTrace : List Action :=
  [.alloc 4 1, .assign (.field (.var 3) 0) (.var 4), .test FieldAllocation.fieldTest]

theorem separation (m : Policy) :
    Emits (fun _ => none) exampleTrace
      (.create (.field (.var 3) 0) 1
        (.branch (.eq (.read (.var 3) 0) .nil) .done .done .done), []) ∧
    Finishes FieldAllocation.start exampleTrace ∧
    (∃ p, run m fields exampleTrace = some p ∧ Holds FieldAllocation.start p) ∧
    Forward.run m exampleTrace = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine .step (.create (x := 4) ?_) (.step .no .done)
    simp [reserved, Code.names, Location.term, Term.names]
  · refine .cons (.alloc 4 1 0 (by decide))
      (.cons (.assign (.field (o := (0, 0)) rfl rfl)) (.cons (.test ?_) (.done _)))
    simp [Holds, FieldAllocation.fieldTest, Term.eval, State.alloc, State.setField,
      State.read, FieldAllocation.start, Value.asBool]
  · let g := Term.conj (.bool true)
      (.conj (.conj (.neg (.eq (.var 3) .nil)) (.bool true)) (.bool true))
    have old : NewSub m 4 g g :=
      .conj (.bool _) (.conj (.conj (.neg (.eq (.var (by decide)) .nil)) (.bool _)) (.bool _))
    have proof := NewSub.conj old (.neg (.left .nil))
    refine ⟨.conj g (.neg (m.different .nil)), ?_, ?_⟩
    · change ((substituteNew m 4 (.conj g (.neg (.eq (.var 4) .nil)))).bind
        fun q => erase m q []) = _
      rw [substituteNew_iff.mpr proof, Option.bind_some, erase]
    · cases m <;> simp [g, Policy.different, Holds, Term.eval, FieldAllocation.start,
        Value.asBool]
  · rw [Forward.exact_path, calculate_none]
    intro h
    obtain ⟨p, hp, normal⟩ := (alloc_path_iff m _ 4 1).mp h
    cases hp with
    | assign _ _ tail =>
      cases tail with
      | test _ last =>
        cases last
        simp [FieldAllocation.fieldTest, Term.subst, Normal] at normal

/-- Initializing field 0 on the newly allocated object does not fix the
printed rule for mixed equality. The test reads field 0 of a nil receiver
on the other side. Only the checked residual retains the failure here. -/
theorem printed_fault :
    Consistent emptyHeap ∧ (∀ a ∈ faultTrace, OneClass.Typed a) ∧
    ¬ Finishes emptyHeap faultTrace ∧
    (∃ p, run .printed fields faultTrace = some p ∧ Holds emptyHeap p) ∧
    (∃ p, run .checked fields faultTrace = some p ∧ p.eval emptyHeap = none) := by
  let result (m : Policy) := Term.conj
    (.conj (.bool true) (.conj (.bool true) (.bool true)))
    (.neg (m.different (.ite (m.different (.var 3)) .nil (.read (.var 3) 0))))
  have computes (m : Policy) : run m fields faultTrace = some (result m) := by
    let a := Term.ite (.eq (.var 4) (.var 3)) .nil (.read (.var 3) 0)
    let b := Term.ite (m.different (.var 3)) .nil (.read (.var 3) 0)
    let g := Term.conj (.bool true) (.conj (.bool true) (.bool true))
    have old : NewSub m 4 g g := .conj (.bool _) (.conj (.bool _) (.bool _))
    have v : NewSub m 4 (.var 3) (.var 3) := .var (by decide)
    have sub : NewSub m 4 a b := .ite (.left v) .nil (.read 0 v)
    change ((substituteNew m 4 (.conj g (.neg (.eq (.var 4) a)))).bind
      fun q => erase m q []) = _
    rw [substituteNew_iff.mpr (.conj old (.neg (.left sub))), Option.bind_some, erase]
  exact ⟨empty_consistent, OneClass.fault_typed, fault_blocked,
    ⟨result .printed, computes _, rfl⟩, ⟨result .checked, computes _, rfl⟩⟩

end Papers.symbolic_execution_formally_explained.Heap.ArrayPass
