module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted formalization of Andrei Arusoaie and Dorel Lucanu,
Proof-Carrying Parameters in Certified Symbolic Execution: The Case Study of
Antiunification, EPTCS 369 (2022), doi:10.4204/EPTCS.369.1, §§3–4.
© the authors, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
No endorsement or warranty. See README.md for scope and changes.
-/

public import Std

public section

namespace Papers.arxiv_2110_11700

/-! ## The term fragment of Specification 2

We work in the extracted many-sorted algebra. In particular, every application
is total and single valued. No injectivity or disjointness will be needed.
-/

/-- Many-sorted function symbols with finite ordered argument positions. -/
structure Signature where
  /-- Sorts of the term algebra. -/
  Ty : Type
  /-- Symbols indexed by result sort. -/
  Op : Ty → Type
  /-- Number of arguments, zero for constants. -/
  arity : {s : Ty} → Op s → Nat
  /-- Sort of each argument. -/
  dom : {s : Ty} → (f : Op s) → Fin (arity f) → Ty

variable {S : Signature} {s : S.Ty}

/-- A well-sorted variable or saturated application. -/
inductive Term (S : Signature) : S.Ty → Type where
  | var {s : S.Ty} (x : Nat) : Term S s
  | app {s : S.Ty} (f : S.Op s) (args : ∀ i, Term S (S.dom f i)) : Term S s

/-- An algebra together with a valuation of the free element variables. -/
structure Model (S : Signature) where
  /-- Carrier of each sort. -/
  Val : S.Ty → Type
  /-- Total interpretation of each symbol. -/
  op : {s : S.Ty} → (f : S.Op s) → (∀ i, Val (S.dom f i)) → Val s
  /-- Value of each variable in its sort. -/
  env : (s : S.Ty) → Nat → Val s

/-- Value of the unique match of a term in the given valuation. -/
def eval (M : Model S) {s : S.Ty} : Term S s → M.Val s
  | .var x => M.env _ x
  | .app f args => M.op f fun i => eval M (args i)

/-! ## Definitions 1–2

Each distinct leaf path names a fresh bound variable. It carries the two
corresponding right sides of P. Free variables live only in those right sides.
A fully decomposed constant uses the empty substitution.
-/

/-- A generalization annotated with the ordered substitution pair at each hole. -/
inductive Problem (S : Signature) : S.Ty → Type where
  | hole {s : S.Ty} (u v : Term S s) : Problem S s
  | node {s : S.Ty} (f : S.Op s) (args : ∀ i, Problem S (S.dom f i)) : Problem S s

open Problem Term

/-- Project an ordered pair of substitutions and apply it throughout t. -/
def instantiate (right : Bool) {s : S.Ty} : Problem S s → Term S s
  | .hole u v => if right then v else u
  | .node f a => app f fun i => instantiate right (a i)

/-- Independent assignments to all bound variables, indexed by leaf path. -/
@[expose] def Values (M : Model S) {s : S.Ty} : Problem S s → Type
  | .hole _ _ => M.Val s
  | .node _ a => ∀ i, Values M (a i)

/-- Interpret the generalization under a proposed assignment to its holes. -/
def denote (M : Model S) {s : S.Ty} : (p : Problem S s) → Values M p → M.Val s
  | .hole _ _, x => x
  | .node f a, x => M.op f fun i => denote M (a i) (x i)

/-- Conjunction of the equations in one substitution, selected globally. -/
def constraints (M : Model S) (right : Bool) {s : S.Ty} :
    (p : Problem S s) → Values M p → Prop
  | .hole u v, x => x = eval M (if right then v else u)
  | .node _ a, x => ∀ i, constraints M right (a i) (x i)

/-- One disjunction outside both conjunctions. A different branch at each
leaf would admit spurious mixed terms. -/
def phi (M : Model S) (p : Problem S s) (w : M.Val s) : Prop :=
  ∃ x : Values M p, w = denote M p x ∧ (constraints M false p x ∨ constraints M true p x)

/-- Evaluate every right side of the selected substitution. -/
def assignment (M : Model S) (b : Bool) {s : S.Ty} : (p : Problem S s) → Values M p
  | .hole u v => eval M (if b then v else u)
  | .node _ a => fun i => assignment M b (a i)

theorem satisfies (M : Model S) (b : Bool) (p : Problem S s) :
    constraints M b p (assignment M b p) := by
  induction p with
  | hole => exact rfl
  | node _ _ ih => exact ih

theorem subst (M : Model S) (b : Bool) (p : Problem S s) (x : Values M p)
    (h : constraints M b p x) : denote M p x = eval M (instantiate b p) := by
  induction p with
  | hole => exact h
  | node f _ ih => exact congrArg (M.op f) (funext fun i => ih i (x i) (h i))

theorem eliminate (M : Model S) (p : Problem S s) (w : M.Val s) :
    phi M p w ↔ w = eval M (instantiate false p) ∨ w = eval M (instantiate true p) := by
  constructor
  · rintro ⟨x, rfl, h | h⟩
    · exact .inl (subst M false p x h)
    · exact .inr (subst M true p x h)
  · rintro (rfl | rfl)
    · exact ⟨_, (subst M false p _ (satisfies M false p)).symm, .inl (satisfies M false p)⟩
    · exact ⟨_, (subst M true p _ (satisfies M true p)).symm, .inr (satisfies M true p)⟩

/-! ## Typed proofs

One Dec rewrites a single hole. Under records the chosen position, requiring
that all siblings stay fixed. The indices are the derived equivalence's
endpoints. Objects inhabit Type and can be inspected as data.
-/

/-- Decompose one pair of matching heads, possibly inside a context. -/
inductive Step {S : Signature} : {s : S.Ty} → Problem S s → Problem S s → Type where
  | dec {s : S.Ty} (f : S.Op s) (u v : ∀ i, Term S (S.dom f i)) :
      Step (hole (app f u) (app f v)) (node f fun i => hole (u i) (v i))
  | under {s : S.Ty} (f : S.Op s) {a b : ∀ i, Problem S (S.dom f i)} (i : Fin (S.arity f))
      (child : Step (a i) (b i)) (same : ∀ j, j ≠ i → a j = b j) :
      Step (node f a) (node f b)

/-- Composition of zero or more single-hole steps, retaining intermediates. -/
inductive Trace : Problem S s → Problem S s → Type where
  | refl (p) : Trace p p
  | line {p q : Problem S s} (d : Step p q) : Trace p q
  | trans {p q r : Problem S s} (ab : Trace p q) (bc : Trace q r) : Trace p r

variable {p q : Problem S s}

theorem Step.preserves (d : Step p q) (b : Bool) :
    instantiate b p = instantiate b q := by
  induction d with
  | dec => cases b <;> rfl
  | under f i _ same ih =>
    apply congrArg (app f)
    funext j
    by_cases e : j = i
    · subst j
      exact ih
    · exact congrArg (instantiate b) (same j e)

theorem lemma1 (d : Step p q) (M : Model S) (w : M.Val s) : phi M p w ↔ phi M q w := by
  rw [eliminate, eliminate, d.preserves false, d.preserves true]

theorem Trace.valid (d : Trace p q) (M : Model S) (w : M.Val s) :
    phi M p w ↔ phi M q w := by
  induction d with
  | refl => rfl
  | line d => exact lemma1 d M w
  | trans _ _ h k => exact h.trans k

theorem Trace.preserves (d : Trace p q) (b : Bool) :
    instantiate b p = instantiate b q := by
  induction d with
  | refl => rfl
  | line d => exact d.preserves b
  | trans _ _ h k => exact h.trans k

theorem orGen (u v : Term S s) (M : Model S) (w : M.Val s) :
    (w = eval M u ∨ w = eval M v) ↔ phi M (hole u v) w :=
  (eliminate M (hole u v) w).symm

theorem theorem2 {u v : Term S s} (d : Trace (hole u v) p) (M : Model S) (w : M.Val s) :
    (w = eval M u ∨ w = eval M v) ↔ phi M p w :=
  (orGen u v M w).trans (d.valid M w)

/-! ## Serial proof generation

Lift every step of one child into its parent and concatenate the results in
argument order. In particular, the algorithm does not assume that simultaneous
rewriting is one printed step.
-/

/-- Replace one argument, transporting it to the selected position. -/
def update {n : Nat} {A : Fin n → Type} (a : ∀ i, A i) (i : Fin n) (t : A i)
    (j : Fin n) : A j := if h : i = j then h ▸ t else a j

theorem update_self {n : Nat} {A : Fin n → Type} (a : ∀ i, A i) (i : Fin n) (t : A i) :
    update a i t i = t := by simp [update]

/-- Replay all steps of one child while preserving the other children. -/
def liftTrace (f : S.Op s) (a : ∀ i, Problem S (S.dom f i)) (i : Fin (S.arity f))
    {u v : Problem S (S.dom f i)} (d : Trace u v) :
    Trace (node f (update a i u)) (node f (update a i v)) := by
  match d with
  | .refl _ => exact .refl _
  | .trans ab bc => exact .trans (liftTrace f a i ab) (liftTrace f a i bc)
  | .line e =>
    apply Trace.line
    apply Step.under f i
    · rw [update_self, update_self]
      exact e
    · intro j ne
      simp [update, Ne.symm ne]

/-- Use the first k arguments of b and the remaining arguments of a. -/
def front {n : Nat} {A : Fin n → Type} (a b : ∀ i, A i) (k : Nat)
    (j : Fin n) : A j := if j.val < k then b j else a j

/-- Prove the transition resulting from processing the first k children. -/
def serial (f : S.Op s) (a b : ∀ i, Problem S (S.dom f i))
    (ds : ∀ i, Trace (a i) (b i)) (k : Nat) (hk : k ≤ S.arity f) :
    Trace (node f a) (node f (front a b k)) := by
  induction k with
  | zero =>
    have eq : front a b 0 = a := funext fun j => by simp [front]
    rw [eq]
    exact .refl _
  | succ k ih =>
    let i : Fin (S.arity f) := ⟨k, hk⟩
    have left : update (front a b k) i (a i) = front a b k := by
      funext j
      by_cases h : i = j
      · subst j
        rw [update_self]
        simp [front, i]
      · simp [update, h]
    have right : update (front a b k) i (b i) = front a b (k+1) := by
      funext j
      by_cases h : i = j
      · subst j
        rw [update_self]
        simp [front, i]
      · have hj : j.val ≠ k := fun e => h (Fin.ext e.symm)
        have eq : j.val < k + 1 ↔ j.val < k :=
          ⟨fun z => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ z) hj, Nat.lt_succ_of_lt⟩
        simp [update, h, front, eq]
    have d := liftTrace f (front a b k) i (ds i)
    rw [left, right] at d
    exact .trans (ih (Nat.le_of_succ_le hk)) d

/-- Concatenate all child traces in increasing order of position. -/
def allChildren (f : S.Op s) (a b : ∀ i, Problem S (S.dom f i))
    (ds : ∀ i, Trace (a i) (b i)) : Trace (node f a) (node f b) := by
  have d := serial f a b ds (S.arity f) (by exact Nat.le_refl _)
  have eq : front a b (S.arity f) = b := funext fun i => ite_eq_left i.isLt
  rw [eq] at d
  exact d

/-- The printed decomposition rule cannot fire at this pair. -/
def clash : Term S s → Term S s → Prop
  | .app f _, .app g _ => f ≠ g
  | _, _ => True

/-- Every remaining pair resists further decomposition. -/
def solved {s : S.Ty} : Problem S s → Prop
  | .hole u v => clash u v
  | .node _ a => ∀ i, solved (a i)

theorem noStep (h : solved p) (d : Step p q) : False := by
  induction d with
  | dec => exact h rfl
  | under _ i _ _ ih => exact ih (h i)

/-- Computed problem together with a trace and evidence of normality. -/
structure Certificate (u v : Term S s) where
  /-- Final problem with the residual substitutions. -/
  result : Problem S s
  /-- Derivation from one fresh hole containing the inputs. -/
  trace : Trace (hole u v) result
  done : solved result

/-- Produce a zero-step derivation for a pair that cannot decompose. -/
def stop (u v : Term S s) (h : clash u v) : Certificate u v :=
  ⟨hole u v, .refl _, h⟩

/-- Prepend one root step to the concatenation of all argument traces. -/
def combine (f : S.Op s) (a b : ∀ i, Term S (S.dom f i))
    (c : ∀ i, Certificate (a i) (b i)) : Certificate (app f a) (app f b) :=
  ⟨node f (fun i => (c i).result),
    .trans (.line (.dec f a b))
      (allChildren f (fun i => hole (a i) (b i)) (fun i => (c i).result) (fun i => (c i).trace)),
    fun i => (c i).done⟩

variable [∀ t, DecidableEq (S.Op t)]

/-- Generate a solved problem and proof by recursion on the left input. -/
def certify {s : S.Ty} (u v : Term S s) : Certificate u v := by
  match u, v with
  | .var _, _ => exact stop _ _ (by cases v <;> trivial)
  | .app _ _, .var _ => exact stop _ _ trivial
  | .app f a, .app g b =>
    if e : f = g then
      subst g
      exact combine f a b (fun i => certify (a i) (b i))
    else exact stop _ _ e

theorem certified (u v : Term S s) (M : Model S) (w : M.Val s) :
    let p := (certify u v).result
    instantiate false p = u ∧ instantiate true p = v ∧
    (∀ q, Step p q → False) ∧ ((w = eval M u ∨ w = eval M v) ↔ phi M p w) := by
  let c := certify u v
  exact ⟨(c.trace.preserves false).symm, (c.trace.preserves true).symm,
    fun _ => noStep c.done, theorem2 c.trace M w⟩

/-! ## Section 4.1, proof objects at the granularity of Example 4

A row includes its derived pattern as the two endpoints of an equivalence.
The two input terms are common to the entire listing. Line numbers start at 1.
-/

/-- Zero-based argument positions leading to the decomposed hole. -/
def Step.path {s : S.Ty} {p q : Problem S s} (d : Step p q) : List Nat :=
  match d with
  | .dec .. => []
  | .under _ i child _ => i.val :: child.path

/-- Example 4 uses 1, 2.i and 3.i for introduction, step and transitivity. -/
inductive Ref where
  | gen
  | step (i : Nat)
  | trans (i : Nat)
  deriving Repr, BEq

/-- Reference to the conclusion after the specified number of steps. -/
def previous : Nat → Ref
  | 0 => .gen
  | n+1 => .trans (n+1)

/-- A derived equivalence with a justification at the granularity of Example 4. -/
inductive Row (u v : Term S s) where
  | gen
  | step (k : Nat) (before after : Problem S s) (path : List Nat)
  | trans (k : Nat) (earlier later : Ref) (after : Problem S s)

variable {u v : Term S s}

/-- Section and index within the printed proof object. -/
def Row.number : Row u v → Ref
  | .gen => .gen
  | .step k .. => .step k
  | .trans k .. => .trans k

/-- Pointwise equivalence of both denotations on this row. -/
def Row.valid (M : Model S) (w : M.Val s) : Row u v → Prop
  | .gen => (w = eval M u ∨ w = eval M v) ↔ phi M (hole u v) w
  | .step _ a b _ => phi M a w ↔ phi M b w
  | .trans _ _ _ b => (w = eval M u ∨ w = eval M v) ↔ phi M b w

/-- One step and one corresponding transitivity row per decomposition.
The two sections are built in lockstep and concatenated only at output. -/
inductive Listing (u v : Term S s) : Problem S s → List (Row u v) → List (Row u v) → Prop where
  | first : Listing u v (hole u v) [] []
  | next {a b : Problem S s} {steps links : List (Row u v)}
      (prev : Listing u v a steps links) (d : Step a b) :
      Listing u v b (steps ++ [.step (steps.length+1) a b d.path])
        (links ++ [.trans (steps.length+1) (previous steps.length) (.step (steps.length+1)) b])

/-- A generated proof object with evidence of the required dependencies. -/
structure Book (u v : Term S s) (p : Problem S s) where
  /-- Section 2 of the listing, with positions and intermediate problems. -/
  steps : List (Row u v)
  /-- Section 3 of the listing, with references to both transitivity premises. -/
  links : List (Row u v)
  proof : Listing u v p steps links

/-- Assemble the three sections in the order of Example 4. -/
def Book.rows (book : Book u v p) : List (Row u v) := .gen :: (book.steps ++ book.links)

/-- Extend a proof object along a trace by recording each rewrite once. -/
def emit {p q : Problem S s} (book : Book u v p) (d : Trace p q) : Book u v q :=
  match d with
  | .refl _ => book
  | .line e => ⟨_, _, .next book.proof e⟩
  | .trans a b => emit (emit book a) b

/-- Produce both inputs’ high-level equivalence proof and its well-formedness witness. -/
def generate (a b : Term S s) : Book a b (certify a b).result :=
  emit ⟨[], [], .first⟩ (certify a b).trace

omit [∀ t, DecidableEq (S.Op t)] in
theorem Listing.correct {steps links : List (Row u v)}
    (l : Listing u v p steps links) (M : Model S) (w : M.Val s) :
    steps.length = links.length ∧
    (∀ r ∈ Row.gen :: (steps ++ links), Row.valid M w r) ∧
    ((w = eval M u ∨ w = eval M v) ↔ phi M p w) := by
  induction l with
  | first =>
    refine ⟨rfl, ?_, orGen u v M w⟩
    intro r hr
    simp at hr
    subst r
    exact orGen u v M w
  | @next a b rs ls _ d ih =>
    obtain ⟨n, ok, prev⟩ := ih
    have fin := prev.trans (lemma1 d M w)
    refine ⟨by simp [n], ?_, fin⟩
    intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ok
    rcases hr with (h | ((h | rfl) | (h | rfl)))
    · exact ok r (.inl h)
    · exact ok r (.inr (.inl h))
    · exact lemma1 d M w
    · exact ok r (.inr (.inr h))
    · exact fin

theorem generated (a b : Term S s) (M : Model S) (w : M.Val s) :
    let book := generate a b
    book.steps.length = book.links.length ∧
    (∀ r ∈ book.rows, Row.valid M w r) ∧
    ((w = eval M a ∨ w = eval M b) ↔ phi M (certify a b).result w) :=
  (generate a b).proof.correct M w

/-! ## Worked example and limits of the printed claims -/

namespace Examples

/-- A single carrier suffices for this instantiation. Symbols 0, 1 and 2
stand for zero, succ and cons, respectively. -/
abbrev sig : Signature := ⟨Unit, fun _ => Nat, fun n => n, fun _ _ => ()⟩

instance (t : sig.Ty) : DecidableEq (sig.Op t) := inferInstanceAs (DecidableEq Nat)

/-- Terms in the worked example. -/
abbrev T := Term sig ()
/-- Antiunification problems over the example signature. -/
abbrev P := Problem sig ()

/-- Nullary symbol representing zero. -/
def zero : T := app 0 fun i => Fin.elim0 i
/-- Unary successor symbol. -/
def succ (x : T) : T := app 1 fun _ => x
/-- Binary list constructor. -/
def cons (x y : T) : T := app 2 fun i => if i.val = 0 then x else y
/-- Constructor in a generalization with two possibly unresolved subproblems. -/
def pair (x y : P) : P := node (S := sig) (s := ()) 2 fun i => if i.val = 0 then x else y

/-- First input to Example 2, with variable 3 for the first tail. -/
def left : T := cons (succ (var 1)) (cons zero (var 3))
/-- Second input to Example 2, with variable 4 for the second tail. -/
def right : T := cons (var 2) (cons (succ (var 2)) (var 4))

theorem pair_ext (a : Fin 2 → P) (x y : P) (h : a 0 = x) (k : a 1 = y) :
    node (S := sig) (s := ()) 2 a = pair x y := by
  apply congrArg (node (S := sig) (s := ()) 2)
  funext i
  refine Fin.cases h (fun j => ?_) i
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  exact k

theorem example2 : (certify left right).result =
    pair (hole (succ (var 1)) (var 2))
      (pair (hole zero (succ (var 2))) (hole (var 3) (var 4))) := by
  apply pair_ext
  · rfl
  · apply pair_ext <;> rfl

/-- Number, path (for Step), premises (for transitivity). -/
def view {a b : T} : Row a b → Ref × List Nat × List Ref
  | .gen => (.gen, [], [])
  | .step k _ _ path => (.step k, path, [])
  | .trans k i j _ => (.trans k, [], [i,j])

/-- Read the proof structure from the generator on the list inputs. -/
def example4 : List (Ref × List Nat × List Ref) :=
  let book := generate left right
  book.rows.map view

/-- The term model with identity assignment. -/
abbrev syntaxModel : Model sig := ⟨Term sig, app, fun _ => var⟩

/-- A duplicate argument, used to test the least-generality claim. -/
def diagonal (x : T) : T := cons x x

theorem repeated :
    let a := diagonal zero
    let b := diagonal (succ zero)
    let p := (certify a b).result
    p = node (S := sig) (s := ()) 2 (fun _ => hole zero (succ zero)) ∧
    (∃ x : Values syntaxModel p, denote syntaxModel p x = cons zero (succ zero)) ∧
    ¬ ∃ x : T, diagonal x = cons zero (succ zero) := by
  have e : (certify (diagonal zero) (diagonal (succ zero))).result =
      node (S := sig) (s := ()) 2 (fun _ => hole zero (succ zero)) := by
    apply congrArg (node (S := sig) (s := ()) 2)
    funext i
    refine Fin.cases (by rfl) (fun j => ?_) i
    have eh : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  dsimp only
  rw [e]
  refine ⟨rfl, ⟨fun i : Fin 2 => if i.val = 0 then zero else succ zero, ?_⟩, ?_⟩
  · rfl
  · rintro ⟨x, eq⟩
    have args := (app.inj eq).2
    have fs := eq_of_heq args
    have h : x = zero := congrFun fs ⟨0, by decide⟩
    have k : x = succ zero := congrFun fs ⟨1, by decide⟩
    have no : zero = succ zero := h.symm.trans k
    cases no

/-- If Definition 1 allows the bound variable on its own right side, take
z ↦ succ z ⊔ succ z. After one decomposition, z is free and can denote zero. -/
theorem cyclic :
    ¬ (∃ z : Nat, 1 = z ∧ (z = z+1 ∨ z = z+1)) ∧
    (∃ y : Nat, 1 = y+1 ∧ (y = 0 ∨ y = 0)) := by
  constructor
  · rintro ⟨_, rfl, h | h⟩ <;> exact Nat.ne_of_lt (Nat.lt_succ_self _) h
  · exact ⟨0, rfl, .inl rfl⟩

/-- Figure 3, ∃-Scope with ↔, on Bool. Fixed false is independent of x. -/
theorem scopeIff :
    ¬ (((∃ x : Bool, x = true) ↔ False) ↔ ∃ x : Bool, (x = true ↔ False)) := by
  intro h
  exact (h.mpr ⟨false, by simp⟩).mp ⟨true, rfl⟩

/-- Section 4.4.2, k+2. The printed second citation is to the line itself.
Both corrected citations precede the line, for every starting index. -/
theorem decReferences (k : Nat) :
    ¬ (k + 2 < k + 2) ∧ k < k + 2 ∧ k + 1 < k + 2 :=
  ⟨Nat.lt_irrefl _, Nat.lt_succ_of_lt (Nat.lt_succ_self k), Nat.lt_succ_self _⟩

/-- Section 4.4.3, k+12 and k+13, with both side predicates true.
At match 1, both original left sides hold. The printed right side
leaves the old z free, here interpreted by 0. -/
theorem staleEquation :
    (∃ z : Nat, 1 = z ∧ (z = Nat.succ 0 ∨ z = Nat.succ 0)) ∧
    (∃ z y : Nat, 1 = z ∧ z = Nat.succ y ∧ (z = Nat.succ 0 ∨ z = Nat.succ 0)) ∧
    ¬ (∃ y : Nat, 1 = Nat.succ y ∧ (0 = Nat.succ 0 ∨ 0 = Nat.succ 0)) := by
  refine ⟨⟨1, rfl, .inl rfl⟩, ⟨1, 0, rfl, rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, _, h | h⟩ <;> cases h

/-- Corrected k+12 and k+13 in the unary case with t = z.
Carry the fresh equations on y from k+8 through elimination of z. -/
theorem stepRepair {A B : Type} (f : A → B) (u v : A) (w : B) (l r : Prop) :
    ((∃ z y, w = z ∧ z = f y ∧ ((l ∧ y = u) ∨ (r ∧ y = v))) ↔
      ∃ y, w = f y ∧ ((l ∧ y = u) ∨ (r ∧ y = v))) ∧
    ((∃ z, w = z ∧ ((l ∧ z = f u) ∨ (r ∧ z = f v))) ↔
      ∃ y, w = f y ∧ ((l ∧ y = u) ∨ (r ∧ y = v))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨z, y, rfl, e, h⟩
    exact ⟨y, e, h⟩
  · rintro ⟨y, e, h⟩
    exact ⟨w, y, rfl, e, h⟩
  · rintro ⟨z, rfl, ⟨h, e⟩ | ⟨h, e⟩⟩
    · exact ⟨u, e, .inl ⟨h, rfl⟩⟩
    · exact ⟨v, e, .inr ⟨h, rfl⟩⟩
  · rintro ⟨y, e, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact ⟨w, rfl, .inl ⟨h, e⟩⟩
    · exact ⟨w, rfl, .inr ⟨h, e⟩⟩

end Examples
end Papers.arxiv_2110_11700
