module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.PlanCases

@[expose] public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Planner

open PlanSearch

/-- Logical syntax retains the structure erased by Term.run. The variables are
logical slots, not the program variable names of Core.Expr. -/
inductive Expr where
  | lit (v : Val)
  | var (n : Nat)
  | neg (a : Expr)
  | plus (a b : Expr)
  | minus (a b : Expr)
  | equal (a b : Expr)
  | le (a b : Expr)

/-- Syntactic support, with repetitions so no ordering decision is required. -/
def Expr.vars : Expr → List Nat
  | .lit _ => []
  | .var n => [n]
  | .neg a => a.vars
  | .plus a b | .minus a b | .equal a b | .le a b => a.vars ++ b.vars

/-- Partial natural subtraction, excluding integers outside the paper model. -/
def subtract : Val → Val → Option Val
  | .nat a, .nat b => if b ≤ a then some (.nat (a - b)) else none
  | _, _ => none

/-- Addition on numeric arguments. -/
def add : Val → Val → Option Val
  | .nat a, .nat b => some (.nat (a + b))
  | _, _ => none

/-- Involutive negation on boolean arguments. -/
def negate : Val → Option Val
  | .bool b => some (.bool (!b))
  | _ => none

/-- Evaluate logical syntax on the existing value domain. -/
def Expr.eval (σ : Logic) : Expr → Option Val
  | .lit v => some v
  | .var n => σ n
  | .neg a => do negate (← a.eval σ)
  | .plus a b => do add (← a.eval σ) (← b.eval σ)
  | .minus a b => do subtract (← a.eval σ) (← b.eval σ)
  | .equal a b => do return .bool (decide ((← a.eval σ) = (← b.eval σ)))
  | .le a b => do
    let .nat x ← a.eval σ | none
    let .nat y ← b.eval σ | none
    return .bool (decide (x ≤ y))

/-- Evaluation depends only on syntactic occurrences. -/
theorem Expr.congr {σ τ : Logic} (a : Expr) (h : ∀ x ∈ a.vars, σ x = τ x) :
    a.eval σ = a.eval τ := by
  induction a with
  | lit => rfl
  | var n => exact h n List.mem_cons_self
  | neg _ ih => rw [eval, eval, ih h]
  | plus a b ih jh | minus a b ih jh | equal a b ih jh | le a b ih jh =>
    simp only [vars] at h
    rw [eval, eval, ih (fun x hx => h x (List.mem_append_left _ hx)),
      jh (fun x hx => h x (List.mem_append_right _ hx))]

/-- Compile into the existing assertion language. -/
def term (a : Expr) : Term Val := ⟨a.vars, fun σ => a.eval σ⟩

/-- Ordered tuples of predicate parameters. -/
def tuple (xs : List Expr) : Term (List Val) :=
  ⟨xs.flatMap Expr.vars, fun σ => xs.mapM (Expr.eval σ)⟩

/-- Matrices after list-equality preprocessing (Glorious MP.hs). -/
inductive Atom where
  | emp
  | test (a : Expr)
  | cell (a v : Expr)
  | freed (a : Expr)
  | pred (p : String) (ins outs : List Expr)

/-- Denotation is fixed before planning, independently of any chosen order. -/
def Atom.simple : Atom → Simple
  | .emp => ⟨[], fun _ => some .pure⟩
  | .test a => pureA ⟨a.vars, fun σ => do
      let .bool b ← a.eval σ | none
      return b⟩
  | .cell a v => pointsTo (term a) (term v)
  | .freed a => negative (term a)
  | .pred p i o => predicate p (tuple i) (tuple o)

/-- The variables whose values select the resource. -/
def Atom.inputs : Atom → List Nat
  | .emp | .test _ => []
  | .cell a _ | .freed a => a.vars
  | .pred _ i _ => (tuple i).vars

/-- Compute a key only from input occurrences. -/
def Atom.key (a : Atom) (σ : Logic) : Option Key :=
  let θ := restrict σ a.inputs
  match a with
  | .emp | .test _ => some .pure
  | .cell x _ | .freed x => do
    let .nat n ← x.eval θ | none
    return .cell n
  | .pred p i _ => do return .pred p (← (tuple i).run θ)

/-- MP.hs learns from variables, boolean negation and addition. Example 4
also needs inversion of a difference with a known subtrahend. -/
inductive Rules where
  | glorious
  | example4

/-- Test membership against the incoming knowledge base. -/
def known (kb xs : List Nat) : Bool := xs.all (fun x => decide (x ∈ kb))

/-- A value computed from incoming bindings and the distinguished outputs Oᵢ. -/
abbrev Source := Logic → List Val → Option Val

/-- Invert one unknown in a known equation, leaving all other checks to the target. -/
def learn (r : Rules) (kb : List Nat) : Expr → Source → List (Nat × Source)
  | .var x, v => if x ∈ kb then [] else [(x, v)]
  | .neg a, v => learn r kb a (fun σ vs => (v σ vs).bind negate)
  | .plus a b, v =>
    if known kb a.vars then
      if known kb b.vars then []
      else learn r kb b (fun σ vs => do subtract (← v σ vs) (← a.eval σ))
    else if known kb b.vars then
      learn r kb a (fun σ vs => do subtract (← v σ vs) (← b.eval σ))
    else []
  | .minus a b, v =>
    match r with
    | .glorious => []
    | .example4 =>
      if known kb b.vars && !known kb a.vars then
        learn r kb a (fun σ vs => do add (← v σ vs) (← b.eval σ))
      else []
  | _, _ => []

/-- Each predicate output is analyzed against the *same* incoming knowledge. -/
def bindings (r : Rules) (kb : List Nat) : Atom → List (Nat × Source)
  | .test (.equal a b) =>
    if known kb a.vars then
      if known kb b.vars then [] else learn r kb b (fun σ _ => a.eval σ)
    else if known kb b.vars then learn r kb a (fun σ _ => b.eval σ)
    else []
  | .cell _ v => learn r kb v (fun _ vs => vs.head?)
  | .pred _ _ os => os.zipIdx.flatMap fun p => learn r kb p.1 (fun _ vs => vs[p.2]?)
  | _ => []

/-- Build an instruction for the chosen assertion. -/
def instruction (r : Rules) (kb : List Nat) (a : Atom) : Instr :=
  ⟨a.simple, a.key, bindings r kb a⟩

/-- MP.hs:getAsrtInsOuts requires every key input and every unlearned
variable to be known. Duplicate proposed outputs are handled after selection. -/
def eligible (r : Rules) (kb : List Nat) (a : Atom) : Bool :=
  known kb a.inputs && known (kb ++ (instruction r kb a).names) a.simple.vars

/-- Depth-first enumeration in occurrence order. The decreasing list supplies
the exact number of choices left. No instruction is skipped on a completed path. -/
def enumerate (r : Rules) : Nat → List Nat → List Atom → List (List Instr)
  | 0, _, [] => [[]]
  | 0, _, _ :: _ => []
  | n + 1, kb, xs =>
    (spatial xs).flatMap fun p =>
      if eligible r kb p.1 then
        let i := instruction r kb p.1
        (enumerate r n (kb ++ i.names) p.2).map (i :: ·)
      else []

/-- All plans, before checking for duplicate outputs. -/
def plans (r : Rules) (kb : List Nat) (xs : List Atom) : List (List Instr) :=
  enumerate r xs.length kb xs

/-- A declarative characterization of admissible schedules by occurrence
removal anywhere in the remaining sequence. -/
inductive Schedule (r : Rules) : List Nat → List Atom → List Instr → Prop where
  | done {kb} : Schedule r kb [] []
  | take {kb a left right p}
      (ok : eligible r kb a)
      (rest : Schedule r (kb ++ (instruction r kb a).names) (left ++ right) p) :
      Schedule r kb (left ++ a :: right) (instruction r kb a :: p)

/-- Enumeration records precisely each possible prefix and suffix split. -/
theorem split_iff {a : Atom} {xs ys : List Atom} :
    (a, ys) ∈ spatial xs ↔ ∃ l t, xs = l ++ a :: t ∧ ys = l ++ t := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨l, t, h, _⟩; cases l <;> contradiction
  | cons b xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨[], xs, rfl, rfl⟩
      · obtain ⟨⟨c, u⟩, hu, he⟩ := List.mem_map.mp h
        cases he
        obtain ⟨l, t, eq, rfl⟩ := ih.mp hu
        exact ⟨b :: l, t, congrArg (b :: ·) eq, rfl⟩
    · rintro ⟨l, t, h, rfl⟩
      cases l with
      | nil => cases h; exact List.mem_cons_self
      | cons c l =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨(a, l ++ t), ih.mpr ⟨l, t, rfl, rfl⟩, rfl⟩)

variable {r : Rules} {kb : List Nat} {xs : List Atom} {p : List Instr}

private theorem exact_depth {n : Nat} (len : xs.length = n) :
    p ∈ enumerate r n kb xs ↔ Schedule r kb xs p := by
  induction n generalizing xs kb p with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero len
    subst xs
    constructor
    · intro h; simp [enumerate] at h; subst p; exact .done
    · intro h
      generalize he : ([] : List Atom) = l at h
      cases h with
      | done => exact List.mem_cons_self
      | @take _ _ left => cases left <;> contradiction
  | succ n ih =>
    rw [enumerate]
    constructor
    · intro h
      obtain ⟨⟨a, ys⟩, hm, hp⟩ := List.mem_flatMap.mp h
      have size := (spatial_perm hm).length_eq
      rw [len, List.length_cons] at size
      obtain ⟨l, t, rfl, rfl⟩ := split_iff.mp hm
      by_cases ok : eligible r kb a
      · simp only [ite_eq_left ok] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact .take ok ((ih (Nat.succ.inj size.symm)).mp hq)
      · simp [ok] at hp
    · intro h
      cases h with
      | done => contradiction
      | @take kb a l t q ok rest =>
        refine List.mem_flatMap.mpr ⟨(a, l ++ t), split_iff.mpr ⟨l, t, rfl, rfl⟩, ?_⟩
        simp only [ite_eq_left ok]
        have size : (l ++ t).length = n := by simp at len ⊢; omega
        exact List.mem_map.mpr ⟨q, (ih size).mpr rest, rfl⟩

/-- No eligible order lost, including when an early choice blocks later steps. -/
theorem plans_iff : p ∈ plans r kb xs ↔ Schedule r kb xs p :=
  exact_depth rfl

/-- Each source occurrence contributes exactly one target. -/
theorem Schedule.order (h : Schedule r kb xs p) : (xs.map Atom.simple).Perm (targets p) := by
  induction h with
  | done => exact .nil
  | @take _ a l t _ _ _ ih =>
    have perm := spatial_perm ((split_iff (a := a) (xs := l ++ a :: t)
      (ys := l ++ t)).mpr ⟨l, t, rfl, rfl⟩)
    exact (perm.map Atom.simple).trans (ih.cons a.simple)

/-- Check freshness and uniqueness on the *selected* plan, without retrying
another ordering if Glorious would try to insert the same output twice. -/
def fresh : List Nat → List Instr → Bool
  | _, [] => true
  | kb, i :: is =>
    (i.names.all fun x => decide (x ∈ i.target.vars ∧ x ∉ kb)) &&
      decide i.names.Nodup && fresh (kb ++ i.names) is

/-- The checked conditions and the scheduler's knowledge tests establish
the paper invariant. -/
theorem Schedule.valid (h : Schedule r kb xs p) (ok : fresh kb p) : planned kb p := by
  induction h with
  | done => exact True.intro
  | @take kb a l t p next _ ih =>
    simp only [fresh, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    have cover := (Bool.and_eq_true _ _).mp next
    exact ⟨ok.1.1, ok.1.2, by simpa [known, List.all_eq_true, instruction] using cover.2, ih ok.2⟩

/-- Differentiate static failures from OX abort and UX cut. -/
inductive Error where
  | blocked
  | conflictingOutputs
  | unequalLengths
  deriving DecidableEq

/-- Short-circuit after the first full plan, as in lazy head selection.
The public compiler starts at the number of input occurrences. -/
def first (r : Rules) : Nat → List Nat → List Atom → Option (List Instr)
  | 0, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, kb, xs =>
    (spatial xs).findSome? fun p =>
      if eligible r kb p.1 then
        let i := instruction r kb p.1
        (first r n (kb ++ i.names) p.2).map (i :: ·)
      else none

private theorem head_flat {α β : Type} (f : α → List β) (l : List α) :
    (l.flatMap f).head? = l.findSome? (fun x => (f x).head?) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.findSome?]
    cases f x <;> simp [ih]

/-- The fast path returns exactly the head of the full search. -/
theorem first_eq (r : Rules) (n : Nat) (kb : List Nat) (xs : List Atom) :
    first r n kb xs = (enumerate r n kb xs).head? := by
  induction n generalizing kb xs with
  | zero => cases xs <;> rfl
  | succ n ih =>
    rw [first, enumerate, head_flat]
    apply congrArg (fun f => (spatial xs).findSome? f)
    funext pair
    by_cases h : eligible r kb pair.1 <;> simp [h, ih]

/-- MP.hs:searchMP takes the first schedule. We report conflicting outputs
statically, even if execution would never reach the offending instruction. -/
def compile (r : Rules) (kb : List Nat) (xs : List Atom) : Except Error (List Instr) :=
  match first r xs.length kb xs with
  | none => .error .blocked
  | some p => if fresh kb p then .ok p else .error .conflictingOutputs

/-- A blocked search means exactly that no schedule under the specified rules exists. -/
theorem blocked : compile r kb xs = .error .blocked ↔ ¬∃ q, Schedule r kb xs q := by
  simp only [← plans_iff]
  rw [compile, first_eq, ← plans]
  cases plans r kb xs with
  | nil => simp
  | cons q qs => cases eq : fresh kb q <;> simp [eq]

/-- Every compiled plan is the first schedule and satisfies both planning obligations. -/
theorem compiled (h : compile r kb xs = .ok p) :
    (∃ tail, plans r kb xs = p :: tail) ∧ planned kb p ∧
      (xs.map Atom.simple).Perm (targets p) := by
  rw [compile, first_eq, ← plans] at h
  cases eq : plans r kb xs with
  | nil => rw [eq] at h; contradiction
  | cons q qs =>
    rw [eq, List.head?_cons] at h
    cases f : fresh kb q <;> simp [f] at h
    subst p
    have sch : Schedule r kb xs q := plans_iff.mp (eq ▸ List.mem_cons_self)
    exact ⟨⟨qs, rfl⟩, sch.valid f, sch.order⟩

/-- An optional extension to Glorious. Preserve occurrence order among the
schedules that meet the static conditions on output variables. -/
def firstFresh (r : Rules) (kb : List Nat) (xs : List Atom) : Option (List Instr) :=
  List.find? (fresh kb) (plans r kb xs)

/-- Planning already entails the two output tests on every instruction. -/
private theorem outputsFresh (h : planned kb p) : fresh kb p := by
  induction p generalizing kb with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨names, unique, _, tail⟩ := h
    simp only [fresh, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨names, unique⟩, ih tail⟩

/-- The selected instructions follow the inversion rules, satisfy the static
invariant and cover every input occurrence, including repetitions. -/
theorem firstFresh_valid (h : firstFresh r kb xs = some p) :
    Schedule r kb xs p ∧ planned kb p ∧ (xs.map Atom.simple).Perm (targets p) := by
  unfold firstFresh at h
  have s := plans_iff.mp (List.mem_of_find?_eq_some h)
  exact ⟨s, s.valid (List.find?_some h), s.order⟩

/-- Successful prototype selections are unchanged, down to the binding expressions. -/
theorem firstFresh_of_compile (ok : compile r kb xs = .ok p) :
    firstFresh r kb xs = some p := by
  obtain ⟨⟨rest, eq⟩, valid, _⟩ := compiled ok
  rw [firstFresh, eq]
  exact List.find?_cons_of_pos (outputsFresh valid)

/-- Failure excludes exactly the statically valid schedules under these rules. -/
theorem firstFresh_none :
    firstFresh r kb xs = none ↔ ¬ ∃ q, Schedule r kb xs q ∧ planned kb q := by
  rw [firstFresh, List.find?_eq_none]
  constructor
  · rintro all ⟨q, s, good⟩
    exact all q (plans_iff.mpr s) (outputsFresh good)
  · intro no q member ok
    have s := plans_iff.mp member
    exact no ⟨q, s, s.valid ok⟩

/-- Consume starting directly from syntax. -/
def execute (r : Rules) (m : Mode) (c : Cursor) (xs : List Atom) :
    Except Error (Option (List Cursor)) :=
  (compile r c.sub.dom xs).map fun q => run m q c

/-- Figure 4 for the complete compile-and-execute operation. A planning error
has its own result, distinct from an abort or a successful batch. -/
theorem execute_contract {c : Cursor} {result : Option (List Cursor)}
    (d : Preds) (m : Mode) (hs : c.state.wf) (hw : c.sub.wf c.state.pc)
    (h : execute r m c xs = .ok result) :
    ConsumptionContract d m (xs.map Atom.simple) c.sub c.state
      (fun ρ t => ∃ ys, result = some ys ∧ ∃ y ∈ ys, y.sub = ρ ∧ y.state = t)
      (result = none) := by
  unfold execute at h
  cases eq : compile r c.sub.dom xs with
  | error e => rw [eq] at h; contradiction
  | ok p =>
    rw [eq] at h
    cases h
    exact contract d m (compiled eq).2.2 (compiled eq).2.1 hs hw

/-- All definition branches are planned, in order. A planning error cannot
silently drop a case. -/
def prepare (r : Rules) (kb : List Nat) (cases : List (List Atom)) :=
  cases.mapM (compile r kb)

/-- One successful plan per source case, preserving order and multiplicity. -/
theorem prepared {cases : List (List Atom)} {ps : List (List Instr)}
    (h : prepare r kb cases = .ok ps) :
    cases.map (compile r kb) = ps.map Except.ok := by
  induction cases generalizing ps with
  | nil => cases h; rfl
  | cons q qs ih =>
    rw [prepare, List.mapM_cons] at h
    cases eq : compile r kb q <;> rw [eq] at h
    · contradiction
    cases rest : qs.mapM (compile r kb) <;> rw [rest] at h
    · contradiction
    cases h
    rw [List.map_cons, List.map_cons, eq, ih rest]

/-- Erase the source syntax, preserving the original branch order and token. -/
def definition (cases : List (List Atom)) (packToken : Sub → Chunk) : Definition :=
  ⟨cases.map (List.map Atom.simple), packToken⟩

/-- Pack the selected batch after planning every branch. -/
def fold (r : Rules) (m : Mode) (c : Cursor) (cases : List (List Atom))
    (packToken : Sub → Chunk) : Except Error (Option (List Sym)) :=
  (prepare r c.sub.dom cases).map (foldCases (definition cases packToken) m c)

/-- The generated fold derives the existing relation with no supplied plans. -/
theorem folded {c : Cursor} {m : Mode} {cases : List (List Atom)}
    {packToken : Sub → Chunk} {ys : List Sym} {y : Sym}
    (h : fold r m c cases packToken = .ok (some ys)) (mem : y ∈ ys) :
    Fold (definition cases packToken) FoldExample.cons m c.sub c.state y := by
  unfold fold at h
  cases eq : prepare r c.sub.dom cases with
  | error e => rw [eq] at h; contradiction
  | ok ps =>
    rw [eq] at h
    apply fold_sound _ (Except.ok.inj h) mem
    intro p hp
    have hp' : Except.ok p ∈ cases.map (compile r c.sub.dom) :=
      (prepared eq).symm ▸ List.mem_map_of_mem hp
    obtain ⟨q, hq, hc⟩ := List.mem_map.mp hp'
    exact ⟨(compiled hc).2.1, _, List.mem_map.mpr ⟨q, hq, rfl⟩, (compiled hc).2.2⟩

end Planner
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
