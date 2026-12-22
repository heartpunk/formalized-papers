module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.MinimalCaps
public import Papers.katamaran.Spatial
public import Papers.katamaran.Defer

public section

namespace Papers.katamaran.MinimalCaps.StoreVC

/-- Separate the PC and general registers as in Fig. 21.
Safety facts can also be used separately by the cursor lemma and the write. -/
inductive Resource where
  | regs | pc
  | safe (w : Word)

/-- The instruction and its five suboperations in execution order. -/
inductive Op where
  | store | base | read | move | write | pc

/-- Source register, base register and signed offset. -/
abbrev Args := GPR × GPR × Int

/-- The inputs to each operation, including the cursor lemma’s original cap and offset. -/
abbrev arg : Op → Type
  | .store => Args
  | .base | .read => GPR
  | .move => Cap × Int
  | .write => Cap × Word
  | .pc => Unit

/-- The success bit, two read results and three unit results. -/
abbrev result : Op → Type
  | .store => Bool
  | .base => Cap
  | .read => Word
  | _ => Unit

/-- The argument is the entire logical input, with no hidden distinctness premise. -/
abbrev contract {A B : Type} (p : List (Term A Resource))
    (q : List (Term (A × B × Unit) Resource)) : Contract Resource A B where
  scope := A
  pattern := .var
  req := []
  pre := p
  witness := Unit
  ens := []
  post := q

/-- Reads frame the PC. The write requires safety of both its destination and value. -/
abbrev spec : ∀ f, Contract Resource (arg f) (result f)
  | .store => contract [.lit .regs, .lit .pc] [.lit .regs, .lit .pc]
  | .base => contract [.lit .regs]
      [.lit .regs, .app (fun x => .safe (.cap x.2.1)) .var]
  | .read => contract [.lit .regs]
      [.lit .regs, .app (fun x => .safe x.2.1) .var]
  | .move => contract [.app (fun a => .safe (.cap a.1)) .var]
      [.app (fun x => .safe (.cap x.1.1)) .var,
        .app (fun x => .safe (.cap (x.1.1.move x.1.2))) .var]
  | .write => contract
      [.app (fun a => .safe (.cap a.1)) .var, .app (fun a => .safe a.2) .var]
      [.app (fun x => .safe (.cap x.1.1)) .var]
  | .pc => contract [.lit .pc] [.lit .pc]

/-- The resource contracts for the instruction and its callees. -/
abbrev lang : Language := ⟨Op, Resource, arg, result, spec⟩

/-- Apply one of the store operations to arguments from the current local store. -/
abbrev call {G : Type} (f : Op) (x : G → arg f) : Exp lang G (result f) :=
  .call (L := lang) f (.app x .var)

/-- Fig. 21 with the pure record update inlined at the two uses. -/
abbrev withLemma (lemmaStep : Exp lang ((Args × Cap) × Word) Unit) : Exp lang Args Bool :=
  .letE (call .base fun a => a.2.1)
    (.letE (call .read fun a => a.1.1)
      (.letE lemmaStep
        (.letE (call .write fun a => (a.1.1.2.move a.1.1.1.2.2, a.1.2))
          (.letE (call .pc fun _ => ()) (.ret (.lit true))))))

/-- The actual Fig. 21 program inserts the cursor lemma between the read and write. -/
abbrev body : Exp lang Args Bool :=
  withLemma (call .move fun a => (a.1.2, a.1.1.2.2))

theorem shallow : vc (spec .store) body := by
  rintro ⟨rs, rb, i⟩ _
  refine ⟨rb, rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
  rintro b ⟨⟩ _
  refine ⟨rs, rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
  rintro w ⟨⟩ _
  refine ⟨(b, i), rfl, holds_nil _, [.regs, .safe w], _, _, rfl, rfl, ?_⟩
  rintro ⟨⟩ ⟨⟩ _
  refine ⟨(b.move i, w), rfl, holds_nil _,
    [.safe (.cap b)], _, _, rfl, rfl, [.safe (.cap b), .regs], _, _, rfl, rfl, ?_⟩
  rintro ⟨⟩ ⟨⟩ _
  refine ⟨(), rfl, holds_nil _,
    [.safe (.cap (b.move i)), .safe (.cap b), .regs], _, _, rfl, rfl, ?_⟩
  rintro ⟨⟩ ⟨⟩ _
  exact ⟨(), holds_nil _, [.pc, .safe (.cap (b.move i)), .safe (.cap b)], _, _, rfl, rfl,
    [], _, _, rfl, rfl, trivial⟩

theorem symbolic : (VC Pointwise.defer (spec .store) body).sat () :=
  Deferred.defer_valid _ _ shallow

/-- Only successful transitions return. Error results remain in MinimalCaps.store. -/
@[expose] def ops : ForeignOp lang Unit State
  | .base, rb, g, c, t => g.2.regs rb = .cap c ∧ t = g
  | .read, rs, g, w, t => w = g.2.regs rs ∧ t = g
  | .move, _, g, _, t => t = g
  | .write, a, g, _, t =>
      ∃ μ, writeMem g.2.mem a.1 a.2 = .ok μ ∧ t = ((), {g.2 with mem := μ})
  | .pc, _, g, _, t => t = ((), updatePC g.2)
  | .store, _, _, _, _ => False

/-- Only the store instruction itself has an internal implementation. -/
@[expose] def bodies : ∀ f : Op, Option (Exp lang (arg f) (result f))
  | .store => some body
  | _ => none

/-- The Fig. 21 expression with concrete primitive transitions. -/
@[expose] def program : Program lang Unit State := (bodies, ops)

theorem verified : Verified program Pointwise.defer := by
  intro f e b
  cases f <;> simp [Program.body, program, bodies] at b
  subst e
  exact symbolic

/-- Interpret each resource in the current machine state. -/
@[expose] def valid (size : Nat) (s : State) : Resource → Prop
  | .regs => ∀ i, V size s.mem (s.regs i)
  | .pc => V size s.mem (.cap s.pc)
  | .safe w => V size s.mem w

/-- Select PC ownership when true and register-file ownership otherwise. -/
@[expose] def exclusive (pc : Bool) : Resource → Bool
  | .regs => !pc
  | .pc => pc
  | .safe _ => false

/-- All facts hold and each register resource is owned at most once. -/
@[expose] def owns (size : Nat) (s : State) (cs : List Resource) : Prop :=
  (∀ c ∈ cs, valid size s c) ∧ ∀ pc, (cs.filter (exclusive pc)).length ≤ 1

/-- The memory-size-indexed interpretation, with exchange and affine weakening. -/
@[expose] def model (size : Nat) : Model lang Unit State :=
  ⟨fun g => owns size g.2, fun _ => ⟨by simp, fun _ => by simp⟩, by
    intro g h r p a
    refine ⟨fun c m => a.1 c (p.mem_iff.mpr m), fun pc => ?_⟩
    rw [← (p.filter (exclusive pc)).length_eq]
    exact a.2 pc, by
    intro g h extra r a
    constructor
    · intro c m
      rcases List.mem_append.mp m with l | l
      · exact a.1 c (List.mem_append_left _ (List.mem_append_left _ l))
      · exact a.1 c (List.mem_append_right _ l)
    · intro pc
      have bound := a.2 pc
      simp only [List.filter_append, List.length_append] at bound ⊢
      omega⟩

variable {size : Nat} {s : State} {r : List Resource} {w : Word}

theorem safe_cons : owns size s (.safe w :: r) ↔ V size s.mem w ∧ owns size s r := by
  simp [owns, exclusive, valid, and_assoc]

theorem invariant : owns size s [.regs, .pc] ↔ inv size s := by
  rw [inv_iff]
  constructor
  · exact fun a => ⟨a.1 .pc (by simp), a.1 .regs (by simp)⟩
  · rintro ⟨pc, gen⟩
    exact ⟨List.forall_mem_cons.mpr ⟨gen, List.forall_mem_cons.mpr ⟨pc, by simp⟩⟩,
      fun i => by cases i <;> decide⟩

theorem after_read (a : owns size s (.regs :: r)) (safe : V size s.mem w) :
    owns size s (.regs :: .safe w :: r) := by
  have p : (.safe w :: .regs :: r).Perm (.regs :: .safe w :: r) := List.Perm.swap ..
  exact (model size).exchange (g := ((), s)) p (safe_cons.mpr ⟨safe, a⟩)

theorem writing (safe : V size s.mem w) (addr : Int) (a : owns size s r) :
    owns size {s with mem := put s.mem addr w} r := by
  refine ⟨?_, a.2⟩
  intro c m
  have ok := a.1 c m
  cases c with
  | safe => exact write_preserves safe addr ok
  | regs => exact fun i => write_preserves safe addr (ok i)
  | pc => exact write_preserves safe addr ok

theorem advancing (a : owns size s r) : owns size (updatePC s) r := by
  refine ⟨?_, a.2⟩
  intro c m
  have ok := a.1 c m
  cases c with
  | safe => exact ok
  | regs => exact ok
  | pc => exact (move_cursor ok 1).2

theorem foreign_valid (size : Nat) : ForeignValid program (model size) := by
  intro f ext i r g v t _ a st
  cases f
  · contradiction
  case base =>
    change g.2.regs i = .cap v ∧ t = g at st
    obtain ⟨read, rfl⟩ := st
    change owns size t.2 (.regs :: r) at a
    have hv := a.1 .regs List.mem_cons_self i
    rw [read] at hv
    exact ⟨(), holds_nil _, after_read a hv⟩
  case read =>
    change v = g.2.regs i ∧ t = g at st
    obtain ⟨rfl, rfl⟩ := st
    change owns size t.2 (.regs :: r) at a
    exact ⟨(), holds_nil _, after_read a (a.1 .regs List.mem_cons_self i)⟩
  case move =>
    change t = g at st
    subst t
    obtain ⟨base, fr⟩ := safe_cons.mp a
    exact ⟨(), holds_nil _, safe_cons.mpr ⟨base, safe_cons.mpr
      ⟨(move_cursor base i.2).2, fr⟩⟩⟩
  case write =>
    change ∃ μ, writeMem g.2.mem i.1 i.2 = .ok μ ∧ t = ((), {g.2 with mem := μ}) at st
    obtain ⟨μ, wr, rfl⟩ := st
    obtain ⟨cap, a⟩ := safe_cons.mp a
    obtain ⟨val, fr⟩ := safe_cons.mp a
    unfold writeMem at wr
    split at wr <;> try contradiction
    split at wr <;> try contradiction
    cases wr
    exact ⟨(), holds_nil _, writing val _ (safe_cons.mpr ⟨cap, fr⟩)⟩
  case pc =>
    change t = ((), updatePC g.2) at st
    subst t
    exact ⟨(), holds_nil _, advancing a⟩

/-- No separate assumptions about any primitive, or about rs and rb. -/
theorem returns {rs rb : GPR} {i : Int} {t : State} {b : Bool} {n : Nat}
    (pre : inv size s)
    (run : Steps program n
      (.run (.call (L := lang) Op.store (.lit (rs, rb, i))) () ((), s) .halt)
      (.done b () ((), t) .halt)) : inv size t := by
  have a := invariant.mpr pre
  obtain ⟨_, _, ho⟩ := spatial_return Pointwise.defer_ok verified (foreign_valid size)
    (g := ((), s)) Op.store (rs, rb, i) [] (holds_nil _) a run
  exact invariant.mp ho

open MachineRun

/-- Every successful evaluation of the independent store function executes the
object-language body on exactly the same input, returning the same bit and state. -/
theorem simulate {rs rb : GPR} {i : Int} {t : State} {b : Bool}
    (h : store s rs rb i = .ok (b, t)) :
    Runs (program := program)
      (.run (.call (L := lang) Op.store (.lit (rs, rb, i))) () ((), s) .halt)
      (.done b () ((), t) .halt) := by
  obtain ⟨base, read, perm, bound, rfl, rfl⟩ := store_ok.mp h
  let μ := put s.mem (base.cursor + i) (s.regs rs)
  have wr : writeMem s.mem (base.move i) (s.regs rs) = .ok μ := by
    simp [writeMem, Cap.move, perm, show base.lo ≤ base.cursor + i ∧
      base.cursor + i ≤ base.hi from bound, μ]
  refine before (.call (P := program) Op.store _ _ _ _ body rfl) ?_
  refine before (.letE ..) ?_
  refine before (.foreign (P := program) Op.base _ _ _ _ _ base rfl ⟨read, rfl⟩) ?_
  refine before (.bind ..) ?_
  refine before (.letE ..) ?_
  refine before (.foreign (P := program) Op.read _ _ _ _ _ (s.regs rs) rfl ⟨rfl, rfl⟩) ?_
  refine before (.bind ..) ?_
  refine before (.letE ..) ?_
  refine before (.foreign (P := program) Op.move _ _ _ _ _ () rfl rfl) ?_
  refine before (.bind ..) ?_
  refine before (.letE ..) ?_
  refine before (.foreign (P := program) Op.write _ _ _ _ _ () rfl ⟨μ, wr, rfl⟩) ?_
  refine before (.bind ..) ?_
  refine before (.letE ..) ?_
  refine before (.foreign (P := program) Op.pc _ _ _ _ _ () rfl rfl) ?_
  refine before (.bind ..) ?_
  refine before (.ret ..) ?_
  refine before (.drop ..) ?_
  refine before (.drop ..) ?_
  refine before (.drop ..) ?_
  refine before (.drop ..) ?_
  refine before (.drop ..) ?_
  refine before (.restore ..) ?_
  exact ⟨_, .refl _⟩

theorem via_generator {rs rb : GPR} {i : Int} {t : State} {b : Bool}
    (pre : inv size s) (h : store s rs rb i = .ok (b, t)) : inv size t := by
  obtain ⟨_, run⟩ := simulate h
  exact returns pre run

/-- A successful aliasing instruction really reaches the cyclic output through the VC. -/
theorem alias_run :
    let c : Cap := ⟨.rw, 0, 0, 0⟩
    let x : State := ⟨c, fun _ => .cap c, fun _ => .num 0⟩
    ∃ y, inv 1 x ∧ Runs (program := program)
        (.run (.call (L := lang) Op.store (.lit (0, 0, 0))) () ((), x) .halt)
        (.done true () ((), y) .halt) ∧ inv 1 y ∧ y.mem 0 = .cap c ∧ y.pc.cursor = 1 := by
  intro c x
  obtain ⟨y, pre, ok, _, cell, pc⟩ := alias_example
  obtain ⟨n, run⟩ := simulate ok
  exact ⟨y, pre, ⟨n, run⟩, returns pre run, cell, pc⟩

private theorem take_regs {tail : List Resource} {k : List Resource → Prop}
    (no : Resource.regs ∉ tail) (hit : takeChunk .regs (.regs :: tail) k) : k tail := by
  obtain ⟨l, _, t, eq, rfl, ok⟩ := hit
  cases l with
  | nil => cases eq; exact ok
  | cons =>
    have h := (List.cons.inj eq).2
    exact False.elim (no (by rw [h]; simp))

/-- §6.3, p. 26. Removing the ghost call prevents the write from finding
the new capability's safety fact, even though no machine instruction changed. -/
theorem missing_move {solve : Solver} (ok : Pointwise.Spec solve) :
    ¬ (VC solve (spec .store) (withLemma (.ret (.lit ())))).sat () := by
  intro sat
  let c : Cap := ⟨.rw, 0, 1, 0⟩
  obtain ⟨rb, _, _, first⟩ :=
    symbolic_sound ok _ _ sat (0, 1, 1) (holds_nil _)
  obtain ⟨rs, _, _, second⟩ :=
    take_regs (tail := [.pc]) (by simp) first c () (holds_nil _)
  obtain ⟨a, same, _, third⟩ :=
    take_regs (tail := [.safe (.cap c), .pc]) (by simp) second (.num 0) () (holds_nil _)
  have he : (c.move 1, Word.num 0) = a := same
  subst a
  obtain ⟨l, _, r, eq, rfl, _⟩ := third
  have m : Resource.safe (.cap (c.move 1)) ∈ [.regs, .safe (.num 0), .safe (.cap c), .pc] := by
    change [Resource.regs, .safe (.num 0), .safe (.cap c), .pc] =
      l ++ .safe (.cap (c.move 1)) :: r at eq
    rw [eq]
    simp
  simp [c, Cap.move] at m

end Papers.katamaran.MinimalCaps.StoreVC
