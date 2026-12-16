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

public import Papers.katamaran.Shallow

public section

namespace Papers.katamaran.MinimalCaps

/-!
§6.3 and Fig. 21. Use separate resources for the PC and each general register.
The shared invariant on accessible memory is interpreted at every finite dereference
depth. This sequential model allows cycles. It makes the cursor lemma and the foreign
write obligation explicit without an assumption that either preserves the final triple.

The v3 artifact, case_study/MinimalCaps, disambiguates details omitted by Fig. 21.
Base.v gives the four registers and three permissions. Machine.v tests permission
before bounds, includes both endpoints and treats memory as a total map.
Model.v uses a fixed live address interval and a cursor-independent interpretation.
The definitions and proofs below are an independent Lean interpretation.
-/

/-- The four general registers. -/
abbrev GPR := Fin 4

/-- No access, read-only access, or read-write access. -/
inductive Permission where
  | denied
  | read
  | rw
  deriving DecidableEq

/-- A capability can have a cursor outside its interval. Dereferencing checks it. -/
structure Cap where
  /-- Access permission. -/
  perm : Permission
  /-- Inclusive lower bound. -/
  lo : Int
  /-- Inclusive upper bound. -/
  hi : Int
  /-- Current address. -/
  cursor : Int

/-- Register and memory contents. -/
inductive Word where
  | num (i : Int)
  | cap (c : Cap)

/-- The foreign memory interface is a map on integer addresses. -/
abbrev Memory := Int → Word

/-- The PC has capability type. General registers may also contain integers. -/
structure State where
  /-- Program counter. -/
  pc : Cap
  /-- General register file. -/
  regs : GPR → Word
  /-- Shared memory. -/
  mem : Memory

/-- The cursor may change while the authority and bounds stay fixed. -/
@[expose] def Cap.move (c : Cap) (offset : Int) : Cap :=
  { c with cursor := c.cursor + offset }

/-- Both endpoints of the memory interval are included. -/
@[expose] def inBounds (c : Cap) (a : Int) : Prop := c.lo ≤ a ∧ a ≤ c.hi

/-- The concrete address space consists of the first `size` nonnegative addresses. -/
@[expose] def live (size : Nat) (a : Int) : Prop := 0 ≤ a ∧ a < (size : Int)

/-- At positive depth, a readable nonempty interval must be live and every word
in it must itself be safe one level lower. Integers need no resources. -/
@[expose] def safeAt (size : Nat) (μ : Memory) : Nat → Word → Prop
  | 0, _ => True
  | _ + 1, .num _ => True
  | n + 1, .cap c =>
    c.perm ≠ .denied → c.lo ≤ c.hi →
      live size c.lo ∧ live size c.hi ∧ ∀ a, inBounds c a → safeAt size μ n (μ a)

/-- The value predicate V in Fig. 21. -/
@[expose] def V (size : Nat) (μ : Memory) (w : Word) : Prop :=
  ∀ n, safeAt size μ n w

variable {size : Nat} {μ : Memory} {c : Cap} {w : Word} {a : Int}

/-- The ghost lemma of Fig. 21. The new cursor need not lie inside the interval. -/
theorem move_cursor (h : V size μ (.cap c)) (offset : Int) :
    V size μ (.cap c) ∧ V size μ (.cap (c.move offset)) := by
  refine ⟨h, ?_⟩
  intro n
  cases n with
  | zero => trivial
  | succ n => exact h (n + 1)

/-- Access to a safe readable capability yields a live address and a safe word. -/
theorem access (h : V size μ (.cap c)) (r : c.perm ≠ .denied)
    (b : inBounds c a) : live size a ∧ V size μ (μ a) := by
  have ord := Int.le_trans b.1 b.2
  obtain ⟨lo, hi, _⟩ := h 1 r ord
  exact ⟨⟨Int.le_trans lo.1 b.1, Int.lt_of_le_of_lt b.2 hi.2⟩,
    fun n => (h (n + 1) r ord).2.2 a b⟩

/-- A foreign memory write changes exactly one cell. -/
@[expose] def put (μ : Memory) (a : Int) (v : Word) : Memory :=
  fun i => if i = a then v else μ i

/-- Writing a safe value preserves every existing V, even for an aliased cell
or a capability whose interval contains the cell being overwritten. -/
theorem write_preserves (hv : V size μ w) (a : Int) {x : Word} (hx : V size μ x) :
    V size (put μ a w) x := by
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    cases x with
    | num => trivial
    | cap c =>
      intro r ord
      obtain ⟨lo, hi, _⟩ := hx (n + 1) r ord
      refine ⟨lo, hi, ?_⟩
      intro i h
      apply ih
      unfold put
      split
      · exact hv
      · exact (access hx r h).2

/-- The PC and the four general registers use distinct ownership tokens. -/
inductive Slot where
  | pc
  | gpr (r : GPR)

/-- An assertion on owned registers, with a shared interpretation of memory. -/
abbrev Assertion := (Slot → Prop) → Prop

/-- Full ownership splits into disjoint fragments. -/
@[expose] def separated (p q : Assertion) : Prop :=
  ∃ l r, (∀ i, l i ∨ r i) ∧ (∀ i, l i → ¬r i) ∧ p l ∧ q r

/-- The displayed precondition and postcondition. The PC and all general
registers each have one owner. The safety facts themselves can be reused. -/
@[expose] def inv (size : Nat) (s : State) : Prop :=
  separated
    (fun l => l .pc ∧ ∃ p, s.pc = p ∧ V size s.mem (.cap p))
    (fun r => ∀ i, r (.gpr i) ∧ ∃ v, s.regs i = v ∧ V size s.mem v)

/-- Open and close the register resources without any distinctness requirement
on the registers named by the instruction. -/
theorem inv_iff {s : State} :
    inv size s ↔ V size s.mem (.cap s.pc) ∧ ∀ r, V size s.mem (s.regs r) := by
  constructor
  · rintro ⟨_, _, _, _, ⟨_, p, hp, hp'⟩, regs⟩
    refine ⟨hp.symm ▸ hp', ?_⟩
    intro r
    obtain ⟨_, v, hv, hv'⟩ := regs r
    exact hv.symm ▸ hv'
  · rintro ⟨safePC, safeRegs⟩
    exact ⟨(· = .pc), (· ≠ .pc), fun i => by cases i <;> simp,
      fun _ h hn => hn h, ⟨rfl, _, rfl, safePC⟩,
      fun r => ⟨(by intro e; cases e), _, rfl, safeRegs r⟩⟩

/-- Only these three operations can reject the store. -/
inductive Fault where
  | expectedCap
  | permission
  | bounds

/-- Read a general register as a capability, failing on a numeric word. -/
@[expose] def readRegCap (s : State) (rb : GPR) : Except Fault Cap :=
  match s.regs rb with
  | .num _ => .error .expectedCap
  | .cap base => .ok base

/-- A write requires RW and an in-bounds cursor. -/
@[expose] def writeMem (μ : Memory) (c : Cap) (v : Word) : Except Fault Memory :=
  if c.perm = .rw then
    if c.lo ≤ c.cursor ∧ c.cursor ≤ c.hi then .ok (put μ c.cursor v)
    else .error .bounds
  else .error .permission

/-- Advance the PC after a successful write, without a fetch or bounds test. -/
@[expose] def updatePC (s : State) : State := { s with pc := s.pc.move 1 }

/-- The body of Fig. 21 in execution order. The ghost move_cursor invocation
sits after the source read and has no dynamic effect. -/
@[expose] def store (s : State) (rs rb : GPR) (immediate : Int) : Except Fault (Bool × State) :=
  match readRegCap s rb with
  | .error e => .error e
  | .ok base =>
    let dest := base.move immediate
    let value := s.regs rs
    match writeMem s.mem dest value with
    | .error e => .error e
    | .ok μ' => .ok (true, updatePC { s with mem := μ' })

variable {s t : State} {rs rb : GPR} {offset : Int} {b : Bool}

/-- A non-capability in the base register fails before the memory operation. -/
theorem read_failure {i : Int} (h : s.regs rb = .num i) :
    store s rs rb offset = .error .expectedCap := by
  simp [store, readRegCap, h]

/-- The permission check has priority over the bounds check. -/
theorem denied_write (h : s.regs rb = .cap c) (p : c.perm ≠ .rw) :
    store s rs rb offset = .error .permission := by
  simp [store, readRegCap, h, writeMem, Cap.move, p]

/-- A writable capability still fails outside the inclusive interval. -/
theorem outside (h : s.regs rb = .cap c) (p : c.perm = .rw)
    (bad : ¬inBounds c (c.cursor + offset)) :
    store s rs rb offset = .error .bounds := by
  unfold inBounds at bad
  simp [store, readRegCap, h, writeMem, Cap.move, p, bad]

/-- Exactly characterize successful paths and their result. -/
theorem store_ok :
    store s rs rb offset = .ok (b, t) ↔
      ∃ base, s.regs rb = .cap base ∧ base.perm = .rw ∧
        inBounds base (base.cursor + offset) ∧ b = true ∧
        t = updatePC { s with mem := put s.mem (base.cursor + offset) (s.regs rs) } := by
  cases h : s.regs rb with
  | num i => simp [read_failure (rs := rs) (offset := offset) h]
  | cap base =>
    by_cases p : base.perm = .rw
    · by_cases bound : base.lo ≤ base.cursor + offset ∧ base.cursor + offset ≤ base.hi
      · simp [store, readRegCap, writeMem, h, p, inBounds, Cap.move, bound, eq_comm]
      · simp [outside (rs := rs) h p bound, inBounds, bound]
    · simp [denied_write (rs := rs) (offset := offset) h p, p]

/-- Fig. 21, strengthened with the result flag and safety of the address
and stored word. No hypothesis rules out rs = rb. -/
theorem store_safe (pre : inv size s) (run : store s rs rb offset = .ok (b, t)) :
    inv size t ∧ b = true ∧ ∃ addr, live size addr ∧ t.mem addr = s.regs rs ∧
      V size t.mem (t.mem addr) := by
  obtain ⟨base, read, perm, bound, rfl, rfl⟩ := store_ok.mp run
  obtain ⟨pcSafe, regsSafe⟩ := inv_iff.mp pre
  have baseSafe := regsSafe rb
  rw [read] at baseSafe
  have valueSafe := regsSafe rs
  have destSafe := (move_cursor baseSafe offset).2
  have readable : (base.move offset).perm ≠ .denied := by
    change base.perm ≠ .denied
    rw [perm]
    intro e
    cases e
  have addr := (access destSafe readable (a := base.cursor + offset) bound).1
  have memPC := write_preserves valueSafe (base.cursor + offset) pcSafe
  refine ⟨inv_iff.mpr ⟨(move_cursor memPC 1).2,
    fun r => write_preserves valueSafe _ (regsSafe r)⟩, rfl, _, addr, ?_, ?_⟩
  · simp [updatePC, put]
  · have hv := write_preserves valueSafe (base.cursor + offset) valueSafe
    simpa [updatePC, put] using hv

/-- A successful store with rs = rb that creates a cycle in memory. The PC
moves beyond its bound, which matters only on a subsequent access. -/
theorem alias_example :
    let base : Cap := ⟨.rw, 0, 0, 0⟩
    let x : State := ⟨base, fun _ => .cap base, fun _ => .num 0⟩
    ∃ y, inv 1 x ∧ store x 0 0 0 = .ok (true, y) ∧ inv 1 y ∧
      y.mem 0 = .cap base ∧ y.pc.cursor = 1 := by
  intro base x
  have safe : V 1 x.mem (.cap base) := by
    intro n
    cases n with
    | zero => trivial
    | succ n =>
      intro _ _
      refine ⟨by unfold live; decide, by unfold live; decide, fun _ _ => ?_⟩
      cases n <;> trivial
  have pre : inv 1 x := inv_iff.mpr ⟨safe, fun _ => safe⟩
  let y := updatePC { x with mem := put x.mem 0 (.cap base) }
  have run : store x 0 0 0 = .ok (true, y) := rfl
  exact ⟨y, pre, run, (store_safe pre run).1, rfl, rfl⟩

end Papers.katamaran.MinimalCaps
