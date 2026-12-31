module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rules

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Counter

/-- The expression destination is distinct from the two cells used by both tests. -/
inductive Cell where
  /-- A heap field in the allocation example, x in the second test. -/
  | x
  /-- The object's created bit in the first test, independent variable y in the second. -/
  | y
  /-- The expression assignment target. -/
  | dest
  deriving DecidableEq

/-- A concrete state. -/
abbrev Mem := Store Cell Bool

/-- No block or loop labels are in scope. Unlabeled abrupt completions remain. -/
abbrev Spec := Contract Empty Empty Cell Bool

/-- Statements and expressions agree on the two observed cells. -/
abbrev Exit := EndState Empty Empty Mem Bool

/-- Either a statement or an expression of the Boolean object-language type. -/
abbrev Form := Kind Unit

/-- A normally completing, total contract. -/
def normal (w r : Region Cell) (post : Mem → Prop) : Spec where
  frame := w
  must _ := false
  subset := by intro l h; contradiction
  reads := r
  total := true
  pre _ _ := False
  mutex := by intro _ _ _ h; contradiction
  post _ t := post t.mem

/-- A single unbranched implementation giving a Boolean result. -/
def concrete (targets : List Cell) (f : Mem → Mem) : Program Empty Empty Cell Bool where
  run s := some ⟨none, f s, true, none⟩
  paths p := p = targets

/-- Characterize the normal implementations used below against all Appendix A conditions. -/
theorem instanceOfNormal (live : Mem → Region Cell) (k : Form) (w r : Region Cell)
    (post : Mem → Prop) (targets : List Cell) (f : Mem → Mem)
    (hw : ∀ s l, live s l = true → w l = false → f s l = s l)
    (hr : ∀ s s', Agree r s s' → Agree w (f s) (f s'))
    (hp : ∀ s, post (f s)) :
    Represents live k (normal w r post) (concrete targets f) := by
  refine ⟨?_, ?_, ?_, fun _ s => ⟨_, rfl⟩, ?_⟩
  · intro s t ht
    cases Option.some.inj ht
    exact hw s
  · intro l h
    cases h
  · intro s s' agr test
    have e := agree_iff.mp (hr s s' agr)
    cases k <;> simp [concrete, observe, normal, e]
  · intro s t ht m matchMode _
    cases Option.some.inj ht
    cases m with
    | none => exact ⟨rfl, hp s⟩
    | some a => exact False.elim ((matchMode a).mp rfl)

/-- Inactive prefix and remaining context observing just a normal result. -/
def context : Context Empty Empty Cell Bool := fun t s =>
  match t.mode with
  | none => some s
  | some _ => none

/-- No labels occur in either context. -/
def tests (k : Form) : List (Abrupt Empty Empty) := order k [] []

/-- The expression assignment has no effect on x. -/
theorem untouched (k : Form) (t : Exit) : resume k .dest t .x = t.mem .x := by
  cases k <;> cases h : t.mode <;> simp [resume, h, applyPatch, write]

/-- Only x can be a field of a previously uncreated object. -/
def live (s : Mem) : Region Cell
  | .x => s .y
  | _ => true

/-- Start with every bit clear. -/
def zero : Mem := fun _ => false

/-- Allocate when absent, setting the fresh field. Otherwise leave that field alone. -/
def allocation (s : Mem) : Mem
  | .x => if s .y then s .x else true
  | .y => true
  | .dest => s .dest

/-- Only the created bit is explicitly in the frame. The footprint is unrestricted. -/
def fresh : Spec := normal (fun l => decide (l = .y)) (fun _ => true) (fun _ => True)

theorem allocates (k : Form) : Represents live k fresh (concrete [.x, .y] allocation) := by
  apply instanceOfNormal
  · intro s l h w
    cases l with
    | x => exact ite_eq_left h
    | y => contradiction
    | dest => rfl
  · intro s r agr
    have e : s = r := funext fun l => agr l rfl
    subst r
    exact fun _ _ => rfl
  · exact fun _ => trivial

/-- The fresh field may change in a legal instance. Definition 12(1) forbids any
corresponding interpretation in the premise. This works for both Figures 3 and 4. -/
theorem freshGap (k : Form) :
    ¬CoversConclusion live k .dest fresh (tests k) (· = zero) context := by
  let t : Exit := ⟨none, allocation zero, true, none⟩
  intro claim
  have input : abstractMeaning (conclusion live k .dest fresh (· = zero) context)
      (resume k .dest t) := ⟨zero, concrete [.x, .y] allocation, (), allocates k, rfl, rfl⟩
  obtain ⟨z, s, hs, _, ht⟩ := claim _ input
  change s = zero at hs
  subst s
  have f := generateFrame fresh z (tests k) zero (l := .x) rfl
  let u := generate fresh z (tests k) zero
  change context u (resume k .dest u) = some (resume k .dest t) at ht
  unfold context at ht
  cases h : u.mode <;> rw [h] at ht
  · have e := congrFun (Option.some.inj ht) Cell.x
    rw [untouched, untouched] at e
    change u.mem .x = true at e
    exact Bool.false_ne_true (f.symm.trans e)
  · contradiction

/-- Specialization of the heap disjunction on p. 52 lines 31–36 to the
single field x of this object. The creation bit y is already assignable. -/
def tacletField (nonnull : Bool) (s t : Mem) : Prop :=
  fresh.frame .x = true ∨ (nonnull = true ∧ s .y = false) ∨ t .x = s .x

/-- The Appendix C side condition admits this change on a non-null,
previously uncreated object. The abstract updates constrained by Definition 12
still cannot produce it. This says nothing about the taclet's implementation. -/
theorem tacletAllows :
    tacletField true zero (allocation zero) ∧ ¬tacletField false zero (allocation zero) ∧
      (∀ z : Symbols fresh, ∀ as, (generate fresh z as zero).mem .x ≠ allocation zero .x) := by
  refine ⟨.inr (.inl ⟨rfl, rfl⟩), ?_, ?_⟩
  · rintro (h | ⟨h, _⟩ | h) <;> cases h
  · intro z as
    rw [generateFrame fresh z as zero (l := .x) rfl]
    exact Bool.false_ne_true

/-- Figure 4, Theorem 1 under the literal frame clauses. -/
theorem theoremOneFrame :
    ¬CoversConclusion live (.statement : Form) .dest fresh (tests .statement) (· = zero) context :=
  freshGap .statement

/-- Figure 3, Theorem 3 under the same clauses. -/
theorem theoremThreeFrame :
    ¬CoversConclusion live (.expression ()) .dest fresh (tests (.expression ())) (· = zero)
      context := freshGap (.expression ())

/-- Both x and y now represent ordinary, always live program variables. -/
def allLive (_ : Mem) : Region Cell := fun _ => true

/-- The frame is x, the footprint empty and the normal postcondition y implies x. -/
def constant : Spec :=
  normal (fun l => decide (l = .x)) (fun _ => false) (fun s => s .y = true → s .x = true)

/-- The same single frame cell, now designated a compulsory write. -/
def compulsory : Spec :=
  { constant with must := constant.frame, subset := fun _ h => h }

/-- A marked instance of the rule with an actual legal update family. -/
def requiredSymbols : Symbols compulsory where
  marked := true
  marking _ := rfl
  flags _ _ := false
  update := fill (fun _ => true)
  legal := fillLegal _
  exception _ := none
  result _ := true

theorem requiredTag (s : Mem) :
    (terms requiredSymbols 0).must = true ∧
      (generate compulsory requiredSymbols (tests .statement) s).mem .x = true :=
  ⟨markedSlot requiredSymbols (l := .x) rfl, rfl⟩

/-- This contract is inhabited. One valid implementation always sets x. -/
def setX (s : Mem) : Mem := applyPatch (write .x true) s

theorem inhabited (k : Form) : Represents allLive k constant (concrete [.x] setX) := by
  apply instanceOfNormal
  · intro s l _ h
    cases l <;> first | rfl | contradiction
  · intro s r _ l h
    cases l <;> first | rfl | contradiction
  · exact fun _ _ => rfl

/-- Even on inputs with y false, agreement with the run at y true forces x true.
No syntactic assumption on the candidate implementation is needed. -/
theorem forced {p : Program Empty Empty Cell Bool} {k : Form}
    (hp : Represents allLive k constant p) {s : Mem} {t : Exit} (ht : p.run s = some t) :
    t.mem .x = true := by
  obtain ⟨frame, _, foot, term, behavior⟩ := hp
  let r : Mem := fun _ => true
  obtain ⟨u, hu⟩ := term rfl r
  have hy : u.mem .y = true := frame r u hu .y rfl rfl
  have ok : Matches constant r none := by
    intro a
    exact ⟨fun h => by contradiction, fun h => False.elim h⟩
  have hx : u.mem .x = true :=
    (behavior r u hu none ok (.inl (footprintNormal foot hu))).2 hy
  have e := wrappedAgree (repairNormal foot) (s := s) (r := r)
    (by intro l h; cases h) ht hu
  cases k <;> exact (congrFun (congrArg Prod.fst e) ⟨.x, rfl⟩).trans hx

/-- Definition 12 permits this single fixed, always-false function of the footprint. -/
def pointwise : Symbols constant where
  marked := false
  marking _ := rfl
  flags _ _ := false
  update := fill (fun _ => false)
  legal := fillLegal _
  exception _ := none
  result _ := false

theorem admittedHere (k : Form) :
    premise k .dest constant (tests k) (· = zero) context pointwise zero
      (resume k .dest (generate constant pointwise (tests k) zero)) := by
  have hn : (generate constant pointwise (tests k) zero).mode = none :=
    noFlags (tests k)
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i _
    exact ⟨fun h => (by cases h), fun h => False.elim h⟩
  · intro i j _ _ h
    cases h
  · intro h
    rw [hn] at h
    contradiction
  · intro h
    cases h
  · simp [context, hn]

/-- Pointwise postconditions cannot enforce the uniformity across initial states
required by Definition 9. Reuse is immaterial, since there is only one occurrence. -/
theorem precisionGap (k : Form) :
    ¬ReflectsPremise allLive k .dest constant (tests k) (· = zero) context := by
  intro h
  obtain ⟨s, p, _, hp, _, ht⟩ := h _ _ _ (admittedHere k)
  change (p.run s).bind (fun t => context t (resume k .dest t)) = _ at ht
  cases e : p.run s with
  | none => rw [e] at ht; contradiction
  | some u =>
    have hx := forced hp e
    have hn := footprintNormal hp.2.2.1 e
    rw [e] at ht
    simp [context, hn] at ht
    have he := congrFun ht Cell.x
    rw [untouched, untouched, hx] at he
    exact Bool.false_ne_true he.symm

/-- Figure 4, Theorem 2 under unrestricted Definition 12 interpretations. -/
theorem theoremTwoPointwise :
    ¬ReflectsPremise allLive (.statement : Form) .dest constant (tests .statement)
      (· = zero) context :=
  precisionGap .statement

/-- Figure 3, Theorem 4 under the same interpretation discipline. -/
theorem theoremFourPointwise :
    ¬ReflectsPremise allLive (.expression ()) .dest constant (tests (.expression ()))
      (· = zero) context := precisionGap (.expression ())

/-- Page 20, the reduced rule applied to a normal-only statement. The postcondition
has no access to exception or return registers in these two examples. -/
def simple (c : Spec) (z : Symbols c) (s t : Mem) : Prop :=
  let u := evaluate z.update (terms z) (fun _ => value c.reads) s
  s = zero ∧ c.post s ⟨none, u, false, none⟩ ∧ u = t

/-- Even the simple rule misses a fresh field update under Definition 12(1). -/
theorem simpleMiss :
    abstractMeaning (conclusion live (.statement : Form) .dest fresh (· = zero) context)
      (allocation zero) ∧ ¬∃ z s, simple fresh z s (allocation zero) := by
  refine ⟨⟨zero, concrete [.x, .y] allocation, (), allocates .statement, rfl, rfl⟩, ?_⟩
  rintro ⟨z, s, rfl, _, e⟩
  have m := generateFrame fresh z [] zero (l := .x) rfl
  exact Bool.false_ne_true (m.symm.trans (congrFun e .x))

/-- The simple rule still applies its postcondition at one input only. -/
theorem simpleExtra :
    simple constant pointwise zero zero ∧
    ¬abstractMeaning (conclusion allLive (.statement : Form) .dest constant (· = zero)
      context) zero := by
  refine ⟨⟨rfl, fun h => False.elim (Bool.false_ne_true h), ?_⟩, ?_⟩
  · funext l
    cases l <;> rfl
  · rintro ⟨s, p, _, hp, _, ht⟩
    change (p.run s).bind (fun t => context t t.mem) = some zero at ht
    cases e : p.run s with
    | none => rw [e] at ht; contradiction
    | some u =>
      have hx := forced hp e
      have hn := footprintNormal hp.2.2.1 e
      rw [e] at ht
      simp [context, hn] at ht
      exact Bool.false_ne_true ((congrFun ht .x).symm.trans hx)

end Counter

end Papers.schematic_program_proofs_with_abstract_execution
