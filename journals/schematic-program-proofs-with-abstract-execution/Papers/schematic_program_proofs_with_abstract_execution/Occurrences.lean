module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


public import Papers.schematic_program_proofs_with_abstract_execution.Countermodels

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Occurrences

open Counter

/-- Only the ordinary variables occurring in the code are inputs and outputs of
its evaluator. No free-variable locality law needs to be assumed. -/
structure Projected (B C L V : Type) where
  /-- Syntactic support, including assignment targets. -/
  occurs : Region L
  /-- Execution over the projection onto the occurring cells. -/
  evaluate : Store {cell // occurs cell = true} V →
    Option (EndState B C (Store {cell // occurs cell = true} V) V)
  /-- CFG paths as in Program. Neither precision example requires compulsory writes. -/
  paths : Ensemble (List L)

/-- Ordinary Boolean variables in the precision and reuse tests. -/
abbrev Code := Projected Empty Empty Cell Bool

variable {B C L V : Type}

/-- Install the result in the original environment, retaining every other cell. -/
def install (p : Projected B C L V) (s : Store L V)
    (t : EndState B C (Store {cell // p.occurs cell = true} V) V) :
    EndState B C (Store L V) V :=
  ⟨t.mode, fun cell => if h : p.occurs cell = true then t.mem ⟨cell, h⟩ else s cell,
    t.result, t.exc⟩

/-- Extend execution to a whole ordinary-variable environment. -/
def program (p : Projected B C L V) : Program B C L V where
  run s := (p.evaluate (value p.occurs s)).map (install p s)
  paths := p.paths

/-- The simultaneous update on page 49 for ordinary variables. A fresh value
is used only for an occurring variable outside the accessible set. -/
def vary (p : Code) (c : Spec) := anonymize (fun _ => false) p.occurs c

/-- Restrict p. 49 to the ordinary variables in this candidate. -/
def LocalFootprint (k : Form) (c : Spec) (p : Code) : Prop :=
  FootprintClause (fun _ => false) p.occurs k c (program p)

/-- Appendix A for the three ordinary variables of the precision witness. -/
def Allowed (k : Form) (c : Spec) (p : Code) : Prop :=
  ScopedRepresents allLive (fun _ => false) p.occurs k c (program p)

theorem ofRepresentation {k : Form} {c : Spec} {p : Code}
    (h : Represents allLive k c (program p)) : Allowed k c p :=
  toScoped h _ _

/-- An implementation whose sole occurrence is x. -/
def alwaysSet : Code where
  occurs l := decide (l = .x)
  evaluate _ := some ⟨none, fun _ => true, true, none⟩
  paths := single [.x]

theorem allowedExample (k : Form) : Allowed k constant alwaysSet := by
  apply ofRepresentation
  have same : program alwaysSet = concrete [.x] setX := by
    have store : ∀ s : Mem,
        (fun cell : Cell => if _ : alwaysSet.occurs cell = true then true else s cell) =
          setX s := by
      intro s
      funext cell
      cases cell <;> rfl
    have runs : (program alwaysSet).run = (concrete [.x] setX).run := by
      funext s
      exact congrArg (fun t => some (⟨none, t, true, none⟩ : Exit)) (store s)
    exact congrArg (fun run => Program.mk run (single [.x])) runs
  rw [same]
  exact inhabited k

theorem localNormal {k : Form} {c : Spec} {p : Code}
    (h : LocalFootprint k c p) {s : Mem} {t : Exit} (ht : (program p).run s = some t) :
    t.mode = none := by
  exact clauseNormal h ht

/-- If y does not occur then changing y cannot change the result at x.
This follows from projection and reinstallation, even when x itself is absent. -/
theorem absent {p : Code} {s : Mem} {t u : Exit}
    (missing : p.occurs .y = false) (ht : (program p).run s = some t)
    (hu : (program p).run (applyPatch (write .y true) s) = some u) :
    t.mem .x = u.mem .x := by
  have agree : value p.occurs (applyPatch (write .y true) s) = value p.occurs s := by
    apply agree_iff.mp
    intro l hl
    cases l with
    | x => rfl
    | dest => rfl
    | y => rw [missing] at hl; contradiction
  simp only [program, agree] at ht hu
  cases e : p.evaluate (value p.occurs s) with
  | none => rw [e] at ht; contradiction
  | some r =>
    rw [e] at ht hu
    cases Option.some.inj ht
    cases Option.some.inj hu
    rfl

/-- All occurrence sets, even when the postcondition mentions a context
variable y absent from the candidate program. -/
theorem forcedLocally {p : Code} {k : Form} (h : Allowed k constant p)
    {s : Mem} {t : Exit} (ht : (program p).run s = some t) : t.mem .x = true := by
  obtain ⟨frame, _, foot, term, behavior⟩ := h
  let r := applyPatch (write .y true) s
  obtain ⟨u, hu⟩ := term rfl r
  have hy : u.mem .y = true := frame r u hu .y rfl rfl
  have matched : Matches constant r none := by
    intro a
    exact ⟨fun h => (by contradiction), fun h => False.elim h⟩
  have hx : u.mem .x = true :=
    (behavior r u hu none matched (.inl (localNormal foot hu))).2 hy
  cases y : p.occurs .y with
  | false => exact (absent y ht hu).trans hx
  | true =>
    have changed : vary p constant s r = r := by
      funext l
      cases l with
      | y => simp [vary, anonymize, y, constant, normal]
      | x => simp [vary, anonymize, r, applyPatch, write]
      | dest => simp [vary, anonymize, r, applyPatch, write]
    have test := foot s r (fun v => v.1 ⟨.x, rfl⟩ = true)
    unfold vary at changed
    rw [changed] at test
    have answer := test.mpr (fun w hw _ => by
      cases Option.some.inj (hw.symm.trans hu)
      cases k <;> exact hx) t ht
    cases k <;> exact answer

/-- Repeating the precision question with only the p. 49 anonymizations. -/
def Reflects (k : Form) : Prop :=
  ∀ z s t, premise k .dest constant (tests k) (· = zero) context z s t →
    ∃ p r, Allowed k constant p ∧ r = zero ∧
      ((program p).run r).bind (fun u => context u (resume k .dest u)) = some t

/-- A pointwise result still has no representative in any occurring-variable set. -/
theorem precisionLocal (k : Form) : ¬Reflects k := by
  intro h
  obtain ⟨p, s, allowed, _, result⟩ := h _ _ _ (admittedHere k)
  cases e : (program p).run s with
  | none => rw [e] at result; contradiction
  | some t =>
    have hx := forcedLocally allowed e
    have hm := localNormal allowed.2.2.1 e
    rw [e] at result
    simp [context, hm] at result
    have bad := congrFun result Cell.x
    rw [untouched, untouched, hx] at bad
    exact Bool.false_ne_true bad.symm

/-- The reduced statement rule on page 20 permits the same pointwise result. -/
theorem simpleLocal :
    simple constant pointwise zero zero ∧
    ¬∃ p s, Allowed .statement constant p ∧
      ((program p).run s).bind (fun t => context t t.mem) = some zero := by
  refine ⟨simpleExtra.1, ?_⟩
  rintro ⟨p, s, allowed, result⟩
  cases e : (program p).run s with
  | none => rw [e] at result; contradiction
  | some t =>
    have hx := forcedLocally allowed e
    have hm := localNormal allowed.2.2.1 e
    rw [e] at result
    simp [context, hm] at result
    exact Bool.false_ne_true ((congrFun result Cell.x).symm.trans hx)

end Occurrences

end Papers.schematic_program_proofs_with_abstract_execution
