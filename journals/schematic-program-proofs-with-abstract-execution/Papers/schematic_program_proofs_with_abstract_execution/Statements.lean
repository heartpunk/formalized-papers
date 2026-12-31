module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Reuse
public import Papers.schematic_program_proofs_with_abstract_execution.Occurrences

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace RepeatedStatement

open Counter Occurrences Reuse

/-- A frame of arity one with a single ordinary variable. -/
@[expose] def point (src : Cell) (m : Bool) : Fin 1 → Slot Cell :=
  fun _ => ⟨fun l => decide (l = src), m⟩

/-- The only possible cell correspondence between two singleton slots. -/
def pairing (src dst : Cell) (m n : Bool) :
    Pairing (point src m 0).region (point dst n 0).region where
  to _ := ⟨dst, by simp [point]⟩
  back _ := ⟨src, by simp [point]⟩
  left l := Subtype.ext (of_decide_eq_true l.property).symm
  right l := Subtype.ext (of_decide_eq_true l.property).symm

/-- Condition 2 is read as quantifying over *all* same-size replacements,
including a change of marker. Condition 3 also applies between marked slots. -/
theorem comparePoints (u : Update) (ok : Interprets u) (a : Fin 1 → Arguments spec)
    (s : Mem) (src dst : Cell) (m n : Bool) :
    u (point src m) a s src = u (point dst n) a (applyPatch (write dst (s src)) s) dst ∧
    (m = true → n = true → u (point src m) a s src = u (point dst n) a s dst) := by
  obtain ⟨⟨f, copy⟩, marked⟩ := ok.2 (point src m) (point dst n) a s 0
    (fun j ne => False.elim (ne (Subsingleton.elim j _))) ⟨pairing src dst m n⟩
  let l : {l // (point src m 0).region l = true} := ⟨src, by simp [point]⟩
  constructor
  · have e : (f.to l).val = dst := of_decide_eq_true (f.to l).property
    have h := copy l
    rw [e] at h
    exact h
  · intro hm hn
    obtain ⟨g, same⟩ := marked hm hn
    have e : (g.to l).val = dst := of_decide_eq_true (g.to l).property
    have h := same l
    rw [e] at h
    exact h

/-- The store reached when x alone is set to true. -/
@[expose] def raised : Mem := applyPatch (write .x true) zero

/-- With the empty footprint, changing only the old x cannot restore the
identity action on this pair of states under the stated reading of Condition 2. -/
theorem pinned (u : Update) (ok : Interprets u) :
    previous u raised .x = previous u zero .x := by
  let a : Fin 1 → Arguments spec := fun _ => value spec.reads zero
  have inputs : (fun _ : Fin 1 => value spec.reads raised) = a := by
    funext _ l
    exact False.elim (Bool.false_ne_true l.property)
  have same : applyPatch (write .x (raised .x)) raised = raised := by
    funext l
    cases l <;> rfl
  have copy : applyPatch (write .x (raised .y)) raised = zero := by
    funext l
    cases l <;> rfl
  have mark := (comparePoints u ok a raised .x .x false true).1
  have move := (comparePoints u ok a raised .x .y true true).2 rfl rfl
  have restore := (comparePoints u ok a raised .y .x true false).1
  rw [same] at mark
  rw [copy] at restore
  unfold previous evaluate
  rw [inputs]
  exact mark.trans (move.trans restore)

/-- No variable occurs in the empty statement. -/
@[expose] def empty : Code where
  occurs _ := false
  evaluate s := some ⟨none, s, true, none⟩
  paths := single []

/-- Empty code is permitted under the occurrence list printed on p. 49. -/
theorem allowed : Allowed .statement spec empty := by
  refine ⟨?_, ?_, ?_, fun _ _ => ⟨_, rfl⟩, ?_⟩
  · intro s t ht _ _ _
    cases Option.some.inj ht
    rfl
  · intro l h
    contradiction
  · intro s fresh test
    simp [program, empty, install, anonymize]
  · intro s t ht m condition _
    cases Option.some.inj ht
    cases m with
    | none => exact ⟨rfl, trivial⟩
    | some a => exact False.elim ((condition a).mp rfl)

/-- The stronger all-input formulation would reject this very instance. -/
theorem scopeMatters : ¬Represents allLive (.statement : Form) spec (program empty) := by
  intro h
  have eq := wrappedAgree (repairNormal h.2.2.1) (s := raised) (r := zero)
    (fun _ hf => False.elim (Bool.false_ne_true hf)) rfl rfl
  exact Bool.false_ne_true (congrFun (congrArg Prod.fst eq) ⟨.x, rfl⟩).symm

/-- The context between the two occurrences copies x to y and sets x true. -/
@[expose] def between (s : Mem) : Mem :=
  applyPatch (write .x true) (applyPatch (write .y (s .x)) s)

/-- Run one instance to normal completion. -/
@[expose] def run (p : Code) (s : Mem) : Option Mem :=
  ((program p).run s).bind fun t => context t t.mem

/-- A single syntactic substitution for both occurrences. -/
def source (p : Code) (s : Mem) : Option Mem :=
  (run p s).bind fun t => run p (between t)

theorem original : Allowed .statement spec empty ∧ source empty zero = some raised := by
  refine ⟨allowed, ?_⟩
  apply congrArg some
  funext l
  cases l <;> rfl

/-- Interpret all the generated symbols. The old update is the one from Reuse. -/
@[expose] def before : Symbols spec where
  marked := false
  marking _ := rfl
  flags _ _ := false
  update := prior ()
  legal := fillLegal _
  exception _ := none
  result _ := true

/-- Execute one generated statement with all of Figure 4's unlabeled tests. -/
abbrev gen (z : Symbols spec) := generate spec z (tests .statement)

/-- The prior application exactly realizes the actual first occurrence on this path. -/
theorem firstMatches :
    guards spec before (tests .statement) zero ∧
      (program empty).run zero = some (gen before zero) := by
  refine ⟨⟨?_, ?_, ?_, trivial⟩, ?_⟩
  · intro i _
    exact ⟨fun h => by contradiction, fun h => by contradiction⟩
  · intro i j _ _ h
    contradiction
  · intro h
    contradiction
  · have eq : zero = (gen before zero).mem := by
      funext l
      cases l <;> rfl
    change some (EndState.mk none zero true none) = some _
    exact congrArg (fun t => some (EndState.mk none t true none : Exit)) eq

/-- Definition 4 input with the old application retained and second P instantiated. -/
def pending : SES Unit (Symbols spec) Mem where
  names _ := True
  path k s := s = zero ∧ guards spec (k ⟨(), trivial⟩) (tests .statement) s ∧
    (gen (k ⟨(), trivial⟩) s).mode = none
  store k s := between (gen (k ⟨(), trivial⟩) s).mem
  pc _ := run empty

theorem earlierRun : concrK pending (fun _ => before) zero raised := by
  refine ⟨⟨rfl, firstMatches.1, rfl⟩, ?_⟩
  have h := original.2
  unfold source run at h
  rw [firstMatches.2] at h
  exact h

/-- Replacing both occurrences, allowing all symbols other than the update to vary. -/
def translated (z₁ z₂ : Symbols spec) (s t : Mem) : Prop :=
  s = zero ∧ guards spec z₁ (tests .statement) s ∧ (gen z₁ s).mode = none ∧
  premise (.statement : Form) .dest spec (tests .statement) (fun _ => True) context z₂
    (between (gen z₁ s).mem) t

theorem actualUpdate (z : Symbols spec) (s : Mem) : (gen z s).mem = previous z.update s := by
  have mark : z.marked = false := by
    have h := z.marking .x
    simpa [spec, normal] using h.symm
  unfold gen generate terms previous
  dsimp only
  rw [mark]

/-- No choice of shared interpretation suffices, even without fixing the original
choice. The saved y records the first x, so the later input really is raised. -/
theorem twoCalls (z₁ z₂ : Symbols spec) (shared : z₁.update = z₂.update)
    (s : Mem) : ¬translated z₁ z₂ s raised := by
  rintro ⟨rfl, _, _, _, _, out⟩
  let a := gen z₁ zero
  let b := gen z₂ (between a.mem)
  change context b b.mem = some raised at out
  unfold context at out
  cases hb : b.mode <;> rw [hb] at out
  · have eq := Option.some.inj out
    have saved : a.mem .x = false := by
      have h := congrFun eq Cell.y
      have keep : b.mem .y = between a.mem .y := generateFrame spec z₂ _ _ rfl
      rw [keep] at h
      exact h
    have input : between a.mem = raised := by
      funext l
      cases l with
      | x => rfl
      | y => exact saved
      | dest => exact generateFrame spec z₁ _ zero rfl
    have result : b.mem .x = a.mem .x := by
      unfold b a
      rw [actualUpdate z₂, show between (gen z₁ zero).mem = raised from input,
        pinned z₂.update z₂.legal, actualUpdate z₁, shared]
    exact Bool.false_ne_true (saved.symm.trans (result.symm.trans (congrFun eq Cell.x)))
  · contradiction

/-- A necessary residual instance of Theorem 1 in the occurrence-scoped model. -/
def ExhaustiveHere : Prop :=
  ∀ s t, concrK pending (fun _ => before) s t →
    ∃ k z u, Extends pending (fun _ => before) k ∧ z.update = (k ()).update ∧
      translated (k ()) z u t

theorem theoremOneReuse : ¬ExhaustiveHere := by
  intro h
  obtain ⟨k, z, u, _, binding, out⟩ := h _ _ earlierRun
  exact twoCalls _ _ binding.symm u out

/-- Clear two variables in the order of the parameter tuple. -/
def clear (src dst : Cell) : Program Empty Empty Cell Bool :=
  concrete [src, dst] fun s => applyPatch (write dst false) (applyPatch (write src false) s)

/-- The p. 12 statement about order cannot mean that the final value *must*
differ. Here the two identical templates are instantiated with reversed slots.
Actual assignment paths differ, while the complete resulting states agree. -/
theorem sameAfterSwap :
    let c := normal (fun l => decide (l = .x ∨ l = .y)) (fun _ => false) (fun _ => True)
    Represents allLive (.statement : Form) c (clear .x .y) ∧
      Represents allLive (.statement : Form) c (clear .y .x) ∧
      (clear .x .y).paths [.x, .y] ∧ (clear .y .x).paths [.y, .x] ∧
      ∀ s, (clear .x .y).run s = (clear .y .x).run s := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · apply instanceOfNormal
    · intro s l _ h
      cases l <;> first | rfl | contradiction
    · intro s t _ l h
      cases l <;> first | rfl | contradiction
    · exact fun _ => trivial
  · apply instanceOfNormal
    · intro s l _ h
      cases l <;> first | rfl | contradiction
    · intro s t _ l h
      cases l <;> first | rfl | contradiction
    · exact fun _ => trivial
  · intro s
    apply congrArg (fun t => some (EndState.mk none t true none : Exit))
    funext l
    cases l <;> rfl

end RepeatedStatement

end Papers.schematic_program_proofs_with_abstract_execution
