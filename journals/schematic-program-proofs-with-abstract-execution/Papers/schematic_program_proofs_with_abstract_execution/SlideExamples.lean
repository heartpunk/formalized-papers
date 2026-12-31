module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Slide
public import Papers.schematic_program_proofs_with_abstract_execution.Occurrences

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Slide

variable {L V B C : Type}

/-- All locations in these examples are externally visible program variables. -/
def variables (_ : Store L V) : Region L := fun _ => true

/-- Preserve the reason and both payload registers on every abrupt exit.
The divergence default is unreachable for a total represented implementation. -/
def asAction (p : Program B C L V) : Action L V (Abrupt B C × V × Option V) := fun s =>
  match p.run s with
  | some t => (t.mode.map (fun mode => (mode, t.result, t.exc)), t.mem)
  | none => (none, s)

/-- Relate the actual representation formula to the hypotheses of Slide Statements.
The asymmetric footprint box forces the absence of abrupt exits. -/
theorem effectsOfRepresentation {c : Contract B C L V} {p : Program B C L V}
    (rep : Represents variables (.statement : Kind Unit) c p) (total : c.total = true) :
    Effects (asAction p) c.frame c.reads ∧ ∀ s, (asAction p s).1 = none := by
  obtain ⟨frame, _, footprint, terminates, _⟩ := rep
  have normal (s : Store L V) : (asAction p s).1 = none := by
    obtain ⟨t, e⟩ := terminates total s
    simp [asAction, e, footprintNormal footprint e]
  refine ⟨⟨?_, ?_⟩, normal⟩
  · intro s l outside
    obtain ⟨t, e⟩ := terminates total s
    simpa [asAction, e] using frame s t e l rfl outside
  · intro s r agree
    refine ⟨(normal s).trans (normal r).symm, ?_⟩
    obtain ⟨t, ht⟩ := terminates total s
    obtain ⟨u, hu⟩ := terminates total r
    have h := wrappedAgree (repairNormal footprint) agree ht hu
    simp only [asAction, ht, hu]
    exact agree_iff.mpr (congrArg Prod.fst h)

/-- Example 4 for the stronger all-input version of the footprint clause.
See scopedSwap for the occurrence list actually printed in Appendix A. -/
theorem representedSwap {c d : Contract B C L V} {p q : Program B C L V}
    (hp : Represents variables (.statement : Kind Unit) c p)
    (hq : Represents variables (.statement : Kind Unit) d q)
    (tp : c.total = true) (tq : d.total = true)
    (ww : Apart c.frame d.frame) (wr : Apart c.frame d.reads) (rw : Apart d.frame c.reads)
    (r : Region L) (s : Store L V) :
    obligation (some (result r (seq (asAction p) (asAction q) s)))
      (some (result r (seq (asAction q) (asAction p) s))) (fun l t => l.2 = t.2) := by
  obtain ⟨ep, np⟩ := effectsOfRepresentation hp tp
  obtain ⟨eq, nq⟩ := effectsOfRepresentation hq tq
  exact exampleFour ep eq ww wr rw r s (np s) (nq s)

open Occurrences

/-- Permit untouched cells of an overdeclared frame to retain their old values.
A disjoint frame cannot alter these inputs. -/
def inputs (c : Contract B C L V) : Region L := fun l => c.reads l || c.frame l

/-- Use precisely p. 49's occurrence-scoped anonymization. For absent variables
the evaluator never sees the input and installation preserves the caller's cell. -/
theorem scopedEffects {c : Contract B C L V} {p : Projected B C L V}
    (rep : ScopedRepresents variables (fun _ => false) p.occurs (.statement : Kind Unit)
      c (program p)) (total : c.total = true) :
    Effects (asAction (program p)) c.frame (inputs c) ∧
      ∀ s, (asAction (program p) s).1 = none := by
  obtain ⟨frame, _, foot, term, _⟩ := rep
  have normal (s : Store L V) : (asAction (program p) s).1 = none := by
    obtain ⟨t, e⟩ := term total s
    simp [asAction, e, clauseNormal foot e]
  refine ⟨⟨?_, ?_⟩, normal⟩
  · intro s l outside
    obtain ⟨t, e⟩ := term total s
    simpa [asAction, e] using frame s t e l rfl outside
  · intro s r agree
    refine ⟨(normal s).trans (normal r).symm, ?_⟩
    let fresh := anonymize (fun _ => false) p.occurs c s r
    have same : value p.occurs fresh = value p.occurs r := by
      apply agree_iff.mp
      intro l hl
      cases h : c.reads l with
      | false => simp [fresh, anonymize, hl, h]
      | true => simpa [fresh, anonymize, h] using agree l (by simp [inputs, h])
    obtain ⟨t, ht⟩ := term total s
    obtain ⟨u, hu⟩ := term total r
    obtain ⟨v, hv⟩ := term total fresh
    have matched : value c.frame t.mem = value c.frame v.mem := by
      apply (foot s r (fun z => value c.frame t.mem = z.1)).mp _ v hv (clauseNormal foot hv)
      intro z hz
      cases Option.some.inj (ht.symm.trans hz)
      rfl
    simp only [asAction, ht, hu]
    intro l hl
    refine (agree_iff.mpr matched l hl).trans ?_
    simp only [program, same] at hu hv
    cases e : p.evaluate (value p.occurs r) with
    | none => rw [e] at hu; contradiction
    | some w =>
      rw [e] at hu hv
      cases Option.some.inj hu
      cases Option.some.inj hv
      have keep : fresh l = r l := by
        have eq := agree l (by simp [inputs, hl])
        simp [fresh, anonymize, eq]
      simp [install, keep]

/-- Example 4 in the occurrence-scoped ordinary-variable model. Retaining abrupt
payloads in result costs nothing because the printed boxes force normal exits. -/
theorem scopedSwap {c d : Contract B C L V} {p q : Projected B C L V}
    (hp : ScopedRepresents variables (fun _ => false) p.occurs (.statement : Kind Unit)
      c (program p))
    (hq : ScopedRepresents variables (fun _ => false) q.occurs (.statement : Kind Unit)
      d (program q))
    (tp : c.total = true) (tq : d.total = true)
    (ww : Apart c.frame d.frame) (wr : Apart c.frame d.reads) (rw : Apart d.frame c.reads)
    (r : Region L) (s : Store L V) :
    let a := asAction (program p)
    let b := asAction (program q)
    obligation (some (result r (seq a b s))) (some (result r (seq b a s))) Eq := by
  obtain ⟨ep, np⟩ := scopedEffects hp tp
  obtain ⟨eq, nq⟩ := scopedEffects hq tq
  have ad : Apart c.frame (inputs d) := by
    intro l h
    simp [inputs, ww l h, wr l h]
  have cb : Apart d.frame (inputs c) := by
    intro l h
    have away : c.frame l = false := by
      cases e : c.frame l with
      | true => exact False.elim (Bool.false_ne_true ((ww l e).symm.trans h))
      | false => rfl
    simp [inputs, away, rw l h]
  have e := swap ep eq ww ad cb r s (fun h => (h (np s)).elim) (fun h => (h (nq s)).elim)
  intro _ _ _ _ x y
  exact ⟨_, _, test x, test y, e⟩

/-- Change only the second box in Appendix A to catch all exits as well. -/
def WrappedInstance (c : Contract B C L V) (p : Program B C L V) : Prop :=
  FrameFor variables c p ∧ HasToFor c p ∧ WrappedFootprint (.statement : Kind Unit) c p ∧
  TerminationFor c p ∧ BehaviorFor c p

/-- A single variable and no labels suffice for the abrupt branch. -/
abbrev Tiny := Contract Empty Empty Unit Bool

/-- P always throws. Q never throws and sets the observable cell. -/
def tiny (fails : Bool) : Tiny where
  frame _ := !fails
  must _ := false
  subset := by intro _ h; contradiction
  reads _ := false
  total := true
  pre i _ := fails = true ∧ i = .exception
  mutex := fun _ _ _ h g => h.2.trans g.2.symm
  post _ _ := True

/-- Constant exception payload for P. Q assigns the sole program variable. -/
def tinyProgram (fails : Bool) : Program Empty Empty Unit Bool where
  run s := if fails then some ⟨some .exception, s, false, some true⟩
    else some ⟨none, fun _ => true, false, none⟩
  paths := single (if fails then [] else [()])

theorem tinyLegal (b : Bool) : WrappedInstance (tiny b) (tinyProgram b) := by
  refine ⟨?_, (by intro _ h; cases h), ?_, ?_, ?_⟩
  · intro s t e l _ outside
    cases b with
    | true => cases Option.some.inj e; rfl
    | false => contradiction
  · intro s r _ test
    cases b with
    | false => simp [tinyProgram, observe]
    | true =>
      have empty : value (tiny true).frame s = value (tiny true).frame r := by
        apply agree_iff.mp
        intro l h
        contradiction
      simp [tinyProgram, observe, empty]
  · intro _ s
    cases b <;> exact ⟨_, rfl⟩
  · intro s t e mode fits _
    cases b with
    | true =>
      cases Option.some.inj e
      exact ⟨((fits .exception).mpr ⟨rfl,rfl⟩).symm, trivial⟩
    | false =>
      cases Option.some.inj e
      cases mode with
      | none => exact ⟨rfl, trivial⟩
      | some a => exact False.elim (Bool.false_ne_true (((fits a).mp rfl).1))

/-- Listing 4 does not impose Figure 1's relevance condition. Once abrupt
completion is possible the printed disjointness and mutex tests all hold here,
but even the existential proof obligation is false. -/
theorem wrappedSwapFails :
    let p := tiny true
    let q := tiny false
    let left := asAction (tinyProgram true)
    let right := asAction (tinyProgram false)
    let all := fun _ : Unit => true
    let zero := fun _ : Unit => false
    WrappedInstance p (tinyProgram true) ∧ WrappedInstance q (tinyProgram false) ∧
      Apart p.frame q.frame ∧ Apart p.frame q.reads ∧ Apart q.frame p.reads ∧
      (∀ a b s, p.pre a s → ¬q.pre b s) ∧
      ¬obligation (some (result all (seq left right zero)))
        (some (result all (seq right left zero))) (fun l t => l.2 = t.2) := by
  refine ⟨tinyLegal _, tinyLegal _, (by intro _ h; cases h), fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ h => Bool.false_ne_true h.1, ?_⟩
  intro h
  obtain ⟨l, r, hl, hr, same⟩ := h (fun a => !(a.2 ⟨(), rfl⟩))
    (fun a => a.2 ⟨(), rfl⟩)
    (by rintro ⟨a, e, n⟩; cases Option.some.inj e; exact n rfl)
    (by rintro ⟨a, e, n⟩; cases Option.some.inj e; exact n rfl)
  rw [same, hr] at hl
  contradiction

end Slide

end Papers.schematic_program_proofs_with_abstract_execution
