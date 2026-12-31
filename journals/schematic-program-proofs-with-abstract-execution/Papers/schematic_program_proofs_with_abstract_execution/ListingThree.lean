module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


public import Papers.schematic_program_proofs_with_abstract_execution.Division
public import Papers.schematic_program_proofs_with_abstract_execution.Rules

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace ListingThree

open Division

/-- Reuse the same variable store and 32-bit arithmetic as Example 3.
The otherwise unused fourth cell a serves as w in this listing. -/
abbrev w : Var := .a

/-- The statement body of the proposed instance on page 11, including the write
that precedes division. A zero divisor skips both later assignments. -/
def body (s : Mem) : EndState Empty Empty Mem Int32 :=
  let t := applyPatch (write .x (-1)) s
  if t .y = 0 then ⟨some .exception, t, 0, some 1⟩ else
    let q := Int32.ofInt ((t w).toInt.tdiv (t .y).toInt)
    let u := applyPatch (write .z q) t
    ⟨none, applyPatch (write .x 0) u, 0, none⟩

/-- The complete if exits abruptly precisely when the body is entered. -/
def execute (s : Mem) : EndState Empty Empty Mem Int32 :=
  if s .y = 0 then body s else ⟨none, s, 0, none⟩

theorem entered (s : Mem) (h : s .y = 0) :
    (execute s).mode = some .exception ∧ (execute s).mem .x = -1 ∧
      (execute s).mem .z = s .z := by
  have zero : applyPatch (write .x (-1)) s .y = 0 := h
  simp only [execute, h, body, zero, ↓reduceIte]
  exact ⟨trivial, rfl, rfl⟩

/-- The body as an instance candidate, with both CFG paths. -/
def candidate : Program Empty Empty Var Int32 where
  run s := some (body s)
  paths p := p = [.x] ∨ p = [.x, .z, .x]

/-- Listing 3 after setting frameP to z and footprintP to w and y. -/
def contract : Contract Empty Empty Var Int32 where
  frame l := decide (l = .x ∨ l = .z)
  must := xOnly
  subset := by intro l h; cases l <;> first | rfl | contradiction
  reads l := decide (l = w ∨ l = .y)
  total := true
  pre i s := i = .exception ∧ s .y = 0
  mutex := fun _ _ _ h g => h.1.trans g.1.symm
  post _ t := (t.mode = none → 0 ≤ t.mem .x) ∧ (t.mode = some .exception → t.mem .x = -1)

/-- The mandatory write, frame, totality, mode and both specified results hold. -/
theorem otherClauses :
    FrameFor (fun _ _ => true) contract candidate ∧ HasToFor contract candidate ∧
      TerminationFor contract candidate ∧ BehaviorFor contract candidate := by
  refine ⟨?_, ?_, fun _ s => ⟨_, rfl⟩, ?_⟩
  · intro s t e l _ h
    cases Option.some.inj e
    dsimp only [body]
    split <;> cases l <;> first | rfl | contradiction
  · intro l hl path hp
    have ex : l = .x := of_decide_eq_true hl
    subst l
    rcases hp with rfl | rfl <;> exact List.mem_cons_self
  · intro s t e m matched _
    cases Option.some.inj e
    by_cases hz : s .y = 0
    · have zero : applyPatch (write .x (-1)) s .y = 0 := hz
      have ee := (matched .exception).mpr ⟨rfl, hz⟩
      simp only [body, zero, ↓reduceIte, ee]
      exact ⟨trivial, (fun h => by contradiction), fun _ => rfl⟩
    · have nonzero : applyPatch (write .x (-1)) s .y ≠ 0 := hz
      have nn : m = none := by
        cases m with
        | none => rfl
        | some i => exact False.elim (hz (((matched i).mp rfl).2))
      simp only [body, ite_eq_right nonzero, nn]
      exact ⟨trivial, (fun _ => by change 0 ≤ (0 : Int32); decide), fun h => by contradiction⟩

/-- The single assignable term interpreter cannot silently discard the x marker. -/
theorem mixed : ¬ Nonempty (Symbols contract) :=
  mixedNeedsTuple (x := .x) (y := .z) rfl rfl rfl

/-- Vary only z, an actual occurrence, at a zero divisor. -/
def initial (z : Int32) : Mem := fun l => if l = .z then z else 0

/-- The actual occurrence-sensitive test fails for every mask, already on an
input where the guard holds. -/
theorem failsScoped (heap occurs : Region Var) :
    ¬ScopedRepresents (fun _ _ => true) heap occurs (.statement : Kind Unit)
      contract candidate := by
  intro h
  have bad := clauseNormal h.2.2.1 (s := initial 0) (t := body (initial 0)) rfl
  cases bad

/-- Even with both boxes catching the exception, old z is a frame output
that does not depend solely on w and y. -/
theorem rejected :
    ¬Represents (fun _ _ => true) (.statement : Kind Unit) contract candidate ∧
      ¬WrappedFootprint (.statement : Kind Unit) contract candidate := by
  have issue : ¬WrappedFootprint (.statement : Kind Unit) contract candidate := by
    intro h
    have agree : Agree contract.reads (initial 0) (initial 1) := by
      intro v hv
      cases v <;> first | rfl | contradiction
    have bad := wrappedAgree h agree (t := body (initial 0)) (u := body (initial 1)) rfl rfl
    have e : (0 : Int32) = 1 := congrFun (congrArg Prod.fst bad) ⟨.z, rfl⟩
    exact (by decide : (0 : Int32) ≠ 1) e
  exact ⟨fun h => issue (repairNormal h.2.2.1), issue⟩

end ListingThree

end Papers.schematic_program_proofs_with_abstract_execution
