module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rules

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

/- A constructive sufficient condition, separate from the unrestricted printed theorems.
One variable is assignable. It is not read. A single total implementation is fixed
across all occurrences, and its control and results depend only on its footprint.
The representation of abrupt behavior is the intended matching mode, not the
asymmetric formula of Appendix A. -/

namespace Compilation

variable {B C L V T : Type} [DecidableEq B] [DecidableEq C] [DecidableEq L]
variable (c : Contract B C L V) (x : L) (base : Store L V)
variable (run : Store L V → EndState B C (Store L V) V)

/-- Re-embed footprint values in a complete state with a fixed default elsewhere. -/
def restore (a : Arguments c) : Store L V :=
  fun l => if h : c.reads l = true then a ⟨l, h⟩ else base l

/-- Compile symbols from the actual implementation, with no witness supplied by a client. -/
def compile (fr : ∀ l, c.frame l = true ↔ l = x) : Symbols c where
  marked := c.must x
  marking := by
    intro l
    cases h : c.frame l with
    | true => simp [(fr l).mp h]
    | false =>
      have e : c.must l = false := by
        cases hl : c.must l with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true (h.symm.trans (c.subset l hl)))
      simp [e]
  flags a b := decide ((run (restore c base a)).mode = some b)
  update := fill (fun args => (run (restore c base (args 0))).mem x)
  legal := fillLegal _
  exception a := (run (restore c base a)).exc
  result a := (run (restore c base a)).result

/-- The chosen output, completion mode and both payload functions depend on the footprint. -/
def Reads : Prop :=
  ∀ s r, Agree c.reads s r →
    (run s).mem x = (run r).mem x ∧ (run s).mode = (run r).mode ∧
    (run s).result = (run r).result ∧ (run s).exc = (run r).exc

omit [DecidableEq B] [DecidableEq C] [DecidableEq L] in
theorem restored (s : Store L V) :
    Agree c.reads (restore c base (value c.reads s)) s := by
  intro l h
  simp [restore, h, value]

theorem flags (dep : Reads c x run) (fr : ∀ l, c.frame l = true ↔ l = x)
    (s : Store L V) (a : Abrupt B C) :
    (compile c x base run fr).flags (value c.reads s) a = true ↔ (run s).mode = some a := by
  have hm := (dep _ _ (restored c base s)).2.1
  simp [compile, hm]

theorem mode (dep : Reads c x run) (fr : ∀ l, c.frame l = true ↔ l = x)
    (as : List (Abrupt B C)) (s : Store L V)
    (active : ∀ a, (run s).mode = some a → a ∈ as) :
    (generate c (compile c x base run fr) as s).mode = (run s).mode := by
  cases e : (run s).mode with
  | none =>
    apply (dispatch_none _ _).mpr
    intro a _
    have na := (flags c x base run dep fr s a).mp
    rw [e] at na
    cases h : (compile c x base run fr).flags (value c.reads s) a with
    | false => rfl
    | true => have := na h; contradiction
  | some a =>
    apply dispatch_true _ (active a e) ((flags c x base run dep fr s a).mpr e)
    intro i j hi hj
    exact Option.some.inj (((flags c x base run dep fr s i).mp hi).symm.trans
      ((flags c x base run dep fr s j).mp hj))

theorem memory (dep : Reads c x run) (as : List (Abrupt B C)) (s : Store L V)
    (fr : ∀ l, c.frame l = true ↔ l = x)
    (outside : ∀ l, l ≠ x → (run s).mem l = s l) :
    (generate c (compile c x base run fr) as s).mem = (run s).mem := by
  funext l
  by_cases h : l = x
  · subst l
    have hx := (fr x).mpr rfl
    have hv := (dep _ _ (restored c base s)).1
    simpa [generate, evaluate, compile, terms, fill, anon, hx] using hv
  · rw [outside l h]
    apply generateFrame
    cases e : c.frame l with
    | false => rfl
    | true => exact False.elim (h ((fr l).mp e))

theorem compiled (dep : Reads c x run) (as : List (Abrupt B C)) (s : Store L V)
    (active : ∀ a, (run s).mode = some a → a ∈ as)
    (fr : ∀ l, c.frame l = true ↔ l = x)
    (outside : ∀ l, l ≠ x → (run s).mem l = s l) (disjoint : c.reads x = false) :
    generate c (compile c x base run fr) as s = run s := by
  have he := mode c x base run dep fr as s active
  have hm := memory c x base run dep as s fr outside
  have agr : Agree c.reads (run s).mem s := by
    intro l h
    apply outside l
    rintro rfl
    rw [h] at disjoint
    contradiction
  have hr := (dep _ _ (restored c base s)).2.2
  let z := compile c x base run fr
  let t := generate c z as s
  have hs : value c.reads t.mem = value c.reads s := by
    rw [show t.mem = (run s).mem from hm, agree_iff.mp agr]
  have result : t.result = (run s).result := by
    change z.result (value c.reads t.mem) = _
    rw [hs]
    exact hr.1
  have exc : t.exc = (run s).exc := by
    change z.exception (value c.reads t.mem) = _
    rw [hs]
    exact hr.2
  have pair := congr (congr (congr (congrArg EndState.mk he) hm) result) exc
  exact pair

/-- For the compiled interpretations the two sides coincide in every continuation.
This is an actual conditional repair with a witness for the introduced symbols. -/
theorem exactExecution (dep : Reads c x run) (as : List (Abrupt B C))
    (active : ∀ s a, (run s).mode = some a → a ∈ as)
    (fr : ∀ l, c.frame l = true ↔ l = x)
    (outside : ∀ s l, l ≠ x → (run s).mem l = s l) (disjoint : c.reads x = false)
    (classifies : ∀ s, Matches c s (run s).mode)
    (nonnull : ∀ s, (run s).mode = some .exception → (run s).exc ≠ none)
    (post : ∀ s, c.post s (run s))
    (k : Kind T) (v : L) (path : Store L V → Prop) (ctx : Context B C L V)
    (s t : Store L V) :
    premise k v c as path ctx (compile c x base run fr) s t ↔
      path s ∧ ctx (run s) (resume k v (run s)) = some t := by
  have good := compiled c x base run dep as s (active s) fr (outside s) disjoint
  unfold premise guards
  dsimp only
  rw [good]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨?_, ?_, nonnull s, post s⟩, h.2⟩⟩
  · exact fun i _ => (flags c x base run dep fr s i).trans (classifies s i)
  · intro i j _ _ hi hj
    exact Option.some.inj (((flags c x base run dep fr s i).mp hi).symm.trans
      ((flags c x base run dep fr s j).mp hj))

end Compilation

end Papers.schematic_program_proofs_with_abstract_execution
