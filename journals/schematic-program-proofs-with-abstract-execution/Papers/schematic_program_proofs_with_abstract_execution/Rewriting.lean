module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.SideConditions

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Rewrite

variable {L V : Type}

/-- Convert a state change into a patch by retaining definite writes even at
locations whose value happens to be unchanged. Unobserved optional writes of
the old value cannot be recovered from a state transformer. -/
def explicit [DecidableEq V] (must : Region L) (s t : Store L V) : Patch L V :=
  fun l => if must l || decide (s l ≠ t l) then some (t l) else none

/-- The conversion works for arbitrary arities and interpreted slot tuples. -/
theorem expose [DecidableEq L] [DecidableEq V] {A : Type} {n m : Nat}
    (u : Family n m L V A) (ok : Interprets u) (fr : Fin n → Slot L)
    (args : Fin m → A) (s : Store L V) (frame must : Region L)
    (bound : ∀ l, inFrame fr l → frame l = true)
    (marked : Covers frame must) :
    let t := u fr args s
    let p := explicit must s t
    applyPatch p s = t ∧ Within p frame ∧ Writes p must := by
  refine ⟨?_, ?_, ?_⟩
  · funext l
    by_cases h : s l = u fr args s l <;> simp [applyPatch, explicit, h]
    cases must l <;> rfl
  · intro l h
    have no : must l = false := by
      cases e : must l with
      | true => exact False.elim (Bool.false_ne_true (h.symm.trans (marked _ e)))
      | false => rfl
    rcases ok.1 fr args s l with inside | same
    · exact False.elim (Bool.false_ne_true (h.symm.trans (bound _ inside)))
    · simp [explicit, no, same]
  · intro l h
    exact ⟨u fr args s l, by simp [explicit, h]⟩

/-- Pointwise evaluation of a parallel update in its surrounding parallel context. -/
def around (s : Store L V) (first u last : Patch L V) : Store L V :=
  applyPatch (par (par first u) last) s

theorem unchanged (s : Store L V) (first u last : Patch L V) {l} (h : u l = none) :
    around s first u last l = around s first skip last l := by
  simp [around, applyPatch, par, h, skip]

theorem overridden (first u last : Patch L V) (s : Store L V) {l a} (h : last l = some a) :
    around s first u last l = around s first skip last l := by
  simp [around, applyPatch, par, h]

/-- Figures 5 and 11. When the suffix certainly writes an entire frame, all earlier
assignments confined to that frame disappear, even in the presence of conflicts. -/
theorem dropFour (first u last : Patch L V) (s : Store L V) {fr : Region L}
    (bound : Within u fr) (cover : Writes last fr) :
    around s first u last = around s first skip last := by
  funext l
  cases e : fr l with
  | false => exact unchanged s first u last (bound l e)
  | true =>
    obtain ⟨_, hv⟩ := cover l e
    exact overridden first u last s hv

/-- Single assignment overwritten, covering dropUpdate1 and dropUpdate3. -/
theorem dropThree [DecidableEq L] (first last : Patch L V) (s : Store L V) (x : L)
    (v : V) (h : ∃ a, last x = some a) :
    around s first (write x v) last = around s first skip last := by
  funext l
  by_cases eq : l = x
  · subst l
    obtain ⟨_, hx⟩ := h
    exact overridden _ _ _ _ hx
  · exact unchanged s first _ last (by simp [write, eq])

/-- The two reorder rules require disjoint writes only, since both read the same state. -/
theorem reorderOne (u v : Patch L V) {fr gr : Region L}
    (hu : Within u fr) (hv : Within v gr) (h : Apart fr gr) : par u v = par v u := by
  funext l
  cases e : fr l with
  | false => cases d : v l <;> simp [par, hu l e, d]
  | true => cases d : u l <;> simp [par, hv l (h l e), d]

theorem reorderTwo [DecidableEq L] (x : L) (a : V) (v : Patch L V) {fr : Region L}
    (hv : Within v fr) (h : fr x = false) : par (write x a) v = par v (write x a) := by
  apply reorderOne _ _ (fr := fun l => decide (l = x)) _ hv
  · intro l eq
    simp at eq
    subst l
    exact h
  · intro l hn
    simp at hn
    simp [write, hn]

variable {X O F R : Type} [DecidableEq X] [DecidableEq O] [DecidableEq F]

/-- Connect the actual syntactic overwrite test to the parallel replacement. -/
theorem checkedOverwrite {c : Side.Facts X O F R} {w : Side.World X O F R}
    {marked targets} (facts : Side.Holds c w) (check : Side.Overwrites c marked targets)
    (s : Store (Address X O F) V) (first u last : Patch (Address X O F) V)
    (bound : ∀ a b, u a = some b → ∃ t, t ∈ targets ∧ Side.eval w t a = true)
    (required : ∀ z, z ∈ marked → Writes last (Side.eval w z)) :
    around s first u last = around s first skip last := by
  funext a
  cases e : u a with
  | none => exact unchanged s first u last e
  | some b =>
    obtain ⟨_, ht, ha⟩ := bound a b e
    obtain ⟨z, hz, hit⟩ := Side.covers facts check ht ha
    obtain ⟨_, written⟩ := required z hz a hit
    exact overridden first u last s written

/-- Evaluate a target in the substore consisting of its direct and dynamic reads. -/
def observe (w : Side.World X O F R) (t : Side.Reads X R)
    (s : Store (Address X O F) V) : Store {a // Side.Accessed w t a} V :=
  fun a => s a.val

/-- Strengthened dropUpdate5 for arbitrary target computations from that substore. -/
theorem dropFive {path : Side.World X O F R → Prop} {xs t w}
    (hw : path w) (check : Side.Separated path xs t)
    (s : Store (Address X O F) V) (first u last : Patch (Address X O F) V)
    (bound : ∀ a b, u a = some b → ∃ z, z ∈ xs ∧ Side.eval w z a = true) :
    observe w t (around s first u last) = observe w t (around s first skip last) := by
  funext a
  apply unchanged
  cases e : u a.val with
  | none => rfl
  | some b =>
    obtain ⟨z, hz, hit⟩ := bound a.val b e
    rw [Side.separate hw check a.property hz] at hit
    contradiction

theorem dropTwo {path : Side.World X O F R → Prop} {t w} (hw : path w)
    (x : X) (check : Side.Irrelevant path [.variableLoc x] t)
    (s : Store (Address X O F) V) (first last : Patch (Address X O F) V) (v : V) :
    observe w t (around s first (write (.pv x) v) last) =
      observe w t (around s first skip last) := by
  apply dropFive hw (Side.concreteSafe x check)
  intro a b h
  by_cases e : a = .pv x
  · exact ⟨_, List.mem_singleton_self _, by simp [Side.eval, e]⟩
  · simp [write, e] at h

/-- The printed test can erase the only write to a directly read x. The suffix is Skip. -/
theorem dropFiveAlias :
    let t : Side.Reads Unit Unit := ⟨fun _ => True, false, fun _ => False⟩
    let z : Side.Term Unit Unit Unit Unit := .dynamic ()
    let w : Side.World Unit Unit Unit Unit := fun _ a => decide (a = .pv ())
    let s : Store (Address Unit Unit Unit) Bool := fun _ => false
    let u : Patch (Address Unit Unit Unit) Bool := write (.pv ()) true
    Side.Irrelevant (fun _ => True) [z] t ∧ Within u (Side.eval w z) ∧
      observe w t (around s skip u skip) ≠ observe w t (around s skip skip skip) := by
  refine ⟨Side.alias.1, ?_, ?_⟩
  · intro a h
    simp [Side.eval] at h
    simp [write, h]
  · intro e
    exact Bool.false_ne_true (congrFun e ⟨.pv (), Or.inl trivial⟩).symm

/-- Conditional anonymization can be removed from a later heap write whenever the
observed target cannot read those fields, even in an enclosing parallel scope. -/
theorem dropAnonInUpdate {path : Side.World X O F R → Prop} {xs t w}
    (hw : path w) (check : Side.Separated path xs t)
    (s old masked : Store (Address X O F) V) (last : Patch (Address X O F) V)
    (r : Region (Address X O F)) (bound : ∀ a, r a = true →
      ∃ z, z ∈ xs ∧ Side.eval w z a = true) :
    observe w t (applyPatch (par (fun l => some (anon old r masked l)) last) s) =
      observe w t (applyPatch (par (fun l => some (old l)) last) s) := by
  funext a
  have hr : r a.val = false := by
    cases h : r a.val with
    | false => rfl
    | true =>
      obtain ⟨_, hz, hit⟩ := bound _ h
      rw [Side.separate hw check a.property hz] at hit
      contradiction
  simp [observe, applyPatch, par, anon, hr]

/-- Figure 11. A dynamic mask can cover a cell selected via a free heap even
when Definition 16 accepts both the target and the empty suffix. -/
theorem dropAnonAlias :
    let t : Side.Reads Unit Unit := ⟨fun _ => False, true, fun _ => False⟩
    let suffix : Side.Reads Unit Unit := ⟨fun _ => False, false, fun _ => False⟩
    let z : Side.Term Unit Unit Unit Unit := .dynamic ()
    let w : Side.World Unit Unit Unit Unit := fun _ a => decide (a = .field () ())
    let s : Store (Address Unit Unit Unit) Bool := fun _ => false
    let u := anon s (Side.eval w z) (fun _ => true)
    Side.Irrelevant (fun _ => True) [z] t ∧
      Side.Irrelevant (fun _ => True) [z] suffix ∧
      observe w t (applyPatch (par (fun l => some (u l)) skip) s) ≠
        observe w t (applyPatch (par (fun l => some (s l)) skip) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp at hz
    subst z
    exact .inr ⟨fun _ h => False.elim h, fun _ h => by contradiction,
      fun _ _ h => by contradiction⟩
  · intro z hz
    simp at hz
    subst z
    exact .inr ⟨fun _ h => False.elim h, fun _ h => by contradiction,
      fun _ _ h => by contradiction⟩
  · intro e
    exact Bool.false_ne_true (congrFun e ⟨.field () (), Or.inl rfl⟩).symm

end Rewrite

end Papers.schematic_program_proofs_with_abstract_execution
