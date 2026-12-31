module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rewriting

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Overwrite

open Side Rewrite

/-- A single evaluated argument tuple together with the unevaluated left-hand
slot syntax. Different entries of a parallel block may have different arities. -/
structure Entry (X O F R V A : Type) [DecidableEq X] [DecidableEq O] [DecidableEq F] where
  /-- Number of locations or location sets. -/
  n : Nat
  /-- Number of argument terms. -/
  m : Nat
  /-- Syntactic assignment targets, including dynamic sets. -/
  term : Fin n → Term X O F R
  /-- Tag attached to this particular term. -/
  marked : Fin n → Bool
  /-- Interpretation for the identifier. -/
  family : Family n m (Address X O F) V A
  /-- The semantic conditions of Definition 12. -/
  legal : Interprets family
  /-- Right-hand terms, evaluated in the common pre-state. -/
  args : Fin m → Store (Address X O F) V → A

variable {X O F R V A : Type} [DecidableEq X] [DecidableEq O] [DecidableEq F]

/-- Interpret the same slots which supply the syntactic overwrite test. -/
@[expose] def slots (e : Entry X O F R V A) (w : World X O F R) (i : Fin e.n) :
    Slot (Address X O F) := ⟨eval w (e.term i), e.marked i⟩

/-- Erase only the marks on the earlier frame. -/
@[expose] def targets (e : Entry X O F R V A) : List (Term X O F R) :=
  (List.finRange e.n).map e.term

/-- Keep exactly the marked terms in each later update. -/
@[expose] def required (e : Entry X O F R V A) : List (Term X O F R) :=
  ((List.finRange e.n).filter e.marked).map e.term

/-- The union of the interpreted terms, with holes denoting the empty set. -/
@[expose] def mask (w : World X O F R) (ts : List (Term X O F R)) : Region (Address X O F) :=
  fun a => ts.any fun t => eval w t a

theorem requiredSubset (e : Entry X O F R V A) (w : World X O F R) :
    Covers (mask w (targets e)) (mask w (required e)) := by
  intro a h
  obtain ⟨t, ht, ha⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, (List.mem_filter.mp hi).1, rfl⟩, ha⟩

variable [DecidableEq V]

/-- Interpret an entry as a patch. Each marked location counts as written
even when its final value equals its old value. -/
@[expose] def patch (e : Entry X O F R V A) (w : World X O F R)
    (s : Store (Address X O F) V) : Patch (Address X O F) V :=
  explicit (mask w (required e)) s (evaluate e.family (slots e w) e.args s)

theorem specification (e : Entry X O F R V A) (w : World X O F R)
    (s : Store (Address X O F) V) :
    applyPatch (patch e w s) s = evaluate e.family (slots e w) e.args s ∧
      Within (patch e w s) (mask w (targets e)) ∧ Writes (patch e w s) (mask w (required e)) := by
  apply Rewrite.expose e.family e.legal (slots e w) (fun i => e.args i s) s
    (mask w (targets e)) (mask w (required e)) _ (requiredSubset e w)
  rintro a ⟨i, hit⟩
  exact List.any_eq_true.mpr
    ⟨e.term i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, hit⟩

/-- Heterogeneous arities in one ordered parallel update. -/
@[expose] def block (es : List (Entry X O F R V A)) (w : World X O F R)
    (s : Store (Address X O F) V) : Patch (Address X O F) V :=
  es.foldr (fun e tail => par (patch e w s) tail) skip

/-- A later assignment can change the winning value but cannot undo the
existence of a write. This connects the marks of individual entries to the fold. -/
theorem survives (es : List (Entry X O F R V A)) (w : World X O F R)
    (s : Store (Address X O F) V) (t : Term X O F R) (ht : t ∈ es.flatMap required) :
    Writes (block es w s) (eval w t) := by
  intro a ha
  induction es with
  | nil => contradiction
  | cons e es ih =>
    change ∃ v, par (patch e w s) (block es w s) a = some v
    cases h : block es w s a with
    | some v => exact ⟨v, by simp [par, h]⟩
    | none =>
      rcases List.mem_append.mp ht with hit | later
      · obtain ⟨v, hv⟩ := (specification e w s).2.2 a (List.any_eq_true.mpr ⟨t, hit, ha⟩)
        exact ⟨v, by simp [par, h, hv]⟩
      · obtain ⟨_, hv⟩ := ih later
        rw [h] at hv
        contradiction

/-- Figure 5 dropUpdate4. No separate premise about the writes of the suffix. -/
theorem dropUpdateFour {c : Facts X O F R} {w : World X O F R} (facts : Holds c w)
    (e : Entry X O F R V A) (es : List (Entry X O F R V A))
    (check : Overwrites c (es.flatMap required) (targets e))
    (s : Store (Address X O F) V) (first : Patch (Address X O F) V) :
    around s first (patch e w s) (block es w s) = around s first skip (block es w s) := by
  apply checkedOverwrite facts check _ _ _ _ _ (survives es w s)
  intro a b h
  cases hit : mask w (targets e) a with
  | true => exact List.any_eq_true.mp hit
  | false =>
    rw [(specification e w s).2.1 a hit] at h
    contradiction

/-- A concrete assignment target in the syntax of Definition 17. -/
def location : Address X O F → Term X O F R
  | .pv x => .variableLoc x
  | .field o f => .cell o f

/-- Figure 5 dropUpdate3 with arbitrary intervening and following updates. -/
theorem dropUpdateThree {c : Facts X O F R} {w : World X O F R} (facts : Holds c w)
    (e : Entry X O F R V A) (before after : List (Entry X O F R V A))
    (a : Address X O F) (v : V) (check : Overwrites c (required e) [location a])
    (s : Store (Address X O F) V) (first : Patch (Address X O F) V) :
    let last := block (before ++ e :: after) w s
    around s first (write a v) last = around s first skip last := by
  have h : eval w (location a) a = true := by cases a <;> simp [eval, location]
  obtain ⟨t, hit, present⟩ := Side.covers facts check (List.mem_singleton_self _) h
  apply dropThree
  exact survives _ w s t (List.mem_flatMap.mpr ⟨e, by simp, hit⟩) a present

/-- A concrete assignment is also an entry, with a compulsory constant write. -/
def assign (a : Address X O F) (v : V) : Entry X O F R V A where
  n := 1
  m := 0
  term _ := location a
  marked _ := true
  family := fill (fun _ => v)
  legal := fillLegal _
  args := Fin.elim0

/-- The concrete special case really contributes the usual elementary patch. -/
theorem assignPatch (a : Address X O F) (v : V) (w : World X O F R)
    (s : Store (Address X O F) V) :
    patch (assign (A := A) a v) w s = write a v := by
  funext l
  have seen : eval w (location a) l = decide (l = a) := by cases a <;> rfl
  have entries : required (assign (A := A) (R := R) a v) = [location a] := rfl
  have region : mask w [location a] l = decide (l = a) := by simp [mask, seen]
  let e : Entry X O F R V A := assign a v
  have target : evaluate e.family (slots e w) e.args s l =
      if decide (l = a) then v else s l :=
    congrArg (fun b : Bool => if b then v else s l) seen
  unfold patch explicit
  rw [entries, region, target]
  by_cases eq : l = a <;> simp [write, eq]

omit [DecidableEq V] in
/-- Figure 5 dropUpdate′2 on an elementary assignment. The syntactic
test excludes direct variable reads or, for fields, the free heap. -/
theorem dropElementary {path : World X O F R → Prop} {t w} (hw : path w)
    (a : Address X O F) (check : Irrelevant path [location a] t)
    (s : Store (Address X O F) V) (first last : Patch (Address X O F) V) (v : V) :
    observe w t (around s first (write a v) last) = observe w t (around s first skip last) := by
  have safe : Separated path [location a] t := by
    cases a with
    | pv x => exact concreteSafe x check
    | field o f =>
      refine ⟨check, ?_⟩
      intro z hz _ _ l free
      simp [location] at hz
      subst z
      rcases check _ (List.mem_singleton_self _) with e | c
      · cases e
      · simp only [eval, decide_eq_false_iff_not]
        rintro rfl
        exact c.2.2 o f rfl free
  apply dropFive hw safe
  intro l b h
  by_cases same : l = a
  · exact ⟨_, List.mem_singleton_self _, by cases a <;> simp [same, eval, location]⟩
  · simp [write, same] at h

/-- For a tuple of value applications, every left-hand term in the second
entry is itself a set argument. Name these terms by syntax and evaluate them
in the given world. The suffix under inspection is just this value tuple. -/
def independent (path : World X O F R → Prop) (xs ys : List (Term X O F R)) : Prop :=
  Irrelevant (X := X) (O := O) (F := F) (R := Term X O F R)
    (fun v => ∃ w, path w ∧ v = eval w) (xs.map .dynamic)
    ⟨fun _ => False, false, fun t => t ∈ ys⟩

theorem disjoint {path : World X O F R → Prop} {xs ys w} (hw : path w)
    (h : independent path xs ys) : Apart (mask w xs) (mask w ys) := by
  intro a hit
  obtain ⟨x, hx, ha⟩ := List.any_eq_true.mp hit
  cases e : mask w ys a with
  | false => rfl
  | true =>
    obtain ⟨y, hy, hb⟩ := List.any_eq_true.mp e
    rcases h (.dynamic x) (List.mem_map.mpr ⟨x, hx, rfl⟩) with eq | ok
    · contradiction
    · have miss := ok.1 y hy (eval w) ⟨w, hw, rfl⟩ a ha
      exact False.elim (Bool.false_ne_true (miss.symm.trans hb))

/-- Figure 5 reorderUpdate1 at any pair of entries accepted by the value test.
The identifier order selects a direction and is unnecessary for equality. -/
theorem reorderEntries {path : World X O F R → Prop} {w} (hw : path w)
    (e d : Entry X O F R V A) (s : Store (Address X O F) V)
    (h : independent path (targets e) (targets d)) :
    par (patch e w s) (patch d w s) = par (patch d w s) (patch e w s) :=
  reorderOne _ _ (specification e w s).2.1 (specification d w s).2.1 (disjoint hw h)

/-- Figure 5 reorderUpdate2 with the concrete assignment identified by its target. -/
theorem reorderElementary {path : World X O F R → Prop} {w} (hw : path w)
    (a : Address X O F) (v : V) (e : Entry X O F R V A) (s : Store (Address X O F) V)
    (h : independent path [location a] (targets e)) :
    par (write a v) (patch e w s) = par (patch e w s) (write a v) := by
  rw [← assignPatch (A := A) a v w s]
  exact reorderEntries hw _ _ _ h

end Overwrite

end Papers.schematic_program_proofs_with_abstract_execution
