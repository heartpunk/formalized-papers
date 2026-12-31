module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rewriting

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Heap

variable {L V : Type}

/-- Figure 11, dropUpdate6. A later update in the same parallel composition may
override the field too. In either case omitting the middle patch preserves its value. -/
theorem dropSix (first u last : Patch L V) (s : Store L V) (fr : Region L)
    (bound : Within u fr) (x : L) (h : fr x = false) :
    Rewrite.around s first u last x = Rewrite.around s first skip last x :=
  Rewrite.unchanged _ _ _ _ (bound x h)

theorem dropAbstractAnonInSelect (s h : Store L V) (r : Region L) (x : L)
    (hc : r x = false) : anon s r h x = s x := by simp [anon, hc]

/-- The arguments of the outer anon are held fixed. No dependency on the inner heap. -/
theorem dropAbstractAnon (s a b : Store L V) (r q : Region L) (h : Covers q r) :
    anon (anon s r a) q b = anon s q b := by
  funext l
  cases e : r l with
  | false => simp [anon, e]
  | true => simp [anon, h l e]

theorem dropStoreToValue [DecidableEq L] (s : Store L V) (x : L) (v : V) (r : Region L)
    (hx : r x = false) : value r (applyPatch (write x v) s) = value r s := by
  apply agree_iff.mp
  intro l h
  have ne : l ≠ x := fun e => Bool.false_ne_true (hx.symm.trans (e ▸ h))
  simp [applyPatch, write, ne]

theorem reorderAbstractAnon (s a b : Store L V) (r q : Region L) (h : Apart r q) :
    anon (anon s r a) q b = anon (anon s q b) r a := by
  funext l
  cases e : r l with
  | false => simp [anon, e]
  | true => simp [anon, e, h l e]

/-- Distinguish whole-heap updates from updates to ordinary program variables. -/
abbrev Mixed (L V X : Type) := Patch L V × Patch X V

/-- Simultaneous updates to the heap and to program variables. -/
def parallel {X : Type} (u v : Mixed L V X) : Mixed L V X :=
  (par u.1 v.1, par u.2 v.2)

/-- Restrict to the heap projection as in Figure 11. -/
theorem flattenAbstractHeapUpdate {X : Type} (s : Store L V) (u v : Mixed L V X) :
    applyPatch (parallel ((fun l => some (applyPatch u.1 s l)), skip) v).1 s =
      applyPatch (parallel u v).1 s := by
  funext l
  cases e : v.1 l <;> simp [applyPatch, parallel, par, e]

theorem pushHeapUpdateToEnd {X : Type} (u : Patch L V) (v : Patch X V) :
    parallel (u, skip) (skip, v) = parallel (skip, v) (u, skip) := by
  apply Prod.ext
  · funext l
    cases e : u l <;> simp [parallel, skip, par, e]
  · funext l
    cases e : v l <;> simp [parallel, skip, par, e]

/-- An untouched field is allowed in an ordinary single-slot abstract update.
On a singleton address domain even the extra same-state has-to comparison holds. -/
def retain : Family 1 0 Unit Bool Unit := fun _ _ => id

theorem retainLegal : Interprets retain := by
  refine ⟨fun _ _ _ _ => .inr rfl, ?_⟩
  rintro _ _ _ _ _ _ ⟨b⟩
  exact ⟨⟨b, fun _ => rfl⟩, fun _ _ => ⟨b, fun _ => rfl⟩⟩

/-- One slot containing the only location, with configurable has-to tag. -/
def only (flag : Bool) : Fin 1 → Slot Unit := fun _ => ⟨fun _ => true, flag⟩

/-- Figure 11's abstractHeapUpdate cannot anonymize every cell of a may-write
frame using a fixed function of just the footprint. Here the footprint is empty. -/
theorem abstractHeapUpdateFails :
    Interprets retain ∧ ¬∃ h : (Fin 0 → Unit) → Store Unit Bool, ∀ s,
      retain (only false) Fin.elim0 s = anon s (fun _ => true) (h Fin.elim0) := by
  refine ⟨retainLegal, ?_⟩
  rintro ⟨h, all⟩
  have a : false = h Fin.elim0 () := congrFun (all (fun _ => false)) ()
  have b : true = h Fin.elim0 () := congrFun (all (fun _ => true)) ()
  exact Bool.false_ne_true (a.trans b.symm)

/-- On this singleton domain Definition 12 has no distinct address to compare.
The old value can survive even in the single marked cell. For a multi-address
obstruction with two slots, see extractAcrossCalls below. -/
theorem extractFails :
    Interprets retain ∧ ¬∃ f : (Fin 0 → Unit) → Bool, ∀ s,
      retain (only true) Fin.elim0 s = applyPatch (write () (f Fin.elim0)) s := by
  refine ⟨retainLegal, ?_⟩
  rintro ⟨f, all⟩
  have a : false = f Fin.elim0 := congrFun (all (fun _ => false)) ()
  have b : true = f Fin.elim0 := congrFun (all (fun _ => true)) ()
  exact Bool.false_ne_true (a.trans b.symm)

/-- The second slot's result depends on whether the first slot is empty. -/
def cross : Family 2 0 Bool Bool Unit := fun fr _ s l =>
  if (fr 0).region l || (fr 1).region l then (fr 0).region false || (fr 0).region true else s l

theorem crossLegal : Interprets cross := by
  constructor
  · intro fr a s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false =>
      cases g : (fr 1).region l with
      | true => exact .inl ⟨1, g⟩
      | false => exact .inr (by simp [cross, h, g])
  · rintro fr gr a s i diff ⟨b⟩
    have same : ∀ l : {x // (fr i).region x = true}, ∀ t,
        cross fr a s l.val = cross gr a t (b.to l).val := by
      intro l t
      have h := l.property
      have g := (b.to l).property
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · have bit : ∀ (v : Region Bool) (x : Bool), v x = true → (v false || v true) = true := by
          intro v x hx
          cases x <;> simp [hx]
        simp [cross, h, g, bit _ _ h, bit _ _ g]
      · simp [cross, h, g, diff 0 (by decide)]
    exact ⟨⟨b, fun l => same l _⟩, fun _ _ => ⟨b, fun l => same l _⟩⟩

/-- The first slot is either empty or contains just false. Only true is observed. -/
def slots (flag : Bool) : Fin 2 → Slot Bool :=
  fun i => if i = 0 then ⟨fun x => flag && !x, false⟩ else ⟨id, false⟩

/-- No semantics for the common contracted placeholder can preserve both readings.
The first slot in either expression is disjoint from the read at true. -/
theorem contractionFails :
    Interprets cross ∧ (∀ b, (slots b 0).region true = false) ∧
    ¬∃ result : Store Bool Bool → Bool, ∀ b s,
        cross (slots b) Fin.elim0 s true = result s := by
  refine ⟨crossLegal, fun b => by cases b <;> rfl, ?_⟩
  rintro ⟨_, h⟩
  exact Bool.false_ne_true ((h false (fun _ => false)).trans (h true _).symm)

/-- The same change of cardinality in the first slot can defeat extraction
of a marked second slot. The marked cell is exactly true in both occurrences. -/
def marked (flag : Bool) : Fin 2 → Slot Bool :=
  fun i => if i = 0 then ⟨fun x => flag && !x, false⟩ else ⟨id, true⟩

theorem extractAcrossCalls :
    Interprets cross ∧ (∀ b, (marked b 1).must = true ∧ (marked b 1).region = id) ∧
    ¬∃ f : (Fin 0 → Unit) → Bool, ∀ b s,
      cross (marked b) Fin.elim0 s true = f Fin.elim0 := by
  refine ⟨crossLegal, fun _ => ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, h⟩
  exact Bool.false_ne_true ((h false id).trans (h true id).symm)

/-- The dynamic alias counterexample really has an interpretation obeying Definition 12,
including every same-cardinality renaming. -/
theorem aliasInterpretation :
    let f := fun _ : Fin 0 → Unit => true
    let fr : Fin 1 → Slot (Address Unit Unit Unit) :=
      fun _ => ⟨fun a => decide (a = .pv ()), false⟩
    Interprets (L := Address Unit Unit Unit) (fill f) ∧
      ∀ s, fill f fr Fin.elim0 s = applyPatch (write (.pv ()) true) s := by
  refine ⟨fillLegal _, ?_⟩
  intro s
  funext l
  by_cases h : l = .pv () <;> simp [fill, anon, applyPatch, write, h]

/-- A region of two possible field addresses contains both addresses. -/
def both (r : Region Bool) : Bool := r false && r true

/-- A full region stays full under any pairing on a two-address heap. -/
theorem transportFull {r q : Region Bool} (b : Pairing r q) (h : both r = true) :
    both q = true := by
  have a := (Bool.and_eq_true _ _).mp h
  let x : {l // r l = true} := ⟨false, a.1⟩
  let y : {l // r l = true} := ⟨true, a.2⟩
  have distinct : (b.to x).val ≠ (b.to y).val := by
    intro eq
    have bad : x = y := (b.left x).symm.trans ((congrArg b.back (Subtype.ext eq)).trans (b.left y))
    exact Bool.false_ne_true (congrArg Subtype.val bad)
  have hx := (b.to x).property
  have hy := (b.to y).property
  cases e : (b.to x).val <;> cases f : (b.to y).val <;>
    simp [e, f, both] at distinct hx hy ⊢ <;> exact ⟨by assumption, by assumption⟩

/-- A legal family can use the cardinality of the frame. It writes every
address in the frame to the bit indicating that both addresses are present. -/
def sizeBit : Family 1 0 Bool Bool Unit :=
  fun fr _ s => anon s (fr 0).region (fun _ => both (fr 0).region)

theorem sizeLegal : Interprets sizeBit := by
  constructor
  · intro fr args s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false => exact .inr (by simp [sizeBit, anon, h])
  · rintro fr gr a s i _ ⟨b⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    have inv : Pairing (gr 0).region (fr 0).region := ⟨b.back, b.to, b.right, b.left⟩
    have eq : both (fr 0).region = both (gr 0).region := by
      cases x : both (fr 0).region with
      | true => exact (transportFull b x).symm
      | false =>
        cases y : both (gr 0).region with
        | false => rfl
        | true => exact False.elim (Bool.false_ne_true (x.symm.trans (transportFull inv y)))
    refine ⟨⟨b, ?_⟩, fun _ _ => ⟨b, ?_⟩⟩ <;> intro l <;>
      simp [sizeBit, anon, l.property, (b.to l).property, eq]

/-- One frame contains the second field. The other contains both. -/
def fieldMask (wide : Bool) : Region Bool := fun l => wide || l

/-- Figure 11 with two distinct addresses. Both occurrences touch the same
second field, whose value differs despite identical empty argument tuples.
No single anonymizing function per identifier can do this. -/
theorem sharedField :
    Interprets sizeBit ∧ (∀ b, fieldMask b true = true) ∧
      ¬∃ h : (Fin 0 → Unit) → Store Bool Bool, ∀ b s,
        sizeBit (fun _ => ⟨fieldMask b, false⟩) Fin.elim0 s =
          anon s (fieldMask b) (h Fin.elim0) := by
  refine ⟨sizeLegal, fun b => Bool.or_true b, ?_⟩
  rintro ⟨h, all⟩
  have x : false = h Fin.elim0 true := congrFun (all false id) true
  have y : true = h Fin.elim0 true := congrFun (all true id) true
  exact Bool.false_ne_true (x.trans y.symm)

end Heap

end Papers.schematic_program_proofs_with_abstract_execution
