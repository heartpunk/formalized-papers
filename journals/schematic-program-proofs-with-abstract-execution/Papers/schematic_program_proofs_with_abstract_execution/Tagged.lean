module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Tagged

variable {n : Nat}

/-- No point in this region differs from a given element. -/
@[expose] def sole (r : Region (Fin n)) (a : Fin n) : Bool :=
  decide (∀ b, r b = true → b = a)

/-- A nonempty region is a singleton precisely when its paired region is. -/
theorem transport {r q : Region (Fin n)} (p : Pairing r q) (a : {l // r l = true}) :
    sole r a.val = sole q (p.to a).val := by
  unfold sole
  apply decide_eq_decide.mpr
  constructor
  · intro h b hb
    let x : {l // q l = true} := ⟨b, hb⟩
    have equal : p.back x = a := Subtype.ext (h _ (p.back x).property)
    exact congrArg Subtype.val ((p.right x).symm.trans (congrArg p.to equal))
  · intro h b hb
    let x : {l // r l = true} := ⟨b, hb⟩
    have equal : p.to x = p.to a := Subtype.ext (h _ (p.to x).property)
    exact congrArg Subtype.val
      ((p.left x).symm.trans ((congrArg p.back equal).trans (p.left a)))

/-- A tag is true exactly for the singleton containing the distinguished address. -/
@[expose] def tag (dist : Fin n) (r : Region (Fin n)) : Bool := r dist && sole r dist

theorem away {dist l : Fin n} {r : Region (Fin n)} (hit : r l = true) (ne : l ≠ dist) :
    tag dist r = false := by
  cases e : tag dist r with
  | false => rfl
  | true =>
    have all := of_decide_eq_true ((Bool.and_eq_true _ _).mp e).2
    exact False.elim (ne (all l hit))

/-- An overlapping address is assigned consistently by both slots. -/
theorem overlap (dist l : Fin n) (r q : Region (Fin n)) (hr : r l = true) (hq : q l = true) :
    (sole r l && tag dist q) = (sole q l && tag dist r) := by
  by_cases e : l = dist
  · subst dist
    simp [tag, hr, hq, Bool.and_comm]
  · simp [away hr e, away hq e]

/-- Each singleton slot takes the tag of the other singleton. Other cardinalities
write false on the union. The marks play no role in this construction. -/
@[expose] def family (dist : Fin n) : Family 2 0 (Fin n) Bool Unit := fun fr _ s l =>
  if (fr 0).region l then sole (fr 0).region l && tag dist (fr 1).region
  else if (fr 1).region l then sole (fr 1).region l && tag dist (fr 0).region
  else s l

theorem rightSlot (dist : Fin n) (fr : Fin 2 → Slot (Fin n)) (a : Fin 0 → Unit)
    (s : Store (Fin n) Bool) (l : Fin n) (h : (fr 1).region l = true) :
    family dist fr a s l = (sole (fr 1).region l && tag dist (fr 0).region) := by
  cases e : (fr 0).region l with
  | false => simp [family, h, e]
  | true => exact (ite_eq_left e).trans (overlap _ _ _ _ e h)

theorem legal (dist : Fin n) : Interprets (family dist) := by
  constructor
  · intro fr a s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false =>
      cases g : (fr 1).region l with
      | true => exact .inl ⟨1, g⟩
      | false => exact .inr (by simp [family, h, g])
  · rintro fr gr a s i diff ⟨p⟩
    have same : ∀ l : {x // (fr i).region x = true}, ∀ t,
        family dist fr a s l.val = family dist gr a t (p.to l).val := by
      intro l t
      have index : i = 0 ∨ i = 1 := by omega
      rcases index with rfl | rfl
      · simp [family, l.property, (p.to l).property, transport p l, diff 1 (by decide)]
      · rw [rightSlot _ _ _ _ _ l.property, rightSlot _ _ _ _ _ (p.to l).property,
          transport p l, diff 0 (by decide)]
    exact ⟨⟨p, fun l => same l _⟩, fun _ _ => ⟨p, fun l => same l _⟩⟩

/-- Ordered singleton slots with a possible mark on the second. -/
@[expose] def pair (a b : Fin n) (m : Bool := false) : Fin 2 → Slot (Fin n) :=
  fun i => if i = 0 then ⟨fun l => decide (l = a), false⟩ else ⟨fun l => decide (l = b), m⟩

/-- Page 28's actual equation, taking x, y, z to be distinct locations 0, 1, 2.
Both discarded slots are singletons disjoint from the target. -/
theorem printedEquation :
    let u := family (0 : Fin 3)
    Interprets u ∧ ∀ s, u (pair 0 2) Fin.elim0 s 2 ≠ u (pair 1 2) Fin.elim0 s 2 :=
  ⟨legal _, fun _ => (Ne.symm Bool.false_ne_true)⟩

/-- No choice of function depending only on identifier, position and footprint
can extract the second slot in these two marked variants. -/
theorem printedExtraction :
    let u := family (0 : Fin 3)
    Interprets u ∧ ¬∃ f : (Fin 0 → Unit) → Bool, ∀ s a,
      u (pair a 2 true) Fin.elim0 s 2 = f Fin.elim0 := by
  refine ⟨legal _, ?_⟩
  rintro ⟨f, h⟩
  let s : Store (Fin 3) Bool := fun _ => false
  exact (Ne.symm Bool.false_ne_true) ((h s 0).trans (h s 1).symm)

/-- Page 12's comparison, read as assertions about the resulting abstract
updates under Definition 12. The four cells x, y, w, z are 0, 1, 2, 3.
Simultaneously replacing both slots can change the first result. Swapping
the two slots need not change the result at x. -/
theorem printedOrder :
    let u := family (1 : Fin 4)
    Interprets u ∧ ∀ s,
      u (pair 0 1) Fin.elim0 s 0 ≠ u (pair 2 3) Fin.elim0 s 2 ∧
      u (pair 0 1) Fin.elim0 s 0 = u (pair 1 0) Fin.elim0 s 0 :=
  ⟨legal _, fun _ => ⟨(Ne.symm Bool.false_ne_true), rfl⟩⟩

end Tagged

end Papers.schematic_program_proofs_with_abstract_execution
