module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Rewriting

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Rewrite

variable {L V : Type}

/-- One already evaluated member of a parallel block. Concrete entries have
no abstract identifier. All entries refer to the same initial state. -/
structure Entry (L V : Type) where
  /-- Some for an abstract update, ordered lexicographically. -/
  name : Option (List Char)
  /-- Actual assignments, including any marked write of its own old value. -/
  patch : Patch L V

/-- Lexicographic order by Unicode scalar values, including proper prefixes. -/
def lexical : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x.toNat = y.toNat then lexical xs ys else decide (x.toNat < y.toNat)

theorem lexTrans (xs ys zs : List Char) :
    lexical xs ys = true → lexical ys zs = true → lexical xs zs = true := by
  induction xs generalizing ys zs with
  | nil => exact fun _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact fun h => (Bool.false_ne_true h).elim
    | cons y ys =>
      cases zs with
      | nil => exact fun _ h => (Bool.false_ne_true h).elim
      | cons z zs =>
        simp only [lexical]
        by_cases xy : x.toNat = y.toNat
        · rw [ite_eq_left xy, xy]
          by_cases yz : y.toNat = z.toNat
          · rw [ite_eq_left yz, ite_eq_left yz]
            exact ih ys zs
          · rw [ite_eq_right yz, ite_eq_right yz]
            exact fun _ h => h
        · rw [ite_eq_right xy]
          intro h
          have hxy := of_decide_eq_true h
          by_cases yz : y.toNat = z.toNat
          · rw [ite_eq_left yz, ite_eq_right (show x.toNat ≠ z.toNat by omega)]
            exact fun _ => decide_eq_true (by omega)
          · rw [ite_eq_right yz]
            intro g
            have hyz := of_decide_eq_true g
            rw [ite_eq_right (show x.toNat ≠ z.toNat by omega)]
            exact decide_eq_true (Nat.lt_trans hxy hyz)

theorem lexTotal (xs ys : List Char) : (lexical xs ys || lexical ys xs) = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [lexical]
      by_cases h : x.toNat = y.toNat
      · rw [ite_eq_left h, ite_eq_left h.symm]
        exact ih ys
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        cases Nat.lt_or_gt_of_ne h with
        | inl lt => rw [decide_eq_true lt]; rfl
        | inr gt => rw [decide_eq_true gt, Bool.or_true]

/-- Compare two names, putting concrete assignments after all abstract updates. -/
def byName : Option (List Char) → Option (List Char) → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => lexical x y

/-- A block is in the normal form of page 28 when all pairs are in this order. -/
def before (a b : Entry L V) := byName a.name b.name

theorem orderTrans (a b c : Entry L V) :
    before a b = true → before b c = true → before a c = true := by
  unfold before
  cases a.name <;> cases b.name <;> cases c.name <;> simp [byName]
  exact lexTrans _ _ _

theorem orderTotal (a b : Entry L V) : (before a b || before b a) = true := by
  unfold before
  cases a.name <;> cases b.name <;> first | rfl | exact lexTotal _ _

/-- Construct the normal form for a conflict-free parallel block. -/
def normalize (xs : List (Entry L V)) := xs.mergeSort before

/-- Rightmost assignment wins, regardless of whether the block is conflict-free. -/
def block : List (Entry L V) → Patch L V
  | [] => skip
  | x :: xs => par x.patch (block xs)

/-- Independence of the actual assignments of two entries. -/
def Independent (x y : Entry L V) : Prop :=
  ∀ l, x.patch l = none ∨ y.patch l = none

theorem independentFrames (x y : Entry L V) {a b : Region L}
    (hx : Within x.patch a) (hy : Within y.patch b) (disjoint : Apart a b) :
    Independent x y := by
  intro l
  cases h : a l with
  | false => exact .inl (hx l h)
  | true => exact .inr (hy l (disjoint l h))

/-- With at most one writer, the value is characterized by membership alone. -/
theorem uniqueWriter {xs : List (Entry L V)} (ok : xs.Pairwise Independent) (l : L) (v : V) :
    block xs l = some v ↔ ∃ x, x ∈ xs ∧ x.patch l = some v := by
  induction xs generalizing v with
  | nil => simp [block, skip]
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ok
    constructor
    · intro h
      cases e : block xs l with
      | none =>
        exact ⟨x, List.mem_cons_self, by simpa [block, par, e] using h⟩
      | some w =>
        have hw : w = v := by simpa [block, par, e] using h
        subst w
        obtain ⟨y, hy, hit⟩ := (ih tail v).mp e
        exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · rintro ⟨y, hy, hit⟩
      cases hy with
      | head =>
        cases e : block xs l with
        | none => simp [block, par, e, hit]
        | some w =>
          have existsW := ih tail w
          obtain ⟨z, hz, he⟩ := existsW.mp e
          have cannot := head z hz l
          simp [hit, he] at cannot
      | tail _ hy =>
        have e := (ih tail v).mpr ⟨y, hy, hit⟩
        simp [block, par, e]

/-- Stable sorting is our implementation of the stated normal form. The theorem
checks the order, multiplicities and denotation of the whole output. -/
theorem normalForm (xs : List (Entry L V)) (ok : xs.Pairwise Independent) :
    (normalize xs).Pairwise (fun a b => before a b = true) ∧
      (normalize xs).Perm xs ∧ block (normalize xs) = block xs := by
  have p : (normalize xs).Perm xs := List.mergeSort_perm _ _
  have sorted := List.pairwise_mergeSort orderTrans orderTotal xs
  have ok' := (List.Perm.pairwise_iff (R := Independent) (fun h l => (h l).symm) p).mpr ok
  refine ⟨sorted, p, ?_⟩
  funext l
  have transport (v : V) : block (normalize xs) l = some v ↔ block xs l = some v := by
    rw [uniqueWriter ok' l v, uniqueWriter ok l v]
    simp only [p.mem_iff]
  cases e : block xs l with
  | some v => exact (transport v).mpr e
  | none =>
    cases z : block (normalize xs) l with
    | none => rfl
    | some v =>
      have bad := (transport v).mp z
      rw [e] at bad
      contradiction

end Rewrite

end Papers.schematic_program_proofs_with_abstract_execution
