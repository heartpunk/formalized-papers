module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


public import Papers.schematic_program_proofs_with_abstract_execution.Sets

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

/-- Sections 2.1 and 3.2.1 separate variable locations from field addresses. -/
inductive Address (X O F : Type) where
  /-- A program variable's name, independent of its current value. -/
  | pv (x : X)
  /-- A heap cell. -/
  | field (o : O) (f : F)
  deriving DecidableEq

/-- The two sorts of locations can share a single extensional store. -/
abbrev Store (L V : Type) := L → V

/-- Membership of a location set after evaluating its terms. -/
abbrev Region (L : Type) := L → Bool

variable {L V A B X O F : Type}

/-- Restrict to the named locations without identifying equal-valued locations. -/
def value (r : Region L) (s : Store L V) : Store {l // r l = true} V := fun l => s l.val

/-- Agreement on the values of all locations in a region. -/
def Agree (r : Region L) (s t : Store L V) : Prop := ∀ l, r l = true → s l = t l

theorem agree_iff {r : Region L} {s t : Store L V} :
    Agree r s t ↔ value r s = value r t :=
  ⟨fun h => funext fun l => h l.val l.property, fun h l hl => congrFun h ⟨l, hl⟩⟩

/-- Conditions involving a dynamic frame hold in the current interpretation. -/
def Apart (p q : Region L) : Prop := ∀ l, p l = true → q l = false

/-- Pointwise inclusion, used for overwrite checks. -/
def Covers (p q : Region L) : Prop := ∀ l, q l = true → p l = true

/-- Program variable location sets. -/
def singletonPV [DecidableEq X] (x : X) : Region (Address X O F)
  | .pv y => decide (x = y)
  | .field .. => false

/-- Retain heap addresses. -/
def heapLocs (r : Region (Address X O F)) : Region (Address X O F)
  | .pv _ => false
  | .field o f => r (.field o f)

/-- Retain variable names. -/
def pvLocs (r : Region (Address X O F)) : Region (Address X O F)
  | .pv x => r (.pv x)
  | .field .. => false

/-- Section 3.2.1's conditional renaming. -/
def anonPV (x : X) (r : Region (Address X O F)) (y : X) : Address X O F :=
  if r (.pv x) then .pv y else .pv x

/-- Replace a region of one heap by the corresponding region of a second heap. -/
def anon (s : Store L V) (r : Region L) (t : Store L V) : Store L V :=
  fun l => if r l then t l else s l

/-- A write set with its values. Writing back the old value differs from skipping. -/
abbrev Patch (L V : Type) := L → Option V

/-- Applying an update computes each patch in the pre-state. -/
def applyPatch (u : Patch L V) (s : Store L V) : Store L V :=
  fun l => (u l).getD (s l)

/-- Empty update. -/
def skip : Patch L V := fun _ => none

/-- Elementary assignment. -/
def write [DecidableEq L] (x : L) (v : V) : Patch L V :=
  fun l => if l = x then some v else none

/-- Parallel composition with the rightmost writer winning. -/
def par (u v : Patch L V) : Patch L V := fun l =>
  match v l with
  | some a => some a
  | none => u l

/-- Section 2.1 reduction from sequential to parallel updates. -/
theorem seqToPar (s : Store L V) (u : Patch L V) (v : Store L V → Patch L V) :
    applyPatch (par u (v (applyPatch u s))) s =
      applyPatch (v (applyPatch u s)) (applyPatch u s) := by
  funext l
  unfold applyPatch par
  cases h : v (fun l => (u l).getD (s l)) l <;> rfl

theorem applyOnTarget [DecidableEq L] (s : Store L V) (x : L) (v : V) :
    applyPatch (write x v) s x = v := by simp [applyPatch, write]

theorem assignmentTrace (s : Store Bool Nat) :
    let t := applyPatch (write false 17) s
    let w := applyPatch (write true (t false)) t
    let z := applyPatch (write false 42) w
    z = applyPatch (par (write true 17) (write false 42)) s ∧ z true > 0 := by
  constructor
  · funext l
    cases l <;> rfl
  · exact Nat.zero_lt_succ _

/-- The frame discipline on a concrete patch. -/
def Within (u : Patch L V) (r : Region L) : Prop := ∀ l, r l = false → u l = none

/-- A compulsory write is a write even if it happens to restore the old value. -/
def Writes (u : Patch L V) (r : Region L) : Prop := ∀ l, r l = true → ∃ v, u l = some v

/-- A k-ary frame with independent tags. -/
structure Slot (L : Type) where
  /-- Each evaluated left-hand term can denote several locations. -/
  region : Region L
  /-- The exclamation mark in Definition 12. -/
  must : Bool

/-- Membership in the union of all assignable slots. -/
def inFrame {n : Nat} (fr : Fin n → Slot L) (l : L) : Prop :=
  ∃ i, (fr i).region l = true

/-- A bijection witnessing equal cardinalities of the evaluated location sets. -/
structure Pairing (r q : Region L) where
  /-- Transport in the forward direction. -/
  to : {l // r l = true} → {l // q l = true}
  /-- Transport in the opposite direction. -/
  back : {l // q l = true} → {l // r l = true}
  /-- Forward then backward. -/
  left : ∀ l, back (to l) = l
  /-- Backward then forward. -/
  right : ∀ l, to (back l) = l

/-- Definition 11. Fixing the identifier fixes both arities. -/
abbrev Family (n m : Nat) (L V A : Type) :=
  (Fin n → Slot L) → (Fin m → A) → Store L V → Store L V

/-- Definition 12. Change one slot, use the same arguments, and compare after copying
just the corresponding cell. Compulsory slots must also agree without the copy. -/
def Interprets [DecidableEq L] {n m : Nat} (u : Family n m L V A) : Prop :=
  (∀ fr a s l, inFrame fr l ∨ s l = u fr a s l) ∧
  ∀ fr fr' a s i, (∀ j, j ≠ i → fr j = fr' j) →
    Nonempty (Pairing (fr i).region (fr' i).region) →
    (∃ f : Pairing (fr i).region (fr' i).region, ∀ l,
      u fr a s l.val = u fr' a (applyPatch (write (f.to l).val (s l.val)) s) (f.to l).val) ∧
    ((fr i).must = true → (fr' i).must = true →
      ∃ f : Pairing (fr i).region (fr' i).region, ∀ l, u fr a s l.val = u fr' a s (f.to l).val)

/-- Definition 13, evaluating each argument in the pre-state. -/
def evaluate {n m : Nat} (u : Family n m L V A) (fr : Fin n → Slot L)
    (args : Fin m → Store L V → A) (s : Store L V) : Store L V :=
  u fr (fun i => args i s) s

/-- Precomposition of the argument terms alone. It leaves the transformer input alone. -/
theorem precomposeArguments {n m : Nat} (u : Family n m L V A) (fr : Fin n → Slot L)
    (args : Fin m → Store L V → A) (w : Store L V → Store L V) (s : Store L V) :
    u fr (fun i => args i (w s)) s = evaluate u fr (fun i => args i ∘ w) s := rfl

/-- The same function of arguments is written everywhere in the single slot. -/
def fill {m : Nat} (f : (Fin m → A) → V) : Family 1 m L V A :=
  fun fr a s => anon s (fr 0).region (fun _ => f a)

theorem fillLegal [DecidableEq L] {m : Nat} (f : (Fin m → A) → V) :
    Interprets (L := L) (fill f) := by
  constructor
  · intro fr a s l
    cases h : (fr 0).region l with
    | true => exact .inl ⟨0, h⟩
    | false => exact .inr (by simp [fill, anon, h])
  · rintro fr g a s i _ ⟨b⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    refine ⟨⟨b, ?_⟩, fun _ _ => ⟨b, ?_⟩⟩ <;>
      intro l <;> simp [fill, anon, l.property, (b.to l).property]

end Papers.schematic_program_proofs_with_abstract_execution
