module
@[expose] public section
namespace ICTAC

inductive lessdef {A : Type} : Option A → Option A → Prop where
  | lessdef_none (oa : Option A) : lessdef none oa
  | lessdef_some (a : A) : lessdef (some a) (some a)

scoped infix:50 " <<= " => lessdef

theorem lessdef_refl {X : Type} (x : Option X) : x <<= x := by cases x <;> constructor

def option_bind {X Y : Type} (m : Option X) (f : X → Option Y) : Option Y :=
  match m with
  | none => none
  | some x => f x

def option_compose {X Y Z : Type} (f : X → Option Y) (g : Y → Option Z) : X → Option Z :=
  fun x => option_bind (f x) g

def option_lift {X Y : Type} (f : X → Y) : X → Option Y := fun x => some (f x)

theorem option_bind_mono (X Y : Type) (x x' : Option X) (f f' : X → Option Y)
    (h : x <<= x') (hf : ∀ y, f y <<= f' y) : option_bind x f <<= option_bind x' f' := by
  cases h with
  | lessdef_none => exact .lessdef_none _
  | lessdef_some a => exact hf a

theorem option_inversion {X Y : Type} {x : Option X} {f : X → Option Y} {y : Y}
    (h : option_bind x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩

variable {A : Type} (f : Nat → Option A)
  (f_mono : ∀ i j, i ≤ j → f i <<= f j)

/-- The rule used from Rocq Logic.Description. Only a unique witness can be extracted. -/
noncomputable def constructive_definite_description {X : Type} (P : X → Prop)
    (h : ∃ x, P x ∧ ∀ y, P y → x = y) : {x // P x} :=
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

noncomputable def limit_exists : {lim : Option A // ∃ i, ∀ j, i ≤ j → f j = lim} := by
  apply constructive_definite_description
  rcases Classical.em (∀ i, f i = none) with div | term
  · refine ⟨none, ⟨0, fun j _ => div j⟩, ?_⟩
    rintro lim ⟨i, hi⟩
    exact (div i).symm.trans (hi i (Nat.le_refl i))
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp term
    have stable (j : Nat) (h : i ≤ j) : f j = f i := by
      have hj := f_mono i j h
      generalize f i = a at hi hj ⊢
      generalize f j = b at hj ⊢
      cases hj with
      | lessdef_none => contradiction
      | lessdef_some => rfl
    refine ⟨f i, ⟨i, stable⟩, ?_⟩
    rintro lim ⟨k, hk⟩
    exact (stable (max i k) (Nat.le_max_left i k)).symm.trans (hk _ (Nat.le_max_right i k))

noncomputable def limit : Option A := (limit_exists f f_mono).val

include f_mono in
theorem limit_charact : ∃ i, ∀ j, i ≤ j → f j = limit f f_mono :=
  (limit_exists f f_mono).property

end ICTAC
