module
public import TCS.Maps
@[expose] public section
namespace TCS

theorem nat_eq_dec (n m : Nat) : n = m ∨ n ≠ m := Decidable.em _
section
variable {X Y Z I : Type}
def sub_singleton (A : Ensemble X) := A = Empty_set ∨ ∃ x, A = Singleton x
theorem sub_singleton_empty : sub_singleton (Empty_set (X := X)) := .inl rfl
theorem sub_singleton_singleton (x : X) : sub_singleton (Singleton x) := .inr ⟨x,rfl⟩
theorem singleton_not_empty (x : X) : Empty_set ≠ Singleton x := by
  intro e
  have h : Empty_set x := by rw [e]; rfl
  exact h

def set_compose (f : X → Ensemble Y) (g : Y → Ensemble Z) : X → Ensemble Z :=
  fun x z => ∃ y, f x y ∧ g y z

section
variable (X : Type) (A B C : Ensemble X)
theorem intersect_full : Intersection Full_set A = A := by
  funext x; exact true_and (A x)
theorem intersect_comm : Intersection A B = Intersection B A := by
  funext x; exact propext and_comm
theorem intersect_assoc : Intersection A (Intersection B C) = Intersection (Intersection A B) C := by
  funext x; exact propext and_assoc.symm
end


theorem intersect_full' (A : Ensemble X) : Intersection A Full_set = A := by
  rw [intersect_comm,intersect_full]
def inverse_image (F : X → X) (B : Ensemble X) : Ensemble X := fun x => B (F x)
theorem inverse_id (A : Ensemble X) : inverse_image (fun x => x) A = A := rfl
theorem inverse_full (F : X → X) : inverse_image F Full_set = Full_set := rfl
theorem inverse_empty (F : X → X) : inverse_image F Empty_set = Empty_set := rfl
theorem inverse_complement (F : X → X) (B : Ensemble X) :
    inverse_image F (Complement B) = Complement (inverse_image F B) := rfl
theorem inverse_intersection (F : X → X) (A B : Ensemble X) :
    inverse_image F (Intersection A B) = Intersection (inverse_image F A) (inverse_image F B) := rfl
theorem inverse_inverse (F G : X → X) (B : Ensemble X) :
    inverse_image F (inverse_image G B) = inverse_image (fun x => G (F x)) B := rfl
theorem inverse_union (f : X → X) (A B : Ensemble X) :
    inverse_image f (Union A B) = Union (inverse_image f A) (inverse_image f B) := rfl

inductive Union_Fam {X I : Type} (Fs : I → Ensemble X) : X → Prop where
  | Fam_intro {i x} : Fs i x → Union_Fam Fs x


theorem fam_iff (F : I → Ensemble X) (x : X) : Union_Fam F x ↔ ∃ i, F i x := by
  constructor
  · rintro ⟨h⟩; exact ⟨_,h⟩
  · rintro ⟨_,h⟩; exact .Fam_intro h

theorem union_fam_singleton (d : ∀ i j : I, i = j ∨ i ≠ j) (F : I → Ensemble X) (x : X)
    (h : ∃ i, F i = Singleton x ∧ ∀ j, j ≠ i → F j = Empty_set) : Union_Fam F = Singleton x := by
  obtain ⟨i,e,k⟩ := h
  funext y; apply propext
  rw [fam_iff]
  constructor
  · rintro ⟨j,l⟩
    rcases d j i with rfl|n
    · rwa [e] at l
    · rw [k j n] at l; exact False.elim l
  · intro l; exact ⟨i,by rwa [e]⟩

theorem union_fam_empty (F : I → Ensemble X) (h : ∀ i, F i = Empty_set) : Union_Fam F = Empty_set := by
  funext x; simp [fam_iff,h,Empty_set]

theorem union_fam_sub_singleton (d : ∀ i j : I, i = j ∨ i ≠ j) (F : I → Ensemble X)
    (h : (∃ x i, F i = Singleton x ∧ ∀ j, j ≠ i → F j = Empty_set) ∨ ∀ i, F i = Empty_set) :
    sub_singleton (Union_Fam F) := by
  rcases h with ⟨x,k⟩|k
  · exact .inr ⟨x,union_fam_singleton d F x k⟩
  · exact .inl (union_fam_empty F k)

variable (f : X → Ensemble Y) (g : Y → Ensemble Z) (x : X) (y : Y) (z : Z)
theorem set_compose_singleton_first (h : f x = Singleton y) : set_compose f g x = g y := by
  funext v; simp [set_compose,h,Singleton]
theorem set_compose_singleton (i : f x = Singleton y) (j : g y = Singleton z) :
    set_compose f g x = Singleton z := (set_compose_singleton_first f g x y i).trans j
theorem singleton_inv (x' : X) : Singleton x = Singleton x' ↔ x = x' :=
  ⟨fun h => show Singleton x' x from h ▸ (show Singleton x x from rfl),congrArg Singleton⟩
theorem set_compose_empty (h : f x = Empty_set) : set_compose f g x = Empty_set := by
  funext v; simp [set_compose,h,Empty_set]
theorem set_compose_inv (h : set_compose f g x = Singleton z) (y : Y) (i : f x y) :
    Included (g y) (Singleton z) := by
  intro v j; rw [← h]; exact ⟨y,i,j⟩
theorem set_compose_inv' (h : set_compose f g x = Singleton z) :
    ∃ u, f x u ∧ Included (g u) (Singleton z) := by
  have k : set_compose f g x z := by rw [h]; rfl
  obtain ⟨u,i,_⟩ := k
  exact ⟨u,i,set_compose_inv f g x z h u i⟩
theorem union_unit_r (A : Ensemble X) : Union A Empty_set = A := by funext v; simp [Union,Empty_set]
theorem union_unit_l (A : Ensemble X) : Union Empty_set A = A := by funext v; simp [Union,Empty_set]
theorem sub_singleton_set_compose_first (i : sub_singleton (f x)) (j : ∀ u, sub_singleton (g u)) :
    sub_singleton (set_compose f g x) := by
  rcases i with h|⟨u,h⟩
  · exact .inl (set_compose_empty f g x h)
  · rw [set_compose_singleton_first f g x u h]; apply j
theorem sub_singleton_set_compose_snd (i : f x = Singleton y) (j : sub_singleton (g y)) :
    sub_singleton (set_compose f g x) := by rwa [set_compose_singleton_first f g x y i]
theorem sub_singleton_if (b : Bool) (u : X) : sub_singleton (bif b then Singleton u else Empty_set) := by
  cases b; exact sub_singleton_empty; exact sub_singleton_singleton _
theorem sub_singleton_if' (b : Bool) (u : X) : sub_singleton (bif b then Empty_set else Singleton u) := by
  cases b; exact sub_singleton_singleton _; exact sub_singleton_empty
end

section
variable {A : Type} {R : A → A → Prop}

inductive clos_refl_trans_n1 {X : Type} (r : X → X → Prop) (x : X) : X → Prop where
  | refl : clos_refl_trans_n1 r x x
  | tail {y z} : r y z → clos_refl_trans_n1 r x y → clos_refl_trans_n1 r x z

inductive clos_refl_trans_1n {X : Type} (r : X → X → Prop) : X → X → Prop where
  | refl {x} : clos_refl_trans_1n r x x
  | head {x y z} : r x y → clos_refl_trans_1n r y z → clos_refl_trans_1n r x z

theorem clos_rtn1_trans {x y z : A} (i : clos_refl_trans_n1 R x y)
    (j : clos_refl_trans_n1 R y z) : clos_refl_trans_n1 R x z := by
  induction j with
  | refl => exact i
  | tail e _ ih => exact .tail e ih

theorem clos_rtn1_rt1n {x y : A} (i : clos_refl_trans_n1 R x y) :
    clos_refl_trans_1n R x y := by
  induction i with
  | refl => exact .refl
  | tail e prev ih =>
    clear prev
    revert e
    induction ih with
    | refl => exact fun e => .head e .refl
    | head a _ k => exact fun e => .head a (k e)

theorem clos_rt1n_rtn1 {x y : A} (i : clos_refl_trans_1n R x y) :
    clos_refl_trans_n1 R x y := by
  induction i with
  | refl => exact .refl
  | head e _ ih => exact clos_rtn1_trans (.tail e .refl) ih

theorem clos_rt1n_rtn1_iff (x y : A) :
    clos_refl_trans_1n R x y ↔ clos_refl_trans_n1 R x y :=
  ⟨clos_rt1n_rtn1,clos_rtn1_rt1n⟩

theorem clos_rtn1_refl (x : A) : clos_refl_trans_n1 R x x := .refl

theorem app_tail_inj (t s u : List A) (h : t ++ s = t ++ u) : s = u :=
  List.append_cancel_left h

theorem app_nil_unique_r (t s : List A) (h : t = t ++ s) : s = [] :=
  List.append_cancel_left (show t ++ s = t ++ [] by simpa using h.symm)

theorem app_nil_unique_l (t s : List A) (h : t = s ++ t) : s = [] :=
  by
    have e := congrArg List.length h.symm
    rw [List.length_append] at e
    exact List.eq_nil_of_length_eq_zero (Nat.add_right_cancel (e.trans (Nat.zero_add _).symm))
end


def option_bind {X Y : Type} (m : Option X) (f : X → Option Y) : Option Y :=
  match m with
  | none => none
  | some x => f x

def option_compose {X Y Z : Type} (f : X → Option Y) (g : Y → Option Z) : X → Option Z :=
  fun x => option_bind (f x) g

def option_lift {X Y : Type} (f : X → Y) : X → Option Y := fun x => some (f x)


theorem option_inversion {X Y : Type} {x : Option X} {f : X → Option Y} {y : Y}
    (h : option_bind x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩


theorem option_inversion' {X Y : Type} {x : Option X} {f : X → Option Y} {y : Y}
    (h : ∃ a, x = some a ∧ f a = some y) : option_bind x f = some y := by
  obtain ⟨_,rfl,h⟩ := h; exact h
theorem some_not_none {X : Type} (x : X) : some x ≠ none := by intro h; cases h
theorem option_inversion_none {X Y : Type} (x : Option X) (f : X → Option Y)
    (h : option_bind x f = none) : x = none ∨ ∃ a, x = some a ∧ f a = none := by
  cases x with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,rfl,h⟩

section
variable {X : Type}
def n_fold : Nat → (X → X) → X → X
  | 0, _, x => x
  | n+1, g, x => g (n_fold n g x)
theorem n_fold_inversion (n : Nat) (g : X → X) (x : X) :
    g (n_fold n g x) = n_fold (n+1) g x := rfl
theorem n_fold_step (n : Nat) (g : X → X) (x y : X) (h : n_fold (n+1) g x = y) :
    ∃ z, n_fold n g x = z ∧ g z = y := ⟨_, rfl, h⟩
theorem n_fold_construct (n : Nat) (g : X → X) (x y z : X)
    (h : n_fold n g x = y) (k : g y = z) : n_fold (n+1) g x = z := (congrArg g h).trans k
def n_fold_set : Nat → (X → Ensemble X) → X → Ensemble X
  | 0, _ => Singleton
  | n+1, f => set_compose f (n_fold_set n f)

theorem sub_singleton_n_fold_set (n : Nat) (f : X → Ensemble X) (x : X)
    (h : ∀ a, sub_singleton (f a)) : sub_singleton (n_fold_set n f x) := by
  induction n generalizing x with
  | zero => exact sub_singleton_singleton _
  | succ n ih => exact sub_singleton_set_compose_first _ _ _ (h x) ih
end

section
variable {A : Type}
theorem head_app (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (xs ++ [x]).headD d = xs.headD d := by cases xs <;> simp_all
theorem last_cons (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (x::xs).getLastD d = xs.getLastD d := by cases xs <;> simp_all
theorem last_non_empty (xs : List A) (h : xs ≠ []) (d e : A) :
    xs.getLastD d = xs.getLastD e := by cases xs <;> simp_all [List.getLastD]
theorem head_non_empty (xs : List A) (h : xs ≠ []) (d e : A) :
    xs.headD d = xs.headD e := by cases xs <;> simp_all
theorem nth_cons (xs : List A) (j : Nat) (x : A) (_ : xs ≠ []) (d : A) :
    (List.drop (j) xs).headD d = (List.drop (j+1) (x::xs)).headD d := by rfl
theorem nth_last (xs : List A) (d : A) :
    xs.getLastD d = (List.drop (xs.length.pred) xs).headD d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [last_cons _ _ (by simp),ih]; rfl
theorem nth_length_cons (xs : List A) (x : A) (h : xs ≠ []) (d : A) :
    (List.drop (xs.length) (x::xs)).headD d = xs.getLastD d := by
  rw [nth_last]; cases xs; contradiction; rfl
theorem nth_length_app (xs : List A) (x : A) (_ : xs ≠ []) (d : A) :
    (List.drop (xs.length) (xs ++ [x])).headD d = x := by simp
theorem length_one_iff_singl (l : List A) : l.length = 1 ↔ ∃ a, l = [a] :=
  List.length_eq_one_iff
theorem length_two_iff (l : List A) : l.length = 2 ↔ ∃ a b, l = [a,b] := by
  cases l <;> simp [List.length_eq_one_iff]
theorem length_SSm_iff (l : List A) (m : Nat) :
    l.length = m+2 ↔ ∃ a b u, l = [a] ++ u ++ [b] ∧ u.length = m := by
  constructor
  · cases l with
    | nil => exact fun h => Nat.noConfusion h
    | cons x xs =>
      intro h
      have ne : xs ≠ [] := by intro e; subst xs; exact Nat.noConfusion (Nat.succ.inj h)
      exact ⟨x,xs.getLast ne,xs.dropLast,by simp [List.dropLast_concat_getLast ne],by rw [List.length_dropLast,Nat.succ.inj h]; rfl⟩
  · rintro ⟨a,b,u,rfl,h⟩; rw [List.singleton_append,List.length_append,List.length_cons,h]; rfl
end
end TCS
