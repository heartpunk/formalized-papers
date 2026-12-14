module
public import ICTAC.BigStep
@[expose] public section
namespace ICTAC
open While Stmt Aexpr Bexpr

def option_apply {A B : Type} (f : Option (A → B)) (a : A) : Option B :=
  match f with
  | none => none
  | some g => some (g a)

#reduce option_apply (denot_fun
  (SIf (BLeq X (AConst 10))
    (SSeq (SAsgn X (APlus X (AConst 1))) (SIf (BLeq X (AConst 5)) (SAsgn Y (APlus X X)) SSkip))
    (SAsgn Y (AConst 42))) (empty_map 11)) Y

def branch_example := SIf (BLeq X (AConst 0))
  (SIf (BLeq (AConst 1) (AConst 0)) (SAsgn X (AConst 42)) (SAsgn X (AConst 0)))
  (SIf (BLeq (AConst 1) (AConst 0)) (SAsgn X (AConst 42)) (SAsgn X (AConst 1)))

theorem branch_1 : denot__S branch_example (fun v => update v X 42,Empty_set) := by
  let F : Valuation → Valuation := fun v => update v X 42
  let G := denot__B (BLeq (AConst 1) (AConst 0))
  refine Or.inl ⟨F,Intersection Full_set G,Or.inl ⟨F,Full_set,rfl,rfl,rfl⟩,rfl,?_⟩
  funext v
  simp [Intersection,Full_set,Empty_set,G,denot__B,Beval,Aeval,Nat.ble_eq]

theorem branch_2 : denot__S branch_example (fun v => update v X 42,Empty_set) := by
  let F : Valuation → Valuation := fun v => update v X 42
  let G := denot__B (BLeq (AConst 1) (AConst 0))
  refine Or.inr ⟨F,Intersection Full_set G,Or.inl ⟨F,Full_set,rfl,rfl,rfl⟩,rfl,?_⟩
  funext v
  simp [Intersection,Full_set,Empty_set,Complement,G,denot__B,Beval,Aeval,Nat.ble_eq]

theorem branch_3 : denot__S branch_example (fun v => update v X 0,fun v => v X = 0) := by
  let F : Valuation → Valuation := fun v => update v X 0
  let G := denot__B (BLeq (AConst 1) (AConst 0))
  refine Or.inl ⟨F,Intersection Full_set (Complement G),Or.inr ⟨F,Full_set,rfl,rfl,rfl⟩,rfl,?_⟩
  funext v
  simp [Intersection,Full_set,Complement,G,denot__B,Beval,Aeval,Nat.ble_eq]

theorem branch_4 : denot__S branch_example (fun v => update v X 1,fun v => v X > 0) := by
  let F : Valuation → Valuation := fun v => update v X 1
  let G := denot__B (BLeq (AConst 1) (AConst 0))
  refine Or.inr ⟨F,Intersection Full_set (Complement G),Or.inr ⟨F,Full_set,rfl,rfl,rfl⟩,rfl,?_⟩
  funext v
  simp [Intersection,Full_set,Complement,G,denot__B,Beval,Aeval,Nat.ble_eq,Nat.pos_iff_ne_zero]

theorem leb_correct_neg (n m : Nat) (h : Nat.ble n m ≠ true) : ¬ n ≤ m :=
  fun k => h (Nat.ble_eq.mpr k)

def loop_example := SWhile (BLeq X (AConst 10)) (SAsgn X (APlus X (AConst 1)))
theorem loop_0 : denot__S loop_example (fun v => v,fun v => v X > 10) := by
  have e : (fun v : Valuation => v X > 10) = Complement (denot__B (BLeq X (AConst 10))) := by
    funext v; simp [Complement,denot__B,Beval,Aeval,Nat.ble_eq]
  rw [e]
  exact denot_while0__S _ _
end ICTAC
