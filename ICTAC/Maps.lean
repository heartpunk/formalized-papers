module
public import ICTAC.Expr
@[expose] public section
namespace ICTAC

open Aexpr Bexpr

class HasEqb (X : Type) where
  eqb : X → X → Bool
  eqb_spec : ∀ x y, Bool.Reflects (eqb x y) (x = y)

open HasEqb

instance string_eqb : HasEqb string where
  eqb x y := decide (x = y)
  eqb_spec x y := by
    cases h : decide (x = y) <;> simp_all [Bool.Reflects]

instance nat_eqb : HasEqb Nat where
  eqb x y := decide (x = y)
  eqb_spec x y := by
    cases h : decide (x = y) <;> simp_all [Bool.Reflects]

variable {X A : Type}

theorem eqb_refl [HasEqb X] (x : X) : eqb x x = true := by
  have h := eqb_spec x x
  cases e : eqb x x <;> simp_all [Bool.Reflects]

theorem eqb_neq [HasEqb X] (x y : X) : eqb x y = false ↔ x ≠ y := by
  have h := eqb_spec x y
  cases e : eqb x y <;> simp_all [Bool.Reflects]

abbrev total_map (X A : Type) := X → A

def update [HasEqb X] (s : total_map X A) (x : X) (e : A) : total_map X A :=
  fun y => bif eqb x y then e else s y

def empty_map (x : A) : total_map X A := fun _ => x

theorem apply_empty (x : X) (v : A) : empty_map v x = v := rfl

theorem update_eq [HasEqb X] (x : X) (m : total_map X A) (v : A) :
    update m x v x = v := by simp [update, eqb_refl]

theorem update_neq [HasEqb X] (m : total_map X A) (x y : X) (v : A) (h : x ≠ y) :
    update m x v y = m y := by simp [update, (eqb_neq x y).mpr h]

theorem equal_maps {m m' : total_map X A} (h : m = m') (x : X) : m x = m' x :=
  congrFun h x

theorem update_shadow [HasEqb X] (m : total_map X A) (x : X) (v1 v2 : A) :
    update (update m x v1) x v2 = update m x v2 := by
  funext y
  unfold update
  cases eqb x y <;> rfl

theorem update_comm [HasEqb X] (m : total_map X A) (x1 x2 : X) (v1 v2 : A)
    (h : x1 ≠ x2) : update (update m x2 v2) x1 v1 = update (update m x1 v1) x2 v2 := by
  funext y
  by_cases e : x1 = y
  · subst y
    rw [update_eq, update_neq _ _ _ _ (Ne.symm h), update_eq]
  · rw [update_neq _ _ _ _ e]
    unfold update
    rw [(eqb_neq x1 y).mpr e]
    rfl

abbrev sub := total_map string Aexpr
def id_sub : sub := AVar
abbrev Valuation := total_map string Nat

def Aapply (s : sub) : Aexpr → Aexpr
  | AConst n => AConst n
  | AVar x => s x
  | APlus a b => APlus (Aapply s a) (Aapply s b)

theorem Aapply_id (e : Aexpr) : Aapply id_sub e = e := by
  induction e <;> simp_all [Aapply, id_sub]

def Bapply (s : sub) : Bexpr → Bexpr
  | BTrue => BTrue
  | BFalse => BFalse
  | BNot b => BNot (Bapply s b)
  | BAnd a b => BAnd (Bapply s a) (Bapply s b)
  | BLeq a b => BLeq (Aapply s a) (Aapply s b)

theorem Bapply_id (e : Bexpr) : Bapply id_sub e = e := by
  induction e <;> simp_all [Bapply, Aapply_id]

def Aeval (V : Valuation) : Aexpr → Nat
  | AConst n => n
  | AVar x => V x
  | APlus a b => Aeval V a + Aeval V b

def Beval (V : Valuation) : Bexpr → Bool
  | BTrue => true
  | BFalse => false
  | BNot b => !(Beval V b)
  | BAnd a b => Beval V a && Beval V b
  | BLeq a b => Nat.ble (Aeval V a) (Aeval V b)

def Comp (V : Valuation) (s : sub) : Valuation := fun x => Aeval V (s x)

theorem comp_sub (V : Valuation) (s : sub) (e : Aexpr) :
    Aeval (Comp V s) e = Aeval V (Aapply s e) := by
  induction e <;> simp_all [Aapply, Aeval, Comp]

theorem comp_subB (V : Valuation) (s : sub) (e : Bexpr) :
    Beval (Comp V s) e = Beval V (Bapply s e) := by
  induction e <;> simp_all [Bapply, Beval, comp_sub]

theorem asgn_sound (V : Valuation) (s : sub) (x : string) (e : Aexpr) :
    Comp V (update s x (Aapply s e)) = update (Comp V s) x (Aeval (Comp V s) e) := by
  funext y
  rw [comp_sub]
  unfold Comp update
  cases eqb x y <;> rfl

theorem comp_id (V : Valuation) : Comp V id_sub = V := rfl

end ICTAC
