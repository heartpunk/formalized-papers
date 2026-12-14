module
public import TCS.Expr
@[expose] public section
namespace TCS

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
  | BImpl a b => BImpl (Bapply s a) (Bapply s b)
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
  | BImpl a b => !(Beval V a) || Beval V b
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


theorem asgn_sound' (V : Valuation) (x : string) (e : Aexpr) :
    Comp V (update id_sub x e) = update V x (Aeval V e) := by
  simpa only [comp_id,Aapply_id] using asgn_sound V id_sub x e

def denot_sub (s : sub) : Valuation → Valuation := fun v => Comp v s
theorem denot_id_sub : denot_sub id_sub = fun v => v := rfl

def compose_subs (s t : sub) : sub := fun x => Aapply s (t x)

theorem compose_subs_id (s : sub) : compose_subs id_sub s = s := funext fun _ => Aapply_id _
theorem compose_subs_id' (s : sub) : compose_subs s id_sub = s := rfl

theorem Aapply_compose (s t : sub) (e : Aexpr) :
    Aapply s (Aapply t e) = Aapply (compose_subs s t) e := by
  induction e with
  | APlus _ _ i j => simp only [Aapply,i,j]
  | _ => rfl

theorem Bapply_compose (s t : sub) (b : Bexpr) :
    Bapply s (Bapply t b) = Bapply (compose_subs s t) b := by
  induction b <;> simp_all only [Bapply,Aapply_compose]

theorem compose_subs_assoc (s t r : sub) :
    compose_subs s (compose_subs t r) = compose_subs (compose_subs s t) r :=
  funext fun x => Aapply_compose s t (r x)
theorem compose_comp (v : Valuation) (s t : sub) :
    Comp v (compose_subs s t) = (fun x => Comp (Comp v s) t x) :=
  funext fun x => (comp_sub v s (t x)).symm
theorem compose_sub_spec (s t : sub) :
    denot_sub (compose_subs s t) = fun v => denot_sub t (denot_sub s v) :=
  funext fun v => compose_comp v s t

theorem asgn_compose (s : sub) (x : string) (e : Aexpr) :
    update s x (Aapply s e) = compose_subs s (update id_sub x e) := by
  funext y
  unfold compose_subs update
  cases eqb x y <;> rfl

theorem asgn_compose' (s t : sub) (x : string) (e : Aexpr) :
    update (compose_subs s t) x (Aapply (compose_subs s t) e) =
      compose_subs s (update t x (Aapply t e)) := by
  rw [asgn_compose,asgn_compose t,compose_subs_assoc]


abbrev Ensemble (X : Type) := X → Prop
def Full_set {X : Type} : Ensemble X := fun _ => True
def Empty_set {X : Type} : Ensemble X := fun _ => False
def Singleton {X : Type} (x : X) : Ensemble X := fun y => y = x
def Intersection {X : Type} (A B : Ensemble X) : Ensemble X := fun x => A x ∧ B x
def Complement {X : Type} (A : Ensemble X) : Ensemble X := fun x => ¬ A x
def Union {X : Type} (A B : Ensemble X) : Ensemble X := fun x => A x ∨ B x
def Included {X : Type} (A B : Ensemble X) := ∀ x, A x → B x
def denot__B (g : Bexpr) : Ensemble Valuation := fun v => Beval v g = true
theorem denotB_true (v : Valuation) (g : Bexpr) : denot__B g v ↔ Beval v g = true := Iff.rfl
theorem denotB_false (v : Valuation) (g : Bexpr) :
    Complement (denot__B g) v ↔ Beval v g = false := by simp [Complement, denot__B]
theorem denotB_top : denot__B .BTrue = Full_set := by funext v; simp [denot__B, Beval, Full_set]
theorem denotB_bot : denot__B .BFalse = Empty_set := by funext v; simp [denot__B, Beval, Empty_set]
theorem denotB_neg (g : Bexpr) : denot__B (.BNot g) = Complement (denot__B g) := by
  funext v; simp [denot__B, Beval, Complement]
theorem denotB_and (g h : Bexpr) : denot__B (.BAnd g h) = Intersection (denot__B g) (denot__B h) := by
  funext v; simp [denot__B, Beval, Intersection]

theorem denotB_impl (b c : Bexpr) :
    denot__B (.BImpl b c) = Union (Complement (denot__B b)) (denot__B c) := by
  funext v; simp [denot__B,Beval,Union,Complement]
end TCS
