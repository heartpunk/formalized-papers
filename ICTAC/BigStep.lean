module
public import ICTAC.Limits
public import ICTAC.Maps
public import ICTAC.Syntax

@[expose] public section
namespace ICTAC
open While Stmt

def loop_fuel__C : Nat → (Valuation → Option Valuation) → Bexpr → Valuation → Option Valuation
  | 0, _, _, _ => none
  | n+1, f, b, V =>
    bif Beval V b then option_bind (f V) (loop_fuel__C n f b) else some V

theorem loop_mono (i j : Nat) (f : Valuation → Option Valuation) (b : Bexpr)
    (V : Valuation) (h : i ≤ j) : loop_fuel__C i f b V <<= loop_fuel__C j f b V := by
  induction i generalizing j V with
  | zero => exact .lessdef_none _
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero i h)
    | succ j =>
      rw [loop_fuel__C, loop_fuel__C]
      cases Beval V b
      · exact .lessdef_some _
      · exact option_bind_mono _ _ _ _ _ _ (lessdef_refl _) (fun v => ih j v (Nat.le_of_succ_le_succ h))

noncomputable def loop__C (f : Valuation → Option Valuation) (b : Bexpr) (V : Valuation) :=
  limit (fun n => loop_fuel__C n f b V) (fun i j => loop_mono i j f b V)

noncomputable def denot_fun : Stmt → Valuation → Option Valuation
  | .SSkip, V => some V
  | .SAsgn x e, V => some (update V x (Aeval V e))
  | .SSeq p q, V => option_bind (denot_fun p V) (denot_fun q)
  | .SIf b p q, V => bif Beval V b then denot_fun p V else denot_fun q V
  | .SWhile b p, V => loop__C (denot_fun p) b V

variable (f : Valuation → Option Valuation) (b : Bexpr) (V : Valuation)

theorem loop_charact__C : ∃ i, ∀ j, i ≤ j → loop_fuel__C j f b V = loop__C f b V :=
  limit_charact _ (fun i j => loop_mono i j f b V)

theorem loop_unique__C (i : Nat) (lim : Option Valuation)
    (h : ∀ j, i ≤ j → loop_fuel__C j f b V = lim) : loop__C f b V = lim := by
  obtain ⟨k, hk⟩ := loop_charact__C f b V
  exact (hk (max i k) (Nat.le_max_right i k)).symm.trans (h _ (Nat.le_max_left i k))

theorem denot_seq (p q : Stmt) (v : Valuation) :
    denot_fun (SSeq p q) v = option_bind (denot_fun p v) (denot_fun q) := by
  rw [denot_fun]

theorem denot_loop : loop__C f b V =
    (bif Beval V b then option_bind (f V) (loop__C f b) else some V) := by
  cases e : f V with
  | none =>
    apply loop_unique__C f b V 1
    intro j h
    cases j with
    | zero => contradiction
    | succ j => rw [loop_fuel__C, e]; rfl
  | some v =>
    obtain ⟨i, hi⟩ := loop_charact__C f b v
    apply loop_unique__C f b V (i+1)
    intro j h
    cases j with
    | zero => contradiction
    | succ j =>
      rw [loop_fuel__C, e]
      simp only [option_bind, hi j (Nat.le_of_succ_le_succ h)]

theorem denot_loop_seq (p : Stmt) (g : Bexpr) (v : Valuation) :
    denot_fun (SWhile g p) v = denot_fun (SIf g (SSeq p (SWhile g p)) SSkip) v := by
  simp only [denot_fun]
  exact denot_loop _ _ _

theorem loop_false (h : Beval V b = false) : loop__C f b V = some V := by
  rw [denot_loop, h]
  rfl

abbrev Ensemble (X : Type) := X → Prop
def Full_set {X : Type} : Ensemble X := fun _ => True
def Empty_set {X : Type} : Ensemble X := fun _ => False
def Singleton {X : Type} (x : X) : Ensemble X := fun y => y = x
def Intersection {X : Type} (A B : Ensemble X) : Ensemble X := fun x => A x ∧ B x
def Complement {X : Type} (A : Ensemble X) : Ensemble X := fun x => ¬ A x

section
variable (X : Type) (A B C : Ensemble X)
theorem intersect_full : Intersection Full_set A = A := by
  funext x; exact true_and (A x)
theorem intersect_comm : Intersection A B = Intersection B A := by
  funext x; exact propext and_comm
theorem intersect_assoc : Intersection A (Intersection B C) = Intersection (Intersection A B) C := by
  funext x; exact propext and_assoc.symm
end

abbrev Branch := (Valuation → Valuation) × Ensemble Valuation
def denot_sub (phi : sub) : Valuation → Valuation := fun v => Comp v phi
theorem denot_id_sub : denot_sub id_sub = fun v => v := rfl

section
variable {X : Type}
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
end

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
theorem denot_sub_sound (s : sub) (v : Valuation) (e : Aexpr) :
    Aeval (denot_sub s v) e = Aeval v (Aapply s e) := comp_sub v s e
theorem inverse_denotB (s : sub) (g : Bexpr) :
    denot__B (Bapply s g) = inverse_image (denot_sub s) (denot__B g) := by
  funext v; simp [denot__B, inverse_image, denot_sub, comp_subB]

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
end

def loop_helper (body : Ensemble Branch) (g : Bexpr) (_p : Stmt) :
    Ensemble Branch → Ensemble Branch := fun big_F X =>
  ∃ F B Fp Bp, big_F (F, B) ∧ body (Fp, Bp) ∧ X.1 = (fun v => F (Fp v)) ∧
    X.2 = Intersection (denot__B g) (Intersection Bp (inverse_image Fp B))

theorem loop_helper_step (n : Nat) (body : Ensemble Branch) (g : Bexpr) (p : Stmt)
    (F : Valuation → Valuation) (B : Ensemble Valuation) (X0 : Ensemble Branch)
    (h : n_fold (n+1) (loop_helper body g p) X0 (F, B)) :
    ∃ F' B', n_fold n (loop_helper body g p) X0 (F', B') ∧
      loop_helper body g p (Singleton (F', B')) (F, B) := by
  obtain ⟨a,d,c,e,i,j,k,l⟩ := h
  exact ⟨a,d,i,a,d,c,e,rfl,j,k,l⟩

inductive Union_Fam {X I : Type} (Fs : I → Ensemble X) : X → Prop where
  | Fam_intro {i x} : Fs i x → Union_Fam Fs x

def denot__S : Stmt → Ensemble Branch
  | SSkip => Singleton (fun v => v, Full_set)
  | SAsgn x e => Singleton (fun v => update v x (Aeval v e), Full_set)
  | SSeq p q => fun X =>
    ∃ Fp Fq Bp Bq, denot__S p (Fp,Bp) ∧ denot__S q (Fq,Bq) ∧
      X.1 = (fun v => Fq (Fp v)) ∧ X.2 = Intersection Bp (inverse_image Fp Bq)
  | SIf g p q => fun X =>
    (∃ F B, denot__S p (F,B) ∧ X.1 = F ∧ X.2 = Intersection B (denot__B g)) ∨
    (∃ F B, denot__S q (F,B) ∧ X.1 = F ∧ X.2 = Intersection B (Complement (denot__B g)))
  | SWhile g p =>
    Union_Fam (fun m => n_fold m (loop_helper (denot__S p) g p)
      (Singleton (fun v => v, Complement (denot__B g))))

section
variable (p q : Stmt) (F G : Valuation → Valuation) (A B : Ensemble Valuation)
theorem denot_seq__S (h : denot__S p (F,A)) (k : denot__S q (G,B)) :
    denot__S (SSeq p q) (fun v => G (F v), Intersection A (inverse_image F B)) :=
  ⟨F,G,A,B,h,k,rfl,rfl⟩

theorem denot_if__S (h : denot__S p (F,A)) (k : denot__S q (G,B)) :
    denot__S (SIf b p q) (F, Intersection A (denot__B b)) ∧
    denot__S (SIf b p q) (G, Intersection B (Complement (denot__B b))) :=
  ⟨.inl ⟨F,A,h,rfl,rfl⟩, .inr ⟨G,B,k,rfl,rfl⟩⟩

theorem denot_while0__S :
    denot__S (SWhile b p) (fun v => v, Complement (denot__B b)) :=
  Union_Fam.Fam_intro (i := 0) rfl

theorem denot_while1__S (h : denot__S p (F,A)) :
    denot__S (SWhile b p) (F, Intersection (denot__B b)
      (Intersection A (inverse_image F (Complement (denot__B b))))) :=
  Union_Fam.Fam_intro (i := 1) ⟨id, Complement (denot__B b), F, A, rfl, h, rfl, rfl⟩

theorem denot_while__S (F : Valuation → Valuation) (A : Ensemble Valuation) (G : Valuation → Valuation) (B : Ensemble Valuation) (h : denot__S p (F,A)) (k : denot__S (SWhile b p) (G,B)) :
    denot__S (SWhile b p) (fun v => G (F v), Intersection (denot__B b)
      (Intersection A (inverse_image F B))) := by
  rw [denot__S] at k ⊢
  cases k with
  | @Fam_intro i _ hi =>
    exact .Fam_intro (i := i+1) ⟨G,B,F,A,hi,h,rfl,rfl⟩
end

theorem loop_complete (i : Nat) (p : Stmt) (g : Bexpr) (v w : Valuation)
    (h : loop_fuel__C (i+1) (denot_fun p) g v = some w)
    (body : ∀ x y, denot_fun p x = some y → ∃ F B, denot__S p (F,B) ∧ F x = y ∧ B x) :
    ∃ F B, denot__S (SWhile g p) (F,B) ∧ F v = w ∧ B v := by
  induction i using Nat.strongRecOn generalizing v with
  | ind i ih =>
    rw [loop_fuel__C] at h
    cases he : Beval v g <;> rw [he] at h
    · exact ⟨_, _, denot_while0__S g p, Option.some.inj h, (denotB_false v g).mpr he⟩
    · obtain ⟨y,hy,tail⟩ := option_inversion (x := denot_fun p v)
        (f := loop_fuel__C i (denot_fun p) g) h
      obtain ⟨F,B,hF,rfl,hB⟩ := body _ _ hy
      cases i with
      | zero => contradiction
      | succ j =>
        obtain ⟨G,C,hG,e,hC⟩ := ih j (Nat.lt_succ_self j) (F v) tail
        exact ⟨_,_,denot_while__S g p F B G C hF hG, e, he,hB,hC⟩

theorem complete (p : Stmt) (v w : Valuation) (h : denot_fun p v = some w) :
    ∃ F B, denot__S p (F,B) ∧ F v = w ∧ B v := by
  induction p generalizing v w with
  | SSkip => exact ⟨id,Full_set,rfl,Option.some.inj h,True.intro⟩
  | SAsgn x e => exact ⟨fun u => update u x (Aeval u e),Full_set,rfl,Option.some.inj h,True.intro⟩
  | SSeq p q i j =>
    rw [denot_seq] at h
    obtain ⟨u,hu,hw⟩ := option_inversion h
    obtain ⟨F,B,hF,rfl,hB⟩ := i _ _ hu
    obtain ⟨G,C,hG,e,hC⟩ := j _ _ hw
    exact ⟨_,_,denot_seq__S p q F G B C hF hG,e,hB,hC⟩
  | SIf g p q i j =>
    rw [denot_fun] at h
    cases he : Beval v g <;> rw [he] at h
    · obtain ⟨F,B,hF,e,hB⟩ := j v w h
      exact ⟨F,Intersection B (Complement (denot__B g)),.inr ⟨F,B,hF,rfl,rfl⟩,e,hB,(denotB_false _ _).mpr he⟩
    · obtain ⟨F,B,hF,e,hB⟩ := i v w h
      exact ⟨F,Intersection B (denot__B g),.inl ⟨F,B,hF,rfl,rfl⟩,e,hB,he⟩
  | SWhile g p i =>
    obtain ⟨n,hn⟩ := loop_charact__C (denot_fun p) g v
    exact loop_complete n p g v w ((hn (n+1) (Nat.le_succ _)).trans h) i

theorem loop_correct (i : Nat) (p : Stmt) (g : Bexpr) (F : Valuation → Valuation)
    (B : Ensemble Valuation) (v : Valuation)
    (h : n_fold i (loop_helper (denot__S p) g p) (Singleton (id, Complement (denot__B g))) (F,B))
    (body : ∀ G C u, denot__S p (G,C) → C u → ∃ w, G u = w ∧ denot_fun p u = some w)
    (hv : B v) : ∃ w, F v = w ∧ loop__C (denot_fun p) g v = some w := by
  induction i generalizing F B v with
  | zero =>
    change (F,B) = (id,Complement (denot__B g)) at h
    cases Prod.mk.inj h with
    | intro e k =>
      subst F B
      exact ⟨v,rfl,loop_false _ _ _ ((denotB_false _ _).mp hv)⟩
  | succ i ih =>
    obtain ⟨G,C,P,D,hG,hP,e,k⟩ := h
    change F = _ at e
    change B = _ at k
    subst F B
    obtain ⟨a,d,c⟩ := hv
    obtain ⟨_,rfl,u⟩ := body P D v hP d
    obtain ⟨w,hw,hw'⟩ := ih G C (P v) hG c
    refine ⟨w,hw,?_⟩
    change Beval v g = true at a
    rw [denot_loop, a, u]
    exact hw'

theorem correct (p : Stmt) (F : Valuation → Valuation) (B : Ensemble Valuation) (v : Valuation)
    (h : denot__S p (F,B)) (hv : B v) : ∃ w, F v = w ∧ denot_fun p v = some w := by
  induction p generalizing F B v with
  | SSkip | SAsgn =>
    rw [denot__S, Singleton, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,rfl,rfl⟩
  | SSeq p q i j =>
    obtain ⟨P,Q,C,D,hP,hQ,e,k⟩ := h
    change F = _ at e
    change B = _ at k
    subst F B
    obtain ⟨_,rfl,u⟩ := i P C v hP hv.1
    obtain ⟨w,rfl,t⟩ := j Q D (P v) hQ hv.2
    refine ⟨_,rfl,?_⟩
    rw [denot_seq,u]
    exact t
  | SIf g p q i j =>
    rw [denot__S] at h
    simp only at h
    rw [denot_fun]
    rcases h with ⟨P,C,hP,rfl,rfl⟩ | ⟨Q,D,hQ,rfl,rfl⟩
    · rw [show Beval v g = true from hv.2]
      exact i F C v hP hv.1
    · rw [(denotB_false v g).mp hv.2]
      exact j F D v hQ hv.1
  | SWhile g p ih =>
    rw [denot__S] at h
    cases h with
    | @Fam_intro n _ hn => exact loop_correct n p g F B v hn ih hv

inductive big_step_partial (p : Stmt) : Valuation → Valuation → Prop where
  | big_step_intro (F : Valuation → Valuation) (B : Ensemble Valuation) (v : Valuation) :
      denot__S p (F,B) → B v → big_step_partial p v (F v)

def partial_function {X : Type} (R : X → X → Prop) :=
  ∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂

def Disjoint {X : Type} (A B : Ensemble X) := ∀ x, ¬ Intersection A B x
def Inhabited {X : Type} (A : Ensemble X) := ∃ x, A x

theorem complement_disjoint {X : Type} (A : Ensemble X) : Disjoint A (Complement A) :=
  fun _ h => h.2 h.1

theorem disjoint_not_inhabited {X : Type} (A B : Ensemble X) (d : Disjoint A B)
    (h : Inhabited (Intersection A B)) : False := by
  obtain ⟨x,hx⟩ := h
  exact d x hx

theorem big_step_is_partial_function
    (pairwise_disjoint_preconditions : ∀ p F B F' B', denot__S p (F,B) → denot__S p (F',B') →
      Inhabited (Intersection B B') → (F,B) = (F',B')) (p : Stmt) :
    partial_function (big_step_partial p) := by
  intro x y z i j
  cases i with
  | big_step_intro F B _ h b =>
    cases j with
    | big_step_intro G C _ k c =>
      have e := pairwise_disjoint_preconditions p F B G C h k ⟨x,b,c⟩
      exact congrFun (Prod.mk.inj e).1 x

theorem concrete_symbolic_correspondence (p : Stmt) (v w : Valuation) :
    denot_fun p v = some w ↔ big_step_partial p v w := by
  constructor
  · intro h
    obtain ⟨F,B,i,rfl,j⟩ := complete p v w h
    exact .big_step_intro F B v i j
  · intro h
    cases h with
    | big_step_intro F B _ i j =>
      obtain ⟨_,rfl,h'⟩ := correct p F B v i j
      exact h'

end ICTAC
