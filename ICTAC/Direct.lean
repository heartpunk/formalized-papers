module
public import ICTAC.Correspondence
@[expose] public section
namespace ICTAC
open While Stmt Bexpr trace_step

abbrev SConfig := (Stmt × sub) × Bexpr

inductive Sstep : SConfig → SConfig → Prop where
  | Asgn_step (x e s a) : Sstep ((SAsgn x e,s),a) ((SSkip,update s x (Aapply s e)),a)
  | IfTrue_step (b p q s a) : Sstep ((SIf b p q,s),a) ((p,s),BAnd a (Bapply s b))
  | IfFalse_step (b p q s a) : Sstep ((SIf b p q,s),a) ((q,s),BAnd a (BNot (Bapply s b)))
  | WhileTrue_step (b p s a) : Sstep ((SWhile b p,s),a) ((SSeq p (SWhile b p),s),BAnd a (Bapply s b))
  | WhileFalse_step (b p s a) : Sstep ((SWhile b p,s),a) ((SSkip,s),BAnd a (BNot (Bapply s b)))
  | Skip_step (p s a) : Sstep ((SSeq SSkip p,s),a) ((p,s),a)
  | Seq_step (p p' q s s' a a') : Sstep ((p,s),a) ((p',s'),a') →
      Sstep ((SSeq p q,s),a) ((SSeq p' q,s'),a')

abbrev multi_Sstep := clos_refl_trans_n1 Sstep

theorem direct_if_trace_step (p q : Stmt) (t u : trace__S) (a : Bexpr)
    (h : red__S (t,p) (u,q)) (k : denot__B a = denot__B (acc_pc t id_sub)) :
    ∃ d, Sstep ((p,acc_subst t id_sub),a) ((q,acc_subst u id_sub),d) ∧
      denot__B d = denot__B (acc_pc u id_sub) := by
  suffices ∀ x y, red__S x y → denot__B a = denot__B (acc_pc x.1 id_sub) →
      ∃ d, Sstep ((x.2,acc_subst x.1 id_sub),a) ((y.2,acc_subst y.1 id_sub),d) ∧
        denot__B d = denot__B (acc_pc y.1 id_sub) from this _ _ h k
  intro x y e
  induction e <;> simp only <;> intro j
  case red_asgn =>
    rw [acc_subst_asgn_last,acc_pc_asgn_last]
    exact ⟨a,.Asgn_step _ _ _ _,j⟩
  case red_skip => exact ⟨a,.Skip_step _ _ _,j⟩
  case red_seq ih =>
    obtain ⟨d,i,l⟩ := ih j
    exact ⟨d,.Seq_step _ _ _ _ _ _ _ i,l⟩
  case red_cond_true => rw [acc_subst_cond_last]; refine ⟨_,.IfTrue_step _ _ _ _ _,?_⟩; rw [acc_pc_cond_last,denotB_and,denotB_and,j]
  case red_cond_false => rw [acc_subst_cond_last]; refine ⟨_,.IfFalse_step _ _ _ _ _,?_⟩; rw [acc_pc_cond_last,denotB_and,denotB_and,j]; rfl
  case red_loop_true => rw [acc_subst_cond_last]; refine ⟨_,.WhileTrue_step _ _ _ _,?_⟩; rw [acc_pc_cond_last,denotB_and,denotB_and,j]
  case red_loop_false => rw [acc_subst_cond_last]; refine ⟨_,.WhileFalse_step _ _ _ _,?_⟩; rw [acc_pc_cond_last,denotB_and,denotB_and,j]; rfl

theorem direct_if_trace (p q : Stmt) (t u : trace__S) (a : Bexpr)
    (h : red_star__S (t,p) (u,q)) (k : denot__B a = denot__B (acc_pc t id_sub)) :
    ∃ d, multi_Sstep ((p,acc_subst t id_sub),a) ((q,acc_subst u id_sub),d) ∧
      denot__B d = denot__B (acc_pc u id_sub) := by
  suffices ∀ y, red_star__S (t,p) y →
      ∃ d, multi_Sstep ((p,acc_subst t id_sub),a) ((y.2,acc_subst y.1 id_sub),d) ∧
        denot__B d = denot__B (acc_pc y.1 id_sub) from this _ h
  intro y e
  induction e with
  | refl => exact ⟨a,.refl,k⟩
  | tail j _ ih =>
    obtain ⟨d,i,l⟩ := ih
    obtain ⟨b,s,m⟩ := direct_if_trace_step _ _ _ _ d j l
    exact ⟨b,.tail s i,m⟩

theorem trace_if_direct_step (p q : Stmt) (t : trace__S) (s : sub) (a : Bexpr) (r : sub) (d : Bexpr)
    (h : Sstep ((p,s),a) ((q,r),d)) (k : acc_subst t id_sub = s)
    (j : denot__B (acc_pc t id_sub) = denot__B a) :
    ∃ u, red__S (t,p) (u,q) ∧ acc_subst u id_sub = r ∧ denot__B (acc_pc u id_sub) = denot__B d := by
  suffices ∀ x y, Sstep x y → acc_subst t id_sub = x.1.2 → denot__B (acc_pc t id_sub) = denot__B x.2 →
      ∃ u, red__S (t,x.1.1) (u,y.1.1) ∧ acc_subst u id_sub = y.1.2 ∧
        denot__B (acc_pc u id_sub) = denot__B y.2 from this _ _ h k j
  intro x y e
  induction e <;> simp only <;> rintro rfl z
  case Asgn_step => exact ⟨_,.red_asgn _ _ _,acc_subst_asgn_last _ _ _ _,by rw [acc_pc_asgn_last,z]⟩
  case Skip_step => exact ⟨_,.red_skip _ _,rfl,z⟩
  case Seq_step ih =>
    obtain ⟨u,i,m,n⟩ := ih rfl z
    exact ⟨u,.red_seq _ _ _ _ _ i,m,n⟩
  case IfTrue_step => exact ⟨_,.red_cond_true _ _ _ _,acc_subst_cond_last _ _ _,by rw [acc_pc_cond_last,denotB_and,denotB_and,z]⟩
  case IfFalse_step => exact ⟨_,.red_cond_false _ _ _ _,acc_subst_cond_last _ _ _,by rw [acc_pc_cond_last,denotB_and,denotB_and,z]; rfl⟩
  case WhileTrue_step => exact ⟨_,.red_loop_true _ _ _,acc_subst_cond_last _ _ _,by rw [acc_pc_cond_last,denotB_and,denotB_and,z]⟩
  case WhileFalse_step => exact ⟨_,.red_loop_false _ _ _,acc_subst_cond_last _ _ _,by rw [acc_pc_cond_last,denotB_and,denotB_and,z]; rfl⟩

theorem trace_if_direct (p q : Stmt) (t : trace__S) (s : sub) (a : Bexpr) (r : sub) (d : Bexpr)
    (h : multi_Sstep ((p,s),a) ((q,r),d)) (k : acc_subst t id_sub = s)
    (j : denot__B (acc_pc t id_sub) = denot__B a) :
    ∃ u, red_star__S (t,p) (u,q) ∧ acc_subst u id_sub = r ∧ denot__B (acc_pc u id_sub) = denot__B d := by
  suffices ∀ y, multi_Sstep ((p,s),a) y →
      ∃ u, red_star__S (t,p) (u,y.1.1) ∧ acc_subst u id_sub = y.1.2 ∧
        denot__B (acc_pc u id_sub) = denot__B y.2 from this _ h
  intro y e
  induction e with
  | refl => exact ⟨t,.refl,k,j⟩
  | @tail x y z _ ih =>
    obtain ⟨u,i,m,n⟩ := ih
    obtain ⟨w,l,b,c⟩ := trace_if_direct_step x.1.1 y.1.1 u _ _ y.1.2 y.2 z m n
    exact ⟨w,.tail l i,b,c⟩

theorem correctness (p : Stmt) (s : sub) (a : Bexpr)
    (h : multi_Sstep ((p,id_sub),BTrue) ((SSkip,s),a))
    (v : Valuation) (hv : Beval v a = true) : denot_fun p v = some (denot_sub s v) := by
  obtain ⟨t,c,rfl,e⟩ := trace_if_direct p SSkip [] _ _ _ _ h rfl rfl
  have b : denot__B (acc_pc t id_sub) v := by rw [e]; exact hv
  have k := small_to_big p t c ⟨v,b⟩
  obtain ⟨_,rfl,u⟩ := correct p (PHI t).1 (PHI t).2 v k b
  exact u

theorem completeness (p : Stmt) (v w : Valuation) (h : denot_fun p v = some w) :
    ∃ s a, multi_Sstep ((p,id_sub),BTrue) ((SSkip,s),a) ∧ Beval v a = true := by
  obtain ⟨F,B,k,_,b⟩ := complete p v w h
  obtain ⟨t,c,e⟩ := big_to_small p F B k ⟨v,b⟩
  obtain ⟨a,i,j⟩ := direct_if_trace p SSkip [] t BTrue c rfl
  refine ⟨_,a,i,?_⟩
  change denot__B a v
  rw [j]
  change (PHI t).2 v
  rw [e]
  exact b

end ICTAC
