module
public import TCS.Programs
@[expose] public section
namespace TCS

open NonDet Prg Trace Trc Bexpr Stmt
abbrev SConfig := (Prg × sub) × Bexpr
inductive Sstep : SConfig → SConfig → Prop where
  | Asgn_step (x e s a) : Sstep ((PAsgn x e,s),a) ((PSkip,update s x (Aapply s e)),a)
  | Asrt_step (b s a) : Sstep ((PAsrt b,s),a) ((PSkip,s),BAnd a (Bapply s b))
  | Skip_step (p s a) : Sstep ((PSeq PSkip p,s),a) ((p,s),a)
  | Seq_step (p p' q s s' a a') : Sstep ((p,s),a) ((p',s'),a') →
      Sstep ((PSeq p q,s),a) ((PSeq p' q,s'),a')
  | Ndet_step_l (p q s a) : Sstep ((PChoice p q,s),a) ((p,s),a)
  | Ndet_step_r (p q s a) : Sstep ((PChoice p q,s),a) ((q,s),a)
  | Loop_step_halt (p s a) : Sstep ((PStar p,s),a) ((PSkip,s),a)
  | Loop_step_unfold (p s a) : Sstep ((PStar p,s),a) ((PSeq p (PStar p),s),a)

theorem Asgn' (p q : Prg) (s t : sub) (a c : Bexpr) (x : string) (e : Aexpr)
    (i : p = PAsgn x e) (j : q = PSkip) (k : t = update s x (Aapply s e)) (l : c = a) :
    Sstep ((p,s),a) ((q,t),c) := by subst_vars; constructor
theorem Asrt' (p q : Prg) (s t : sub) (a c b : Bexpr)
    (i : p = PAsrt b) (j : q = PSkip) (k : t = s) (l : c = BAnd a (Bapply s b)) :
    Sstep ((p,s),a) ((q,t),c) := by subst_vars; constructor

abbrev multi_Sstep := clos_refl_trans_n1 Sstep

theorem if_T (b : Bexpr) (p q : Stmt) (s : sub) (a : Bexpr) :
    multi_Sstep ((encode (If b p q),s),a) ((encode p,s),BAnd a (Bapply s b)) :=
  .tail (.Skip_step _ _ _) (.tail (.Seq_step _ _ _ _ _ _ _ (.Asrt_step _ _ _))
    (.tail (.Ndet_step_l _ _ _ _) .refl))

theorem if_F (b : Bexpr) (p q : Stmt) (s : sub) (a : Bexpr) :
    multi_Sstep ((encode (If b p q),s),a) ((encode q,s),BAnd a (Bapply s (BNot b))) :=
  .tail (.Skip_step _ _ _) (.tail (.Seq_step _ _ _ _ _ _ _ (.Asrt_step _ _ _))
    (.tail (.Ndet_step_r _ _ _ _) .refl))

theorem while_T (assoc : Prg_assoc) (b : Bexpr) (p : Stmt) (s : sub) (a : Bexpr) :
    multi_Sstep ((encode (While b p),s),a) ((encode (Seq p (While b p)),s),BAnd a (Bapply s b)) := by
  simp only [encode]
  rw [assoc]
  exact .tail (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Skip_step _ _ _)))
    (.tail (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Asrt_step _ _ _))))
    (.tail (.Seq_step _ _ _ _ _ _ _ (.Loop_step_unfold _ _ _)) .refl))

theorem while_F (b : Bexpr) (p : Stmt) (s : sub) (a : Bexpr) :
    multi_Sstep ((encode (While b p),s),a) ((encode Skip,s),BAnd a (Bapply s (BNot b))) :=
  .tail (.Asrt_step _ _ _) (.tail (.Skip_step _ _ _)
    (.tail (.Seq_step _ _ _ _ _ _ _ (.Loop_step_halt _ _ _)) .refl))

def In' (F : Ensemble Branch) (c : Branch) :=
  ∃ a, F (c.1,a) ∧ denot__B c.2 = denot__B a
def multi_Sstep' (x y : SConfig) :=
  ∃ a, multi_Sstep x (y.1,a) ∧ denot__B a = denot__B y.2

theorem step_to_step' (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : multi_Sstep ((p,s),a) ((q,t),b)) : multi_Sstep' ((p,s),a) ((q,t),b) := ⟨b,h,rfl⟩

theorem canonical_SE_step (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : Sstep ((p,s),a) ((q,t),b)) :
    ∃ u c, Sstep ((p,id_sub),BTrue) ((q,u),c) ∧ t = compose_subs s u ∧
      denot__B b = denot__B (BAnd a (Bapply s c)) := by
  induction p generalizing q with
  | PSkip => cases h
  | PAsgn x e =>
    cases h
    refine ⟨_,_,.Asgn_step _ _ _ _,?_,?_⟩
    · rw [Aapply_id,asgn_compose]
    · simp only [Bapply,denotB_and,denotB_top,intersect_full']
  | PAsrt g =>
    cases h
    refine ⟨_,_,.Asrt_step _ _ _,rfl,?_⟩
    simp only [Bapply_id,Bapply,denotB_and,denotB_top,intersect_full]
  | PSeq r u i _ =>
    cases h with
    | Skip_step =>
      refine ⟨_,_,.Skip_step _ _ _,rfl,?_⟩
      simp only [Bapply,denotB_and,denotB_top,intersect_full']
    | Seq_step _ _ _ _ _ _ _ k =>
      obtain ⟨v,c,j,l,m⟩ := i _ k
      exact ⟨v,c,.Seq_step _ _ _ _ _ _ _ j,l,m⟩
  | PChoice | PStar =>
    cases h
    all_goals
      refine ⟨id_sub,BTrue,by constructor,rfl,?_⟩
      simp only [Bapply,denotB_and,denotB_top,intersect_full']

-- SE_canonical_step was aborted by the authors at Operational.v:238.

theorem trace_to_denotS (p : Prg) (t : Trc) (h : traces_of p t) :
    denot__S p (Sub t,PC t) := ⟨t,h,rfl,rfl⟩

theorem seq_star (p r q : Prg) (s t : sub) (a b : Bexpr)
    (h : multi_Sstep ((p,s),a) ((r,t),b)) :
    multi_Sstep ((PSeq p q,s),a) ((PSeq r q,t),b) := by
  suffices ∀ y, multi_Sstep ((p,s),a) y →
      multi_Sstep ((PSeq p q,s),a) ((PSeq y.1.1 q,y.1.2),y.2) from this _ h
  intro y k
  induction k with
  | refl => exact .refl
  | @tail x z e _ ih => exact .tail (.Seq_step x.1.1 z.1.1 q x.1.2 z.1.2 x.2 z.2 e) ih

private def prepend (s : sub) (a : Bexpr) (u : sub) (b : Bexpr) : Branch :=
  (compose_subs s u,BAnd a (Bapply s b))

private theorem prepend_assoc (s t : sub) (a b c : Bexpr) :
    denot__B (BAnd (BAnd a (Bapply s b)) (Bapply (compose_subs s t) c)) =
    denot__B (BAnd a (Bapply s (BAnd b (Bapply t c)))) := by
  simp only [Bapply,Bapply_compose,denotB_and,intersect_assoc]

private theorem one_sound (p q : Prg) (s : sub) (a : Bexpr)
    (h : Sstep ((p,id_sub),BTrue) ((q,s),a)) (u : sub) (b : Bexpr)
    (k : denot__S q (u,b)) : In' (denot__S p) (prepend s a u b) := by
  induction p generalizing q u b with
  | PSkip => cases h
  | PAsgn x e =>
    cases h
    obtain ⟨t,i,rfl,rfl⟩ := k
    change t = TSkip at i
    subst t
    rw [Aapply_id]
    refine ⟨BTrue,⟨TAsgn x e,rfl,rfl,rfl⟩,?_⟩
    change denot__B (BAnd BTrue BTrue) = _
    rw [denotB_and,denotB_top,intersect_full]
  | PAsrt g =>
    cases h
    obtain ⟨t,i,rfl,rfl⟩ := k
    change t = TSkip at i
    subst t
    rw [Bapply_id]
    refine ⟨g,⟨TAsrt g,rfl,rfl,rfl⟩,?_⟩
    change denot__B (BAnd (BAnd BTrue g) BTrue) = _
    simp only [denotB_and,denotB_top,intersect_full,intersect_full']
  | PSeq r z i _ =>
    cases h with
    | Skip_step =>
      rw [denotS_spec_seq]
      refine ⟨BAnd BTrue (Bapply id_sub b),⟨id_sub,u,BTrue,b,⟨TSkip,rfl,rfl,rfl⟩,k,rfl,rfl⟩,rfl⟩
    | Seq_step _ r' _ _ _ _ _ e =>
      rw [denotS_spec_seq] at k ⊢
      obtain ⟨t,v,c,d,m,n,rfl,rfl⟩ := k
      obtain ⟨f,hf,ef⟩ := i r' e t c m
      refine ⟨BAnd f (Bapply (compose_subs s t) d),
        ⟨_,v,f,d,hf,n,compose_subs_assoc _ _ _,rfl⟩,?_⟩
      change denot__B (BAnd a (Bapply s (BAnd c (Bapply t d)))) = _
      rw [← prepend_assoc,denotB_and,denotB_and f,← ef]
      rfl
  | PChoice | PStar =>
    cases h
    all_goals
      refine ⟨b,?_,?_⟩
      · change denot__S _ (compose_subs id_sub u,b)
        rw [compose_subs_id]
        first | rw [denotS_spec_choice] | rw [denotS_spec_unfold]
        first | exact Or.inl k | exact Or.inr k
      · change denot__B (BAnd BTrue (Bapply id_sub b)) = _
        rw [Bapply_id,denotB_and,denotB_top,intersect_full]

theorem canonical_soundness_step (p q : Prg) (s : sub) (a : Bexpr) (u : sub) (b : Bexpr)
    (h : Sstep ((p,id_sub),BTrue) ((q,s),a)) (k : denot__S q (u,b)) :
    In' (denot__S p) (compose_subs s u,BAnd a (Bapply s b)) := one_sound p q s a h u b k

theorem canonical_soundness (p q : Prg) (s u : sub) (a b : Bexpr)
    (h : multi_Sstep ((p,id_sub),BTrue) ((q,s),a)) (k : denot__S q (u,b)) :
    In' (denot__S p) (compose_subs s u,BAnd a (Bapply s b)) := by
  suffices ∀ y, multi_Sstep ((p,id_sub),BTrue) y → ∀ t c, denot__S y.1.1 (t,c) →
      In' (denot__S p) (compose_subs y.1.2 t,BAnd y.2 (Bapply y.1.2 c)) from this _ h u b k
  intro y e
  induction e with
  | refl =>
    intro t c m
    simp only [compose_subs_id,Bapply_id]
    exact ⟨c,m,by simp only [denotB_and,denotB_top,intersect_full]⟩
  | @tail x z step _ ih =>
    intro t c m
    obtain ⟨r,d,i,j,l⟩ := canonical_SE_step x.1.1 z.1.1 x.1.2 z.1.2 x.2 z.2 step
    obtain ⟨f,hf,ef⟩ := canonical_soundness_step _ _ _ _ _ _ i m
    obtain ⟨g,hg,eg⟩ := ih _ _ hf
    refine ⟨g,?_,?_⟩
    · simp only [j,← compose_subs_assoc]; exact hg
    · change denot__B (BAnd z.2 (Bapply z.1.2 c)) = denot__B g
      change denot__B (BAnd x.2 (Bapply x.1.2 f)) = denot__B g at eg
      change denot__B (BAnd d (Bapply r c)) = denot__B f at ef
      rw [← eg,denotB_and x.2,inverse_denotB,← ef,← inverse_denotB,← denotB_and,
          ← prepend_assoc,denotB_and,l,j,denotB_and (BAnd _ _)]

theorem soundness (p : Prg) (s : sub) (a : Bexpr)
    (h : multi_Sstep ((p,id_sub),BTrue) ((PSkip,s),a)) : In' (denot__S p) (s,a) := by
  obtain ⟨c,i,e⟩ := canonical_soundness p PSkip s id_sub a BTrue h ⟨TSkip,rfl,rfl,rfl⟩
  refine ⟨c,i,?_⟩
  change denot__B (BAnd a BTrue) = denot__B c at e
  rw [denotB_and,denotB_top,intersect_full'] at e
  exact e

theorem equiv_pc_step (p q : Prg) (s t : sub) (a c b : Bexpr)
    (h : Sstep ((p,s),a) ((q,t),b)) (k : denot__B a = denot__B c) :
    ∃ d, Sstep ((p,s),c) ((q,t),d) ∧ denot__B b = denot__B d := by
  induction p generalizing q with
  | PSkip => cases h
  | PSeq _ _ i _ =>
    cases h with
    | Skip_step => exact ⟨_,.Skip_step _ _ _,k⟩
    | Seq_step _ _ _ _ _ _ _ j =>
      obtain ⟨d,l,e⟩ := i _ j
      exact ⟨d,.Seq_step _ _ _ _ _ _ _ l,e⟩
  | PAsrt =>
    cases h
    exact ⟨_,.Asrt_step _ _ _,by rw [denotB_and,denotB_and,k]⟩
  | _ => cases h <;> exact ⟨c,by constructor,k⟩

theorem compose_step (assoc : BAnd_assoc) (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : Sstep ((p,s),a) ((q,t),b)) (u : sub) (c : Bexpr) :
    Sstep ((p,compose_subs u s),BAnd c (Bapply u a)) ((q,compose_subs u t),BAnd c (Bapply u b)) := by
  induction p generalizing q with
  | PSkip => cases h
  | PAsgn => cases h; rw [← asgn_compose']; constructor
  | PAsrt => cases h; simp only [Bapply,Bapply_compose]; rw [assoc]; constructor
  | PSeq _ _ i _ =>
    cases h with
    | Skip_step => constructor
    | Seq_step _ _ _ _ _ _ _ j => exact .Seq_step _ _ _ _ _ _ _ (i _ j)
  | _ => cases h <;> constructor

theorem SE_semantic_step (p q r : Prg) (s t u : sub) (a b c : Bexpr)
    (i : multi_Sstep' ((p,s),a) ((q,t),b)) (j : Sstep ((q,t),b) ((r,u),c)) :
    multi_Sstep' ((p,s),a) ((r,u),c) := by
  obtain ⟨f,h,e⟩ := i
  obtain ⟨d,k,l⟩ := equiv_pc_step _ _ _ _ _ _ _ j e.symm
  exact ⟨d,.tail k h,l.symm⟩

theorem SE_semantic_trans (p q r : Prg) (s t u : sub) (a b c : Bexpr)
    (i : multi_Sstep' ((p,s),a) ((q,t),b)) (j : multi_Sstep ((q,t),b) ((r,u),c)) :
    multi_Sstep' ((p,s),a) ((r,u),c) := by
  suffices ∀ y, multi_Sstep ((q,t),b) y → multi_Sstep' ((p,s),a) y from this _ j
  intro y h
  induction h with
  | refl => exact i
  | @tail x z e _ ih => exact SE_semantic_step p x.1.1 z.1.1 s x.1.2 z.1.2 a x.2 z.2 ih e

theorem SE_canonical (assoc : BAnd_assoc) (p q : Prg) (s : sub) (a : Bexpr)
    (h : multi_Sstep ((p,id_sub),BTrue) ((q,s),a)) (u : sub) (c : Bexpr) :
    multi_Sstep' ((p,u),c) ((q,compose_subs u s),BAnd c (Bapply u a)) := by
  suffices ∀ y, multi_Sstep ((p,id_sub),BTrue) y →
      multi_Sstep' ((p,u),c) ((y.1.1,compose_subs u y.1.2),BAnd c (Bapply u y.2)) from this _ h
  intro y k
  induction k with
  | refl => exact ⟨c,.refl,by simp only [Bapply,denotB_and,denotB_top,intersect_full']⟩
  | @tail x z e _ ih =>
    exact SE_semantic_step _ _ _ _ _ _ _ _ _ ih
      (compose_step assoc x.1.1 z.1.1 x.1.2 z.1.2 x.2 z.2 e u c)

theorem seq_canonical (assoc : BAnd_assoc) (p q : Prg) (s t : sub) (a b : Bexpr)
    (i : multi_Sstep ((p,id_sub),BTrue) ((PSkip,s),a))
    (j : multi_Sstep ((q,id_sub),BTrue) ((PSkip,t),b)) :
    multi_Sstep' ((PSeq p q,id_sub),BTrue) ((PSkip,compose_subs s t),BAnd a (Bapply s b)) := by
  obtain ⟨f,k,e⟩ := SE_canonical assoc _ _ _ _ j s a
  exact ⟨f,clos_rtn1_trans (.tail (.Skip_step _ _ _) (seq_star _ _ _ _ _ _ _ i)) k,e⟩

private theorem sequence_complete (assoc : BAnd_assoc) (p q : Prg) (s t : sub) (a b : Bexpr)
    (i : multi_Sstep' ((p,id_sub),BTrue) ((PSkip,s),a))
    (j : multi_Sstep' ((q,id_sub),BTrue) ((PSkip,t),b)) :
    multi_Sstep' ((PSeq p q,id_sub),BTrue) ((PSkip,compose_subs s t),BAnd a (Bapply s b)) := by
  obtain ⟨c,h,e⟩ := i
  obtain ⟨d,k,f⟩ := j
  obtain ⟨u,l,m⟩ := seq_canonical assoc _ _ _ _ _ _ h k
  refine ⟨u,l,m.trans ?_⟩
  change denot__B c = denot__B a at e
  change denot__B d = denot__B b at f
  change denot__B (BAnd c (Bapply s d)) = denot__B (BAnd a (Bapply s b))
  rw [denotB_and,denotB_and,inverse_denotB,inverse_denotB,e,f]

theorem loop_complete (assoc : BAnd_assoc) (p : Prg) (t : Trc)
    (ih : ∀ s a, denot__S p (s,a) → multi_Sstep' ((p,id_sub),BTrue) ((PSkip,s),a))
    (h : traces_of (PStar p) t) :
    multi_Sstep' ((PStar p,id_sub),BTrue) ((PSkip,Sub t),PC t) := by
  rw [traces_of,fam_iff] at h
  obtain ⟨n,k⟩ := h
  induction n generalizing t with
  | zero =>
    change t = TSkip at k
    subst t
    exact ⟨_,.tail (.Loop_step_halt _ _ _) .refl,rfl⟩
  | succ n i =>
    obtain ⟨u,v,a,b,rfl⟩ := k
    obtain ⟨d,j,e⟩ := sequence_complete assoc _ _ _ _ _ _ (ih _ _ (trace_to_denotS _ _ a)) (i v b)
    exact ⟨d,clos_rtn1_trans (.tail (.Loop_step_unfold _ _ _) .refl) j,e⟩

theorem completeness (assoc : BAnd_assoc) (p : Prg) (s : sub) (a : Bexpr)
    (h : denot__S p (s,a)) : multi_Sstep' ((p,id_sub),BTrue) ((PSkip,s),a) := by
  induction p generalizing s a with
  | PSkip =>
    obtain ⟨t,i,rfl,rfl⟩ := h
    change t = TSkip at i
    subst t
    exact ⟨_,.refl,rfl⟩
  | PAsgn x e =>
    obtain ⟨t,i,rfl,rfl⟩ := h
    change t = TAsgn x e at i
    subst t
    have k := Sstep.Asgn_step x e id_sub BTrue
    rw [Aapply_id] at k
    exact ⟨_,.tail k .refl,rfl⟩
  | PAsrt g =>
    obtain ⟨t,i,rfl,rfl⟩ := h
    change t = TAsrt g at i
    subst t
    refine ⟨_,.tail (.Asrt_step _ _ _) .refl,?_⟩
    change denot__B (BAnd BTrue (Bapply id_sub g)) = denot__B g
    rw [denotB_and,denotB_top,intersect_full,Bapply_id]
  | PSeq p q i j =>
    rw [denotS_spec_seq] at h
    obtain ⟨u,v,c,d,h,k,rfl,rfl⟩ := h
    exact sequence_complete assoc p q u v c d (i _ _ h) (j _ _ k)
  | PChoice p q i j =>
    rw [denotS_spec_choice] at h
    rcases h with l|r
    · obtain ⟨d,k,e⟩ := i _ _ l
      exact ⟨d,clos_rtn1_trans (.tail (.Ndet_step_l _ _ _ _) .refl) k,e⟩
    · obtain ⟨d,k,e⟩ := j _ _ r
      exact ⟨d,clos_rtn1_trans (.tail (.Ndet_step_r _ _ _ _) .refl) k,e⟩
  | PStar p i =>
    obtain ⟨t,k,rfl,rfl⟩ := h
    exact loop_complete assoc p t i k

end TCS
