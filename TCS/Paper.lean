module
public import TCS.Operational

/- Adapted from TcsCheck.lean by Claude (Opus 5.6) via @jtheory,
   https://github.com/heartpunk/formalized-papers/issues/19.
   The printed-order counterexample formalizes the example in checks/README.md. -/
@[expose] public section
namespace TCS.Paper
open NonDet Prg Trace Trc Bexpr Stmt
/-- Both premises used in the port are false. -/
theorem not_BAnd_assoc : ¬ BAnd_assoc := fun h => by have := h BTrue BTrue BTrue; cases this
theorem not_Prg_assoc : ¬ Prg_assoc := fun h => by have := h PSkip PSkip PSkip; cases this

/-- `compose_step`, with path conditions compared by meaning instead of by syntax. -/
theorem compose_step' (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : Sstep ((p,s),a) ((q,t),b)) (u : sub) (c : Bexpr) :
    ∃ d, Sstep ((p,compose_subs u s),BAnd c (Bapply u a)) ((q,compose_subs u t),d) ∧
      denot__B d = denot__B (BAnd c (Bapply u b)) := by
  induction p generalizing q with
  | PSkip => cases h
  | PAsgn => cases h; rw [← asgn_compose']; exact ⟨_,.Asgn_step _ _ _ _,rfl⟩
  | PAsrt =>
    cases h
    refine ⟨_,.Asrt_step _ _ _,?_⟩
    simp only [Bapply,Bapply_compose,denotB_and,intersect_assoc]
  | PSeq _ _ i _ =>
    cases h with
    | Skip_step => exact ⟨_,.Skip_step _ _ _,rfl⟩
    | Seq_step _ _ _ _ _ _ _ j =>
      obtain ⟨d,k,e⟩ := i _ j
      exact ⟨d,.Seq_step _ _ _ _ _ _ _ k,e⟩
  | _ => cases h <;> exact ⟨_,by constructor,rfl⟩

/-- One more step after a run known up to the meaning of its path condition. -/
theorem extend {x : SConfig} {q r : Prg} {t w : sub} {b c d : Bexpr}
    (i : multi_Sstep' x ((q,t),b)) (j : Sstep ((q,t),b) ((r,w),d))
    (e : denot__B d = denot__B c) : multi_Sstep' x ((r,w),c) := by
  obtain ⟨f,h,g⟩ := i
  obtain ⟨d',k,l⟩ := equiv_pc_step _ _ _ _ _ _ _ j g.symm
  exact ⟨d',.tail k h,l.symm.trans e⟩

theorem SE_canonical' (p q : Prg) (s : sub) (a : Bexpr)
    (h : multi_Sstep ((p,id_sub),BTrue) ((q,s),a)) (u : sub) (c : Bexpr) :
    multi_Sstep' ((p,u),c) ((q,compose_subs u s),BAnd c (Bapply u a)) := by
  suffices ∀ y, multi_Sstep ((p,id_sub),BTrue) y →
      multi_Sstep' ((p,u),c) ((y.1.1,compose_subs u y.1.2),BAnd c (Bapply u y.2)) from this _ h
  intro y k
  induction k with
  | refl => exact ⟨c,.refl,by simp only [Bapply,denotB_and,denotB_top,intersect_full']⟩
  | @tail x z e _ ih =>
    obtain ⟨d,j,l⟩ := compose_step' x.1.1 z.1.1 x.1.2 z.1.2 x.2 z.2 e u c
    exact extend ih j l

/-- Proposition 2, many steps, in the order used by the paper's proof. -/
theorem proposition_two (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : multi_Sstep ((p,s),a) ((q,t),b)) :
    ∃ u c, multi_Sstep' ((p,id_sub),BTrue) ((q,u),c) ∧ t = compose_subs s u ∧
      denot__B b = denot__B (BAnd a (Bapply s c)) := by
  suffices ∀ y, multi_Sstep ((p,s),a) y → ∃ u c, multi_Sstep' ((p,id_sub),BTrue) ((y.1.1,u),c) ∧
      y.1.2 = compose_subs s u ∧ denot__B y.2 = denot__B (BAnd a (Bapply s c)) from this _ h
  intro y k
  induction k with
  | refl => exact ⟨id_sub,BTrue,⟨_,.refl,rfl⟩,rfl,by simp only [Bapply,denotB_and,denotB_top,intersect_full']⟩
  | @tail x z e _ ih =>
    obtain ⟨u,c,i,j,l⟩ := ih
    obtain ⟨v,d,m,n,o⟩ := canonical_SE_step x.1.1 z.1.1 x.1.2 z.1.2 x.2 z.2 e
    obtain ⟨f0,i0,i1⟩ := i
    change denot__B f0 = denot__B c at i1
    obtain ⟨f,r,g⟩ := compose_step' _ _ _ _ _ _ m u f0
    obtain ⟨f',r',g'⟩ := equiv_pc_step _ _ _ _ _ f0 _ r
      (by simp only [Bapply,denotB_and,denotB_top,intersect_full'])
    refine ⟨compose_subs u v,BAnd c (Bapply u d),⟨f',.tail r' i0,?_⟩,?_,?_⟩
    · change denot__B f' = denot__B (BAnd c (Bapply u d))
      rw [← g',g,denotB_and,denotB_and,i1]
    · rw [n,j,compose_subs_assoc]
    · rw [o,denotB_and,l,j]
      simp only [Bapply,Bapply_compose,denotB_and,intersect_assoc]

/-- The canonical witness can be chosen with the actual path syntax of the run. -/
theorem proposition_two_raw (p q : Prg) (s t : sub) (a b : Bexpr)
    (h : multi_Sstep ((p,s),a) ((q,t),b)) :
    ∃ u c, multi_Sstep ((p,id_sub),BTrue) ((q,u),c) ∧ t = compose_subs s u ∧
      denot__B b = denot__B (BAnd a (Bapply s c)) := by
  obtain ⟨u,c,⟨d,run,eq⟩,subEq,pcEq⟩ := proposition_two p q s t a b h
  change denot__B d = denot__B c at eq
  refine ⟨u,d,run,subEq,pcEq.trans ?_⟩
  rw [denotB_and,denotB_and,inverse_denotB,inverse_denotB,eq]

/-- In the printed order no canonical substitution works, even for one assignment.
    The initial substitution maps every variable to zero. -/
theorem proposition_two_printed_counterexample (x : string) :
    multi_Sstep ((PAsgn x (Aexpr.AConst 1),empty_map (Aexpr.AConst 0)),BTrue)
      ((PSkip,update (empty_map (Aexpr.AConst 0)) x (Aexpr.AConst 1)),BTrue) ∧
    ∀ u : sub, update (empty_map (Aexpr.AConst 0)) x (Aexpr.AConst 1) ≠
      compose_subs u (empty_map (Aexpr.AConst 0)) := by
  refine ⟨.tail (.Asgn_step x (Aexpr.AConst 1) (empty_map (Aexpr.AConst 0)) BTrue) .refl, ?_⟩
  intro u h
  have eq := congrFun h x
  rw [update_eq] at eq
  change Aexpr.AConst 1 = Aexpr.AConst 0 at eq
  cases eq

theorem sequence' (p q : Prg) (s t : sub) (a b : Bexpr)
    (i : multi_Sstep' ((p,id_sub),BTrue) ((PSkip,s),a))
    (j : multi_Sstep' ((q,id_sub),BTrue) ((PSkip,t),b)) :
    multi_Sstep' ((PSeq p q,id_sub),BTrue) ((PSkip,compose_subs s t),BAnd a (Bapply s b)) := by
  obtain ⟨c,h,e⟩ := i
  obtain ⟨d,k,f⟩ := j
  obtain ⟨u,l,m⟩ := SE_canonical' _ _ _ _ k s c
  refine ⟨u,clos_rtn1_trans (.tail (.Skip_step _ _ _) (seq_star _ _ _ _ _ _ _ h)) l,m.trans ?_⟩
  change denot__B c = denot__B a at e
  change denot__B d = denot__B b at f
  change denot__B (BAnd c (Bapply s d)) = denot__B (BAnd a (Bapply s b))
  rw [denotB_and,denotB_and,inverse_denotB,inverse_denotB,e,f]

/-- Theorem 4 (Completeness), with no associativity premise. -/
theorem theorem_four (p : Prg) (s : sub) (a : Bexpr)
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
    exact sequence' p q u v c d (i _ _ h) (j _ _ k)
  | PChoice p q i j =>
    rw [denotS_spec_choice] at h
    rcases h with l|r
    · obtain ⟨d,k,e⟩ := i _ _ l
      exact ⟨d,clos_rtn1_trans (.tail (.Ndet_step_l _ _ _ _) .refl) k,e⟩
    · obtain ⟨d,k,e⟩ := j _ _ r
      exact ⟨d,clos_rtn1_trans (.tail (.Ndet_step_r _ _ _ _) .refl) k,e⟩
  | PStar p i =>
    obtain ⟨t,k,rfl,rfl⟩ := h
    rw [traces_of,fam_iff] at k
    obtain ⟨n,k⟩ := k
    induction n generalizing t with
    | zero =>
      change t = TSkip at k
      subst t
      exact ⟨_,.tail (.Loop_step_halt _ _ _) .refl,rfl⟩
    | succ n ih =>
      obtain ⟨u,v,a,b,rfl⟩ := k
      obtain ⟨d,j,e⟩ := sequence' _ _ _ _ _ _ (i _ _ (trace_to_denotS _ _ a)) (ih v b)
      exact ⟨d,clos_rtn1_trans (.tail (.Loop_step_unfold _ _ _) .refl) j,e⟩

/-- The paper allows arbitrary program bodies, beyond the domain of `encode`. -/
def loopProgram (b : Bexpr) (p : Prg) : Prg :=
  PSeq (PStar (PSeq (PAsrt b) p)) (PAsrt (BNot b))

theorem encode_while (b : Bexpr) (p : Stmt) :
    encode (While b p) = loopProgram b (encode p) := rfl

/-- Proposition 3(iii), with the residual program the rules actually produce. -/
theorem while_T' (b : Bexpr) (p : Prg) (s : sub) (a : Bexpr) :
    multi_Sstep ((loopProgram b p,s),a)
      ((PSeq (PSeq p (PStar (PSeq (PAsrt b) p))) (PAsrt (BNot b)),s),
        BAnd a (Bapply s b)) :=
  .tail (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Skip_step _ _ _)))
    (.tail (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Seq_step _ _ _ _ _ _ _ (.Asrt_step _ _ _))))
    (.tail (.Seq_step _ _ _ _ _ _ _ (.Loop_step_unfold _ _ _)) .refl))

/-- The conclusion of `while_T` as stated is unreachable, so it can't be proved without a false premise. -/
theorem while_T_literal_false (b : Bexpr) (p : Prg) (s t : sub) (a c : Bexpr) :
    ¬ multi_Sstep ((loopProgram b p,s),a) ((PSeq p (loopProgram b p),t),c) := by
  intro h
  suffices ∀ y : SConfig, multi_Sstep ((loopProgram b p,s),a) y →
      (∃ r, y.1.1 = PSeq r (PAsrt (BNot b))) ∨ y.1.1 = PAsrt (BNot b) ∨ y.1.1 = PSkip by
    rcases this _ h with ⟨r,e⟩|e|e <;> simp [loopProgram] at e
  intro y k
  induction k with
  | refl => exact .inl ⟨_,rfl⟩
  | @tail x z e _ ih =>
    obtain ⟨⟨q,u⟩,d⟩ := x
    rcases ih with ⟨r,rfl⟩|rfl|rfl
    · cases e with
      | Skip_step => exact .inr (.inl rfl)
      | Seq_step => exact .inl ⟨_,rfl⟩
    · cases e; exact .inr (.inr rfl)
    · cases e

end TCS.Paper
