module
public import ICTAC.Direct

/-!
Additional WHILE results for the ICTAC 2023 paper, beyond the Rocq submission.
Adapted from IctacCheck.lean by Claude (Opus 5.6) via @jtheory in
https://github.com/heartpunk/formalized-papers/issues/20.
-/

public section
namespace ICTAC.Paper
open While Stmt Bexpr trace_step

-- Compare arbitrary finite unfoldings. A shared input rules out a mismatch
-- between exiting immediately and taking another iteration.
private theorem loop_unique {S : Ensemble Branch} {g : Bexpr} {p : Stmt}
    (ih : ∀ F B F' B', S (F,B) → S (F',B') → Inhabited (Intersection B B') → (F,B) = (F',B'))
    (m n : Nat) (F F' : Valuation → Valuation) (B B' : Ensemble Valuation)
    (h : n_fold m (loop_helper S g p) (Singleton (fun v => v, Complement (denot__B g))) (F,B))
    (k : n_fold n (loop_helper S g p) (Singleton (fun v => v, Complement (denot__B g))) (F',B'))
    (w : Inhabited (Intersection B B')) : (F,B) = (F',B') := by
  induction m generalizing n F F' B B' with
  | zero =>
    cases n with
    | zero => exact Eq.trans h (Eq.symm k)
    | succ n =>
      obtain ⟨_,_,_,_,_,_,_,e⟩ := k
      obtain ⟨v,a,b⟩ := w
      change B' = _ at e
      have e0 : B = _ := (Prod.mk.inj h).2
      rw [e] at b; rw [e0] at a
      exact (a b.1).elim
  | succ m i =>
    obtain ⟨G,C,P,D,hG,hP,e1,e2⟩ := h
    change F = _ at e1; change B = _ at e2
    cases n with
    | zero =>
      obtain ⟨v,a,b⟩ := w
      have e0 : B' = _ := (Prod.mk.inj k).2
      rw [e2] at a; rw [e0] at b
      exact (b a.1).elim
    | succ n =>
      obtain ⟨G',C',P',D',hG',hP',e3,e4⟩ := k
      change F' = _ at e3; change B' = _ at e4
      subst e1 e2 e3 e4
      obtain ⟨v,⟨_,a,b⟩,⟨_,c,d⟩⟩ := w
      cases ih _ _ _ _ hP hP' ⟨v,a,c⟩
      cases i n _ _ _ _ hG hG' ⟨P v,b,d⟩
      rfl

/-- Lemma 1 (Pairwise Disjoint Preconditions), with no premise. -/
theorem lemma_one (p : Stmt) (F : Valuation → Valuation) (B : Ensemble Valuation)
    (F' : Valuation → Valuation) (B' : Ensemble Valuation)
    (h : denot__S p (F,B)) (k : denot__S p (F',B')) (w : Inhabited (Intersection B B')) :
    (F,B) = (F',B') := by
  induction p generalizing F B F' B' with
  | SSkip => exact Eq.trans h (Eq.symm k)
  | SAsgn x e => exact Eq.trans h (Eq.symm k)
  | SSeq p q i j =>
    obtain ⟨P,Q,C,D,hP,hQ,e1,e2⟩ := h
    obtain ⟨P',Q',C',D',hP',hQ',e3,e4⟩ := k
    change F = _ at e1; change B = _ at e2; change F' = _ at e3; change B' = _ at e4
    subst e1 e2 e3 e4
    obtain ⟨v,⟨a,b⟩,⟨c,d⟩⟩ := w
    cases i _ _ _ _ hP hP' ⟨v,a,c⟩
    cases j _ _ _ _ hQ hQ' ⟨P v,b,d⟩
    rfl
  | SIf g p q i j =>
    rw [denot__S] at h k
    simp only at h k
    obtain ⟨v,x,y⟩ := w
    rcases h with ⟨_,C,h,rfl,rfl⟩|⟨_,C,h,rfl,rfl⟩ <;> rcases k with ⟨_,D,k,rfl,rfl⟩|⟨_,D,k,rfl,rfl⟩
    · cases i _ _ _ _ h k ⟨v,x.1,y.1⟩; rfl
    · exact (y.2 x.2).elim
    · exact (x.2 y.2).elim
    · cases j _ _ _ _ h k ⟨v,x.1,y.1⟩; rfl
  | SWhile g p i =>
    rw [denot__S] at h k
    cases h with
    | @Fam_intro m _ h => cases k with
      | @Fam_intro n _ k => exact loop_unique i m n _ _ _ _ h k w

/-- Discharge the artifact’s explicit disjointness premise for every program. -/
theorem partial_function_unconditional (p : Stmt) : partial_function (big_step_partial p) :=
  big_step_is_partial_function lemma_one p

/-! Theorem 2. An input satisfying the final path condition also satisfies
every prefix, so it forces the same branch at each step of both traces. -/
private theorem pc_mono {x y : trace__S × Stmt} {v : Valuation} (h : red_star__S x y)
    (k : denot__B (acc_pc y.1 id_sub) v) : denot__B (acc_pc x.1 id_sub) v := by
  obtain ⟨u,e⟩ := trace_extends x.2 y.2 x.1 y.1 h
  rw [e,pc_concat_intersect] at k
  exact k.1

private theorem clash {t : trace__S} {b : Bexpr} {v : Valuation}
    (h : denot__B (acc_pc (t ++ [Cond b]) id_sub) v)
    (k : denot__B (acc_pc (t ++ [Cond (.BNot b)]) id_sub) v) : False := by
  rw [acc_pc_cond_last] at h k
  simp [denot__B,Beval,Bapply] at h k
  exact Bool.noConfusion (h.2.symm.trans k.2)

private theorem step_det {v : Valuation} {x y : trace__S × Stmt} (h : red__S x y) :
    ∀ z, red__S x z → denot__B (acc_pc y.1 id_sub) v → denot__B (acc_pc z.1 id_sub) v → y = z := by
  induction h with
  | red_asgn => intro z k _ _; cases k; rfl
  | red_cond_true => intro z k a b; cases k; · rfl
                     · exact (clash a b).elim
  | red_cond_false => intro z k a b; cases k; · exact (clash b a).elim
                      · rfl
  | red_loop_true => intro z k a b; cases k; · rfl
                     · exact (clash a b).elim
  | red_loop_false => intro z k a b; cases k; · exact (clash b a).elim
                      · rfl
  | red_skip =>
    intro z k _ _
    cases k with
    | red_skip => rfl
    | red_seq _ _ _ _ _ e => cases e
  | red_seq _ _ _ _ _ s ih =>
    intro z k a b
    cases k with
    | red_skip => cases s
    | red_seq _ _ _ _ _ e => cases ih _ e a b; rfl

private theorem star_det {v : Valuation} {x y : trace__S × Stmt} (h : clos_refl_trans_1n red__S x y) :
    ∀ z, clos_refl_trans_1n red__S x z → y.2 = SSkip → z.2 = SSkip →
      denot__B (acc_pc y.1 id_sub) v → denot__B (acc_pc z.1 id_sub) v → y = z := by
  induction h with
  | @refl x =>
    intro z k e _ _ _
    cases k with
    | refl => rfl
    | head s _ => obtain ⟨t,q⟩ := x; change q = SSkip at e; subst e; cases s
  | @head x m y s r ih =>
    intro z k e f a b
    cases k with
    | refl => obtain ⟨t,q⟩ := x; change q = SSkip at f; subst f; cases s
    | head s' r' =>
      cases step_det s _ s' (pc_mono (clos_rt1n_rtn1 r) a) (pc_mono (clos_rt1n_rtn1 r') b)
      exact ih z r' e f a b

/-- Equality of images transfers feasibility from the first trace to the second. -/
theorem theorem_two_injective (p : Stmt) (t u : trace__S) (ct : canonical p t) (cu : canonical p u)
    (f : feasible t) (e : PHI t = PHI u) : t = u := by
  obtain ⟨v,hv⟩ := f
  have hu : denot__B (acc_pc u id_sub) v := by
    have := (Prod.mk.inj e).2; rw [← this]; exact hv
  exact congrArg Prod.fst (star_det (clos_rtn1_rt1n ct) _ (clos_rtn1_rt1n cu) rfl rfl hv hu)

/-- Theorem 2: each nonempty piece has exactly one trace. -/
theorem theorem_two (p : Stmt) (F : Valuation → Valuation) (B : Ensemble Valuation)
    (h : denot__S p (F,B)) (a : Inhabited B) :
    ∃ t, (canonical p t ∧ feasible t ∧ PHI t = (F,B)) ∧
      ∀ u, canonical p u → PHI u = (F,B) → u = t := by
  obtain ⟨t,c,e⟩ := big_to_small p F B h a
  have f : feasible t := by change Inhabited (PHI t).2; rw [e]; exact a
  exact ⟨t,⟨c,f,e⟩,fun u cu eu => (theorem_two_injective p t u c cu f (e.trans eu.symm)).symm⟩

/-! Corollary 2. Prove determinism directly for symbolic configurations.
The trace correspondence alone compares path conditions by denotation. -/
private theorem direct_mono {v : Valuation} {x y : SConfig} (h : Sstep x y)
    (k : Beval v y.2 = true) : Beval v x.2 = true := by
  induction h with
  | Seq_step _ _ _ _ _ _ _ _ ih => exact ih k
  | Asgn_step | Skip_step => exact k
  | _ => exact ((Bool.and_eq_true _ _).mp k).1

private theorem direct_star_mono {v : Valuation} {x y : SConfig} (h : clos_refl_trans_1n Sstep x y)
    (k : Beval v y.2 = true) : Beval v x.2 = true := by
  induction h with
  | refl => exact k
  | head s _ ih => exact direct_mono s (ih k)

private theorem direct_clash {v : Valuation} {a b : Bexpr} (h : Beval v (BAnd a b) = true)
    (k : Beval v (BAnd a (BNot b)) = true) : False := by
  simp [Beval] at h k; exact Bool.noConfusion (h.2.symm.trans k.2)

private theorem direct_det {v : Valuation} {x y : SConfig} (h : Sstep x y) :
    ∀ z, Sstep x z → Beval v y.2 = true → Beval v z.2 = true → y = z := by
  induction h with
  | Asgn_step => intro z k _ _; cases k; rfl
  | IfTrue_step => intro z k a b; cases k; · rfl
                   · exact (direct_clash a b).elim
  | IfFalse_step => intro z k a b; cases k; · exact (direct_clash b a).elim
                    · rfl
  | WhileTrue_step => intro z k a b; cases k; · rfl
                      · exact (direct_clash a b).elim
  | WhileFalse_step => intro z k a b; cases k; · exact (direct_clash b a).elim
                       · rfl
  | Skip_step =>
    intro z k _ _
    cases k with
    | Skip_step => rfl
    | Seq_step _ _ _ _ _ _ _ e => cases e
  | Seq_step _ _ _ _ _ _ _ s ih =>
    intro z k a b
    cases k with
    | Skip_step => cases s
    | Seq_step _ _ _ _ _ _ _ e => cases ih _ e a b; rfl

private theorem direct_star_det {v : Valuation} {x y : SConfig} (h : clos_refl_trans_1n Sstep x y) :
    ∀ z, clos_refl_trans_1n Sstep x z → y.1.1 = SSkip → z.1.1 = SSkip →
      Beval v y.2 = true → Beval v z.2 = true → y = z := by
  induction h with
  | @refl x =>
    intro z k e _ _ _
    cases k with
    | refl => rfl
    | head s _ => obtain ⟨⟨q,t⟩,c⟩ := x; change q = SSkip at e; subst e; cases s
  | @head x m y s r ih =>
    intro z k e f a b
    cases k with
    | refl => obtain ⟨⟨q,t⟩,c⟩ := x; change q = SSkip at f; subst f; cases s
    | head s' r' =>
      cases direct_det s _ s' (direct_star_mono r a) (direct_star_mono r' b)
      exact ih z r' e f a b

/-- Each terminating input selects a unique final substitution and path condition. -/
theorem corollary_two (p : Stmt) (v w : Valuation) (h : denot_fun p v = some w) :
    ∃ s a, (multi_Sstep ((p,id_sub),BTrue) ((SSkip,s),a) ∧ Beval v a = true) ∧
      ∀ s' a', multi_Sstep ((p,id_sub),BTrue) ((SSkip,s'),a') → Beval v a' = true →
        s' = s ∧ a' = a := by
  obtain ⟨s,a,i,j⟩ := completeness p v w h
  refine ⟨s,a,⟨i,j⟩,fun s' a' k l => ?_⟩
  cases direct_star_det (clos_rtn1_rt1n i) _ (clos_rtn1_rt1n k) rfl rfl j l
  exact ⟨rfl,rfl⟩

end ICTAC.Paper
