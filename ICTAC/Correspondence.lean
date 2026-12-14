module
public import ICTAC.SmallStep
public import ICTAC.BigStep
@[expose] public section
namespace ICTAC
open While Stmt trace_step Bexpr

def acc_subst : trace__S → sub → sub
  | [], s => s
  | Asgn x e :: t, s => acc_subst t (update s x (Aapply s e))
  | Cond _ :: t, s => acc_subst t s

theorem acc_subst_asgn_last (t : trace__S) (s : sub) (x : string) (e : Aexpr) :
    acc_subst (t ++ [Asgn x e]) s = update (acc_subst t s) x (Aapply (acc_subst t s) e) := by
  induction t generalizing s with
  | nil => rfl
  | cons a _ ih => cases a <;> exact ih _

theorem acc_subst_cond_last (t : trace__S) (s : sub) (b : Bexpr) :
    acc_subst (t ++ [Cond b]) s = acc_subst t s := by
  induction t generalizing s with
  | nil => rfl
  | cons a _ ih => cases a <;> exact ih _

theorem acc_subst_concat (u t : trace__S) (s : sub) :
    acc_subst (u ++ t) s = acc_subst t (acc_subst u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a _ ih => cases a <;> exact ih _

theorem asgn_acc_subst' (s : sub) (x : string) (e : Aexpr) (v : Valuation) (y : string) :
    denot_sub (acc_subst [Asgn x e] id_sub) (denot_sub s v) y =
    denot_sub (update s x (Aapply s e)) v y := by
  simp only [denot_sub,acc_subst,asgn_sound,comp_id]

theorem asgn_acc_subst (s : sub) (x : string) (e : Aexpr) :
    (fun v => denot_sub (acc_subst [Asgn x e] id_sub) (denot_sub s v)) =
    denot_sub (update s x (Aapply s e)) := funext fun v => funext (asgn_acc_subst' s x e v)

theorem acc_subst_comp (t : trace__S) (s : sub) :
    denot_sub (acc_subst t s) = fun v => denot_sub (acc_subst t id_sub) (denot_sub s v) := by
  induction t generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | Cond => exact ih s
    | Asgn x e =>
      simp only [acc_subst]
      rw [ih,ih (update id_sub x _)]
      simp only [denot_sub,asgn_sound,comp_id]

theorem acc_subst_concat_comp (s t : trace__S) :
    denot_sub (acc_subst (s++t) id_sub) =
      fun v => denot_sub (acc_subst t id_sub) (denot_sub (acc_subst s id_sub) v) := by
  rw [acc_subst_concat,acc_subst_comp]

def acc_pc : trace__S → sub → Bexpr
  | [], _ => BTrue
  | Asgn x e :: t, s => acc_pc t (update s x (Aapply s e))
  | Cond b :: t, s => BAnd (Bapply s b) (acc_pc t s)

theorem acc_pc_asgn_last (t : trace__S) (s : sub) (x : string) (e : Aexpr) :
    acc_pc (t ++ [Asgn x e]) s = acc_pc t s := by
  induction t generalizing s with
  | nil => rfl
  | cons a _ ih => cases a <;> simp only [List.cons_append,acc_pc,ih]

theorem acc_pc_cond_last (t : trace__S) (s : sub) (b : Bexpr) :
    denot__B (acc_pc (t ++ [Cond b]) s) =
      denot__B (BAnd (acc_pc t s) (Bapply (acc_subst t s) b)) := by
  induction t generalizing s with
  | nil => simp only [List.nil_append,acc_pc,acc_subst,denotB_and]; exact intersect_comm _ _ _
  | cons a t ih =>
    cases a with
    | Asgn => exact ih _
    | Cond => simp only [List.cons_append,acc_pc,acc_subst,denotB_and,ih,intersect_assoc]

theorem intersect_full' {X : Type} (A : Ensemble X) : Intersection A Full_set = A := by
  rw [intersect_comm,intersect_full]

theorem denot_acc_pc_cond (b : Bexpr) : denot__B (acc_pc [Cond b] id_sub) = denot__B b := by
  simp only [acc_pc,denotB_and,Bapply_id,denotB_top,intersect_full']

theorem concat_pc (s t : trace__S) (u : sub) :
    denot__B (acc_pc (s++t) u) = denot__B (BAnd (acc_pc s u) (acc_pc t (acc_subst s u))) := by
  induction s generalizing u with
  | nil => simp only [List.nil_append,acc_pc,acc_subst,denotB_and,denotB_top,intersect_full]
  | cons a s ih =>
    cases a with
    | Asgn => exact ih _
    | Cond => simp only [List.cons_append,acc_pc,acc_subst,denotB_and,ih,intersect_assoc]

theorem backwards_comp (t : trace__S) (s : sub) :
    denot__B (acc_pc t s) = inverse_image (denot_sub s) (denot__B (acc_pc t id_sub)) := by
  induction t generalizing s with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | Asgn x e =>
      simp only [acc_pc]
      rw [ih,ih (update id_sub x _),inverse_inverse]
      funext v
      unfold inverse_image
      simp only [denot_sub,asgn_sound,comp_id]
    | Cond b =>
      simp only [acc_pc,denotB_and,Bapply_id,inverse_intersection,inverse_denotB]
      rw [ih]

theorem pc_concat_intersect (s t : trace__S) :
    denot__B (acc_pc (s++t) id_sub) = Intersection (denot__B (acc_pc s id_sub))
      (inverse_image (denot_sub (acc_subst s id_sub)) (denot__B (acc_pc t id_sub))) := by
  rw [concat_pc,denotB_and,backwards_comp t]

def PHI (t : trace__S) : Branch := (denot_sub (acc_subst t id_sub),denot__B (acc_pc t id_sub))
def feasible (t : trace__S) := Inhabited (denot__B (acc_pc t id_sub))

theorem empty_feasible : feasible [] := ⟨fun _ => 0,rfl⟩

theorem feasible_app (s t : trace__S) (h : feasible (s++t)) : feasible s ∧ feasible t := by
  rw [feasible,pc_concat_intersect] at h
  obtain ⟨v,a,b⟩ := h
  exact ⟨⟨v,a⟩,⟨denot_sub (acc_subst s id_sub) v,b⟩⟩

private theorem phi_seq (s t : trace__S) : PHI (s++t) =
    (fun v => (PHI t).1 ((PHI s).1 v), Intersection (PHI s).2 (inverse_image (PHI s).1 (PHI t).2)) := by
  unfold PHI
  rw [acc_subst_concat_comp,pc_concat_intersect]

private theorem phi_cond (b : Bexpr) (t : trace__S) :
    PHI (Cond b :: t) = ((PHI t).1,Intersection (denot__B b) (PHI t).2) := by
  simp only [PHI,acc_subst,acc_pc,denotB_and,Bapply_id]

private theorem phi_empty : PHI [] = (id,Full_set) := by
  simp only [PHI,acc_pc,denotB_top]; rfl

private theorem phi_asgn (x : string) (e : Aexpr) : PHI [Asgn x e] =
    (fun v => update v x (Aeval v e),Full_set) := by
  simp only [PHI,acc_pc,denotB_top,acc_subst,Prod.mk.injEq,and_true]
  funext v
  simp only [denot_sub,asgn_sound,comp_id]

theorem small_to_big_loop' (b : Bexpr) (p : Stmt) (t : trace__S)
    (c : canonical (SWhile b p) t) (f : feasible t)
    (body : ∀ u, canonical p u → feasible u → denot__S p (PHI u)) :
    denot__S (SWhile b p) (PHI t) := by
  obtain ⟨u,⟨rfl,i⟩|rfl⟩ := (canonical_while _ _ _).mp c
  · obtain ⟨s,r,rfl,k,l⟩ := sequence_concat _ _ _ i
    obtain ⟨fs,fr⟩ := feasible_app s r (feasible_app [Cond b] _ f).2
    have recur := small_to_big_loop' b p r l fr body
    change denot__S _ (PHI (Cond b :: (s++r)))
    rw [phi_cond,phi_seq]
    exact denot_while__S b p _ _ _ _ (body s k fs) recur
  · rw [phi_cond,phi_empty,denotB_neg,intersect_full']
    exact denot_while0__S b p
termination_by t.length
decreasing_by subst_vars; simp; exact Nat.le_add_left _ _

theorem small_to_big (p : Stmt) (t : trace__S) (c : canonical p t) (f : feasible t) :
    denot__S p (PHI t) := by
  induction p generalizing t with
  | SSkip => rw [(canonical_skip _).mp c,phi_empty]; rfl
  | SAsgn x e => rw [(canonical_asgn _ _ _).mp c,phi_asgn]; rfl
  | SSeq p q i j =>
    obtain ⟨s,u,rfl,k,l⟩ := sequence_concat _ _ _ c
    obtain ⟨a,b⟩ := feasible_app _ _ f
    rw [phi_seq]
    exact denot_seq__S _ _ _ _ _ _ (i s k a) (j u l b)
  | SIf b p q i j =>
    obtain ⟨u,⟨rfl,h⟩|⟨rfl,h⟩⟩ := (canonical_if _ _ _ _).mp c
    · have k := i u h (feasible_app _ _ f).2
      rw [List.singleton_append,phi_cond,intersect_comm]
      exact .inl ⟨_,_,k,rfl,rfl⟩
    · have k := j u h (feasible_app _ _ f).2
      rw [List.singleton_append,phi_cond,denotB_neg,intersect_comm]
      exact .inr ⟨_,_,k,rfl,rfl⟩
  | SWhile b p i => exact small_to_big_loop' b p t c f i

theorem big_to_small (p : Stmt) (F : Valuation → Valuation) (B : Ensemble Valuation)
    (h : denot__S p (F,B)) (a : Inhabited B) : ∃ t, canonical p t ∧ PHI t = (F,B) := by
  induction p generalizing F B with
  | SSkip => exact ⟨[],.refl,phi_empty.trans (Eq.symm h)⟩
  | SAsgn x e => exact ⟨_,(canonical_asgn _ _ _).mpr rfl,(phi_asgn x e).trans (Eq.symm h)⟩
  | SSeq p q i j =>
    obtain ⟨P,Q,C,D,hP,hQ,e,k⟩ := h
    change F = _ at e
    change B = _ at k
    subst F B
    obtain ⟨v,b,c⟩ := a
    obtain ⟨s,cs,es⟩ := i P C hP ⟨v,b⟩
    obtain ⟨t,ct,et⟩ := j Q D hQ ⟨P v,c⟩
    exact ⟨_,concat_sequence _ _ _ _ cs ct,by rw [phi_seq,es,et]⟩
  | SIf g p q i j =>
    rw [denot__S] at h
    simp only at h
    rcases h with ⟨_,D,k,rfl,rfl⟩|⟨_,D,k,rfl,rfl⟩ <;> obtain ⟨v,b,_⟩ := a
    · obtain ⟨t,c,e⟩ := i _ D k ⟨v,b⟩
      exact ⟨Cond g::t,(canonical_if _ _ _ _).mpr ⟨t,.inl ⟨rfl,c⟩⟩,by rw [phi_cond,e,intersect_comm]⟩
    · obtain ⟨t,c,e⟩ := j _ D k ⟨v,b⟩
      exact ⟨Cond (.BNot g)::t,(canonical_if _ _ _ _).mpr ⟨t,.inr ⟨rfl,c⟩⟩,
        by rw [phi_cond,e,denotB_neg,intersect_comm]⟩
  | SWhile g p i =>
    rw [denot__S] at h
    cases h with
    | @Fam_intro m _ hm =>
      induction m generalizing F B with
      | zero =>
        refine ⟨[Cond (.BNot g)],(canonical_while _ _ _).mpr ⟨[],.inr rfl⟩,?_⟩
        rw [phi_cond,phi_empty,denotB_neg,intersect_full']
        exact Eq.symm hm
      | succ m ih =>
        obtain ⟨G,C,P,D,hG,hP,e,k⟩ := hm
        change F = _ at e
        change B = _ at k
        subst F B
        obtain ⟨v,_,b,c⟩ := a
        obtain ⟨s,cs,es⟩ := i P D hP ⟨v,b⟩
        obtain ⟨t,ct,et⟩ := ih G C ⟨P v,c⟩ hG
        exact ⟨Cond g::(s++t),(canonical_while _ _ _).mpr
          ⟨s++t,.inl ⟨rfl,concat_sequence _ _ _ _ cs ct⟩⟩,by rw [phi_cond,phi_seq,es,et]⟩

theorem big_small_correspondence (p : Stmt) :
    (∃ F B, denot__S p (F,B) ∧ Inhabited B) ↔ ∃ t, canonical p t ∧ feasible t := by
  constructor
  · rintro ⟨F,B,h,a⟩
    obtain ⟨t,c,e⟩ := big_to_small p F B h a
    refine ⟨t,c,?_⟩
    change Inhabited (PHI t).2
    rw [e]
    exact a
  · rintro ⟨t,c,f⟩
    exact ⟨(PHI t).1,(PHI t).2,small_to_big p t c f,f⟩

end ICTAC
