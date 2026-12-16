module
public import TCS.Traces
@[expose] public section
namespace TCS

open Trace Trc NonDet Prg Bexpr

def denot_fun_nondet : Prg → Valuation → Ensemble Valuation
  | PSkip,v => Singleton v
  | PAsgn x e,v => Singleton (update v x (Aeval v e))
  | PAsrt b,v => bif Beval v b then Singleton v else Empty_set
  | PChoice p q,v => Union (denot_fun_nondet p v) (denot_fun_nondet q v)
  | PStar p,v => Union_Fam (fun n => n_fold_set n (denot_fun_nondet p) v)
  | PSeq p q,v => set_compose (denot_fun_nondet p) (denot_fun_nondet q) v

theorem unfolding_iterations (p : Prg) :
    denot_fun_nondet (PStar p) = denot_fun_nondet (PChoice PSkip (PSeq p (PStar p))) := by
  funext v w; apply propext
  simp only [denot_fun_nondet,Union,set_compose,fam_iff]
  constructor
  · rintro ⟨_|n,h⟩
    · exact .inl h
    · obtain ⟨u,i,j⟩ := h; exact .inr ⟨u,i,n,j⟩
  · rintro (h|⟨u,i,n,j⟩)
    · exact ⟨0,h⟩
    · exact ⟨n+1,u,i,j⟩

theorem choice_distributes (p q r : Prg) :
    denot_fun_nondet (PSeq (PChoice p q) r) =
    denot_fun_nondet (PChoice (PSeq p r) (PSeq q r)) := by
  funext v w; simp only [denot_fun_nondet,Union,set_compose,or_and_right,exists_or]

theorem denot_fun_unit_l (t : Trc) : denot_fun t = denot_fun (TSeq TSkip t) := rfl
theorem denot_fun_unit_r (t : Trc) : denot_fun t = denot_fun (TSeq t TSkip) := by
  funext v; rw [denot_fun]; cases denot_fun t v <;> rfl

def n_fold_seq : Nat → Ensemble Trc → Ensemble Trc
  | 0,_ => Singleton TSkip
  | n+1,ts => fun t => ∃ u v, ts u ∧ n_fold_seq n ts v ∧ t = TSeq u v

def traces_of : Prg → Ensemble Trc
  | PSkip => Singleton TSkip
  | PAsgn x e => Singleton (TAsgn x e)
  | PAsrt b => Singleton (TAsrt b)
  | PChoice p q => Union (traces_of p) (traces_of q)
  | PStar p => Union_Fam (fun n => n_fold_seq n (traces_of p))
  | PSeq p q => fun x => ∃ t u, traces_of p t ∧ traces_of q u ∧ x = TSeq t u

theorem traces_of_loop_step (p : Prg) (n : Nat) (u v : Trc)
    (i : traces_of p u) (j : n_fold_seq n (traces_of p) v) :
    n_fold_seq (n+1) (traces_of p) (TSeq u v) := ⟨u,v,i,j,rfl⟩

private theorem seq_runs (f g : Valuation → Ensemble Valuation) (a b : Ensemble Trc)
    (i : ∀ v w, f v w ↔ ∃ t, denot_fun t v = some w ∧ a t)
    (j : ∀ v w, g v w ↔ ∃ t, denot_fun t v = some w ∧ b t) (v w : Valuation) :
    set_compose f g v w ↔ ∃ t, denot_fun t v = some w ∧ ∃ u r, a u ∧ b r ∧ t = TSeq u r := by
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨u,c,d⟩ := (i _ _).mp h
    obtain ⟨r,e,l⟩ := (j _ _).mp k
    exact ⟨TSeq u r,option_inversion' ⟨x,c,e⟩,u,r,d,l,rfl⟩
  · rintro ⟨_,h,u,r,d,l,rfl⟩
    rw [denot_fun] at h
    obtain ⟨x,c,e⟩ := option_inversion h
    exact ⟨x,(i _ _).mpr ⟨u,c,d⟩,(j _ _).mpr ⟨r,e,l⟩⟩

theorem traces_of_correspondence (p : Prg) (v : Valuation) :
    denot_fun_nondet p v = fun w => ∃ t, denot_fun t v = some w ∧ traces_of p t := by
  funext w; apply propext
  induction p generalizing v w with
  | PSkip | PAsgn => simp [denot_fun_nondet,Singleton,traces_of,denot_fun,eq_comm]
  | PAsrt b => cases h : Beval v b <;> simp [denot_fun_nondet,Singleton,Empty_set,traces_of,denot_fun,h,eq_comm]
  | PSeq p q i j => exact seq_runs _ _ _ _ i j v w
  | PChoice p q i j => simp only [denot_fun_nondet,Union,traces_of,i,j,and_or_left,exists_or]
  | PStar p i =>
    have iter (n : Nat) (x y : Valuation) : n_fold_set n (denot_fun_nondet p) x y ↔
        ∃ t, denot_fun t x = some y ∧ n_fold_seq n (traces_of p) t := by
      induction n generalizing x y with
      | zero => simp [n_fold_set,n_fold_seq,Singleton,denot_fun,eq_comm]
      | succ n j => exact seq_runs _ _ _ _ i j x y
    simp only [denot_fun_nondet,traces_of,fam_iff,iter]
    constructor
    · rintro ⟨n,t,h,k⟩; exact ⟨t,h,n,k⟩
    · rintro ⟨t,h,n,k⟩; exact ⟨n,t,h,k⟩

theorem denot_sub_sound (s : sub) (v : Valuation) (e : Aexpr) :
    Aeval (denot_sub s v) e = Aeval v (Aapply s e) := comp_sub v s e
theorem inverse_denotB (s : sub) (g : Bexpr) :
    denot__B (Bapply s g) = inverse_image (denot_sub s) (denot__B g) := by
  funext v; simp [denot__B, inverse_image, denot_sub, comp_subB]


abbrev Branch := sub × Bexpr
def denot__S (p : Prg) : Ensemble Branch :=
  fun (s,b) => ∃ t, traces_of p t ∧ s = Sub t ∧ b = PC t

theorem Sub_skip_unit_l (t : Trc) : Sub (TSeq TSkip t) = Sub t := Sub_unit_l t
theorem Sub_skip_unit_r (t : Trc) : Sub (TSeq t TSkip) = Sub t := Sub_unit_r t
theorem sub_trace_app (u v : Trc) : Sub (TSeq u v) = compose_subs (Sub u) (Sub v) := rfl
theorem pc_trace_app (u v : Trc) : PC (TSeq u v) = BAnd (PC u) (Bapply (Sub u) (PC v)) := rfl

theorem denotS_spec_seq (p q : Prg) :
    denot__S (PSeq p q) = fun (s,b) => ∃ u v a c, denot__S p (u,a) ∧ denot__S q (v,c) ∧
      s = compose_subs u v ∧ b = BAnd a (Bapply u c) := by
  funext ⟨s,b⟩; apply propext
  constructor
  · rintro ⟨_,⟨t,r,i,j,rfl⟩,rfl,rfl⟩
    exact ⟨_,_,_,_,⟨t,i,rfl,rfl⟩,⟨r,j,rfl,rfl⟩,rfl,rfl⟩
  · rintro ⟨_,_,_,_,⟨t,i,rfl,rfl⟩,⟨r,j,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,⟨t,r,i,j,rfl⟩,rfl,rfl⟩

theorem denotS_spec_choice (p q : Prg) :
    denot__S (PChoice p q) = Union (denot__S p) (denot__S q) := by
  funext ⟨s,b⟩; simp only [denot__S,traces_of,Union,or_and_right,exists_or]

def n_fold_PSeq : Nat → Prg → Prg
  | 0,_ => PSkip
  | n+1,p => PSeq p (n_fold_PSeq n p)

theorem n_fold_prg_trace (n : Nat) (p : Prg) (t : Trc) :
    n_fold_seq n (traces_of p) t ↔ traces_of (n_fold_PSeq n p) t := by
  induction n generalizing t with
  | zero => exact Iff.rfl
  | succ n i => simp only [n_fold_seq,n_fold_PSeq,traces_of,i]

theorem denotS_spec_ind (p : Prg) :
    denot__S (PStar p) = Union_Fam (fun n => denot__S (n_fold_PSeq n p)) := by
  funext ⟨s,b⟩; apply propext
  simp only [denot__S,traces_of,fam_iff,n_fold_prg_trace]
  constructor
  · rintro ⟨t,⟨n,i⟩,h,k⟩; exact ⟨n,t,i,h,k⟩
  · rintro ⟨n,t,i,h,k⟩; exact ⟨t,⟨n,i⟩,h,k⟩

theorem denotS_spec_unfold (p : Prg) :
    denot__S (PStar p) = Union (denot__S PSkip) (denot__S (PSeq p (PStar p))) := by
  funext ⟨s,b⟩; apply propext
  simp only [denot__S,traces_of,fam_iff,Union]
  constructor
  · rintro ⟨t,⟨_|n,i⟩,h,k⟩
    · exact .inl ⟨t,i,h,k⟩
    · obtain ⟨u,v,a,c,e⟩ := i
      exact .inr ⟨t,⟨u,v,a,⟨n,c⟩,e⟩,h,k⟩
  · rintro (⟨t,i,h,k⟩|⟨t,⟨u,v,a,⟨n,c⟩,e⟩,h,k⟩)
    · exact ⟨t,⟨0,i⟩,h,k⟩
    · exact ⟨t,⟨n+1,u,v,a,c,e⟩,h,k⟩

theorem SE_complete (p : Prg) (v w : Valuation) (h : denot_fun_nondet p v w) :
    ∃ s b, denot__S p (s,b) ∧ Beval v b = true ∧ denot_sub s v = w := by
  rw [traces_of_correspondence] at h
  obtain ⟨t,c,i⟩ := h
  exact ⟨_,_,⟨t,i,rfl,rfl⟩,(trace_correspondence _ _ _).mp c⟩

theorem SE_correct (p : Prg) (v : Valuation) (s : sub) (b : Bexpr)
    (h : denot__S p (s,b)) (k : Beval v b = true) : denot_fun_nondet p v (denot_sub s v) := by
  rw [traces_of_correspondence]
  obtain ⟨t,i,rfl,rfl⟩ := h
  exact ⟨t,(trace_correspondence _ _ _).mpr ⟨k,rfl⟩,i⟩

end TCS
