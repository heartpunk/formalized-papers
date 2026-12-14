module
public import TCS.Programs
@[expose] public section
namespace TCS

open NonDet Prg Stmt
def deterministic (p : Prg) := ∀ v, sub_singleton (denot_fun_nondet p v)
def m_loop (m : Nat) (b : Bexpr) (q : Prg) (v : Valuation) :=
  set_compose (n_fold_set m (denot_fun_nondet (PSeq (PAsrt b) q)))
    (denot_fun_nondet (PAsrt (.BNot b))) v

theorem while_m_loop (b : Bexpr) (s : Stmt) (v : Valuation) :
    denot_fun_nondet (encode (While b s)) v = Union_Fam (fun n => m_loop n b (encode s) v) := by
  funext w; apply propext
  simp only [encode,denot_fun_nondet,set_compose,fam_iff,m_loop]
  constructor
  · rintro ⟨x,⟨n,h⟩,k⟩; exact ⟨n,x,h,k⟩
  · rintro ⟨n,x,h,k⟩; exact ⟨x,⟨n,h⟩,k⟩

private theorem asrt_set (b : Bexpr) (v w : Valuation) :
    denot_fun_nondet (PAsrt b) v w ↔ Beval v b = true ∧ w = v := by
  cases h : Beval v b <;> simp [denot_fun_nondet,h,Singleton,Empty_set]

private theorem loop0 (b : Bexpr) (q : Prg) (v w : Valuation) :
    m_loop 0 b q v w ↔ Beval v b = false ∧ w = v := by
  simp only [m_loop,n_fold_set,set_compose,Singleton,asrt_set,Beval]
  simp

private theorem loopS (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation) :
    m_loop (m+1) b q v w ↔ Beval v b = true ∧ ∃ u, denot_fun_nondet q v u ∧ m_loop m b q u w := by
  unfold m_loop
  rw [n_fold_set]
  constructor
  · rintro ⟨z,⟨u,⟨x,a,h⟩,j⟩,k⟩
    obtain ⟨e,rfl⟩ := (asrt_set _ _ _).mp a
    exact ⟨e,u,h,z,j,k⟩
  · rintro ⟨e,u,h,z,j,k⟩
    exact ⟨z,⟨u,⟨v,(asrt_set _ _ _).mpr ⟨e,rfl⟩,h⟩,j⟩,k⟩

private theorem singled {X : Type} {A : Ensemble X} {x : X} (h : sub_singleton A) (i : A x) :
    A = Singleton x := by
  rcases h with rfl|⟨y,rfl⟩
  · exact False.elim i
  · exact congrArg Singleton (Eq.symm i)

theorem deterministic_loop_charact (m : Nat) (b : Bexpr) (q : Prg) (v : Valuation)
    (h : deterministic q) : sub_singleton (m_loop m b q v) := by
  apply sub_singleton_set_compose_first
  · apply sub_singleton_n_fold_set
    intro x
    apply sub_singleton_set_compose_first _ _ _ (sub_singleton_if _ _) h
  · intro x; exact sub_singleton_if _ _

def Vd : Valuation := empty_map 0

abbrev history (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation) :=
  ∃ vs : List Valuation, vs.length = m+1 ∧ vs.headD Vd = v ∧ vs.getLastD Vd = w ∧
    Beval (vs.getLastD Vd) b = false ∧ ∀ j, j < m → Beval ((List.drop (j) vs).headD Vd) b = true ∧
      denot_fun_nondet q ((List.drop (j) vs).headD Vd) = Singleton ((List.drop (j+1) vs).headD Vd)

theorem in_m_loop_charact (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation)
    (d : deterministic q) (h : m_loop m b q v w) : history m b q v w := by
  induction m generalizing v with
  | zero =>
    obtain ⟨e,ew⟩ := (loop0 _ _ _ _).mp h
    subst w
    exact ⟨[v],rfl,rfl,rfl,e,fun j k => False.elim (Nat.not_lt_zero j k)⟩
  | succ m ih =>
    obtain ⟨e,u,i,j⟩ := (loopS _ _ _ _ _).mp h
    obtain ⟨vs,l,a,c,f,k⟩ := ih u j
    cases vs with
    | nil => contradiction
    | cons x xs =>
      change x = u at a
      subst x
      refine ⟨v::u::xs,congrArg Nat.succ l,rfl,?_,?_,?_⟩
      · simpa [List.getLastD] using c
      · simpa [List.getLastD] using f
      · intro n hn
        cases n with
        | zero => exact ⟨e,singled (d v) i⟩
        | succ n => exact k n (Nat.lt_of_succ_lt_succ hn)

theorem singleton_m_loop_charact (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation)
    (d : deterministic q) (h : m_loop m b q v = Singleton w) : history m b q v w :=
  in_m_loop_charact m b q v w d (by rw [h]; rfl)

theorem in_m_loop_charact' (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation)
    (_d : deterministic q) (h : history m b q v w) : m_loop m b q v w := by
  induction m generalizing v with
  | zero =>
    obtain ⟨vs,l,i,j,k,_⟩ := h
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp l
    apply (loop0 _ _ _ _).mpr
    change u = v at i
    subst u
    exact ⟨k,j.symm⟩
  | succ m ih =>
    obtain ⟨vs,l,i,j,k,r⟩ := h
    match vs with
    | [] => contradiction
    | [_] => exact Nat.noConfusion (Nat.succ.inj l)
    | x::y::xs =>
      change x = v at i
      subst x
      obtain ⟨a,c⟩ := r 0 (Nat.zero_lt_succ _)
      change denot_fun_nondet q v = Singleton y at c
      apply (loopS _ _ _ _ _).mpr
      refine ⟨a,y,by rw [c]; rfl,ih y ⟨y::xs,Nat.succ.inj l,rfl,?_,?_,?_⟩⟩
      · simpa [List.getLastD] using j
      · simpa [List.getLastD] using k
      · exact fun n hn => r (n+1) (Nat.succ_lt_succ hn)

theorem singleton_m_loop_charact' (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation)
    (d : deterministic q) (h : history m b q v w) : m_loop m b q v = Singleton w :=
  singled (deterministic_loop_charact m b q v d) (in_m_loop_charact' m b q v w d h)

theorem m_loop_charact (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation)
    (d : deterministic q) : history m b q v w ↔ m_loop m b q v = Singleton w :=
  ⟨singleton_m_loop_charact' m b q v w d,singleton_m_loop_charact m b q v w d⟩

theorem m_loop_unique (m : Nat) (b : Bexpr) (q : Prg) (v w : Valuation) (d : deterministic q)
    (h : m_loop m b q v w) (l : Nat) (n : m ≠ l) : m_loop l b q v = Empty_set := by
  funext z; apply propext; refine iff_false_intro ?_
  intro k
  induction m generalizing l v with
  | zero =>
    cases l with
    | zero => exact n rfl
    | succ l => exact Bool.noConfusion (((loop0 _ _ _ _).mp h).1.symm.trans ((loopS _ _ _ _ _).mp k).1)
  | succ m ih =>
    obtain ⟨e,u,i,j⟩ := (loopS _ _ _ _ _).mp h
    cases l with
    | zero => exact Bool.noConfusion (e.symm.trans ((loop0 _ _ _ _).mp k).1)
    | succ l =>
      obtain ⟨_,x,a,c⟩ := (loopS _ _ _ _ _).mp k
      rw [singled (d v) i] at a
      change x = u at a
      subst x
      exact ih u j l (fun e => n (congrArg Nat.succ e)) c

theorem encoding_deterministic (s : Stmt) : deterministic (encode s) := by
  induction s with
  | Skip | Asgn => intro v; exact sub_singleton_singleton _
  | Seq p q i j => intro v; exact sub_singleton_set_compose_first _ _ _ (i v) j
  | If b p q i j =>
    intro v
    cases h : Beval v b
    · have k : denot_fun_nondet (encode (If b p q)) v = denot_fun_nondet (encode q) v := by
        funext w; simp [encode,denot_fun_nondet,h,Beval,set_compose,Union,Singleton,Empty_set]
      rw [k]; exact j v
    · have k : denot_fun_nondet (encode (If b p q)) v = denot_fun_nondet (encode p) v := by
        funext w; simp [encode,denot_fun_nondet,h,Beval,set_compose,Union,Singleton,Empty_set]
      rw [k]; exact i v
  | While b p i =>
    intro v
    rw [while_m_loop]
    apply union_fam_sub_singleton nat_eq_dec
    rcases Classical.em (∃ n w, m_loop n b (encode p) v w) with ⟨n,w,h⟩|none
    · exact .inl ⟨w,n,singled (deterministic_loop_charact _ _ _ _ i) h,
        fun j ne => m_loop_unique _ _ _ _ _ i h j (Ne.symm ne)⟩
    · exact .inr fun n => funext fun w => propext (iff_false_intro fun h => none ⟨n,w,h⟩)

end TCS
