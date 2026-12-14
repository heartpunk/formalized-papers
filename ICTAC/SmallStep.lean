module
public import ICTAC.Syntax
public import ICTAC.Maps
@[expose] public section
namespace ICTAC
open While Stmt

section
variable {A : Type} {R : A → A → Prop}

inductive clos_refl_trans_n1 {X : Type} (r : X → X → Prop) (x : X) : X → Prop where
  | refl : clos_refl_trans_n1 r x x
  | tail {y z} : r y z → clos_refl_trans_n1 r x y → clos_refl_trans_n1 r x z

inductive clos_refl_trans_1n {X : Type} (r : X → X → Prop) : X → X → Prop where
  | refl {x} : clos_refl_trans_1n r x x
  | head {x y z} : r x y → clos_refl_trans_1n r y z → clos_refl_trans_1n r x z

theorem clos_rtn1_trans {x y z : A} (i : clos_refl_trans_n1 R x y)
    (j : clos_refl_trans_n1 R y z) : clos_refl_trans_n1 R x z := by
  induction j with
  | refl => exact i
  | tail e _ ih => exact .tail e ih

theorem clos_rtn1_rt1n {x y : A} (i : clos_refl_trans_n1 R x y) :
    clos_refl_trans_1n R x y := by
  induction i with
  | refl => exact .refl
  | tail e prev ih =>
    clear prev
    revert e
    induction ih with
    | refl => exact fun e => .head e .refl
    | head a _ k => exact fun e => .head a (k e)

theorem clos_rt1n_rtn1 {x y : A} (i : clos_refl_trans_1n R x y) :
    clos_refl_trans_n1 R x y := by
  induction i with
  | refl => exact .refl
  | head e _ ih => exact clos_rtn1_trans (.tail e .refl) ih

theorem clos_rt1n_rtn1_iff (x y : A) :
    clos_refl_trans_1n R x y ↔ clos_refl_trans_n1 R x y :=
  ⟨clos_rt1n_rtn1,clos_rtn1_rt1n⟩

theorem app_tail_inj (t s u : List A) (h : t ++ s = t ++ u) : s = u :=
  List.append_cancel_left h

theorem app_nil_unique_r (t s : List A) (h : t = t ++ s) : s = [] :=
  List.append_cancel_left (show t ++ s = t ++ [] by simpa using h.symm)

theorem app_nil_unique_l (t s : List A) (h : t = s ++ t) : s = [] :=
  by
    have e := congrArg List.length h.symm
    rw [List.length_append] at e
    exact List.eq_nil_of_length_eq_zero (Nat.add_right_cancel (e.trans (Nat.zero_add _).symm))
end

inductive trace_step where
  | Asgn (x : string) (e : Aexpr)
  | Cond (b : Bexpr)
open trace_step
abbrev trace__S := List trace_step

inductive red__S : trace__S × Stmt → trace__S × Stmt → Prop where
  | red_asgn (t x e) : red__S (t, SAsgn x e) (t ++ [Asgn x e], SSkip)
  | red_cond_true (t b p q) : red__S (t, SIf b p q) (t ++ [Cond b], p)
  | red_cond_false (t b p q) : red__S (t, SIf b p q) (t ++ [Cond (.BNot b)], q)
  | red_loop_true (t b p) : red__S (t, SWhile b p) (t ++ [Cond b], SSeq p (SWhile b p))
  | red_loop_false (t b p) : red__S (t, SWhile b p) (t ++ [Cond (.BNot b)], SSkip)
  | red_skip (t p) : red__S (t, SSeq SSkip p) (t, p)
  | red_seq (p p' t t' q) : red__S (t,p) (t',p') → red__S (t,SSeq p q) (t',SSeq p' q)

abbrev red_star__S := clos_refl_trans_n1 red__S

theorem trace_extends_step (p q : Stmt) (s t : trace__S) (h : red__S (s,p) (t,q)) :
    ∃ u, t = s ++ u := by
  suffices ∀ a b, red__S a b → ∃ u, b.1 = a.1 ++ u from this _ _ h
  intro a b k
  induction k with
  | red_seq _ _ _ _ _ _ ih => exact ih
  | red_skip => exact ⟨[],by simp⟩
  | _ => exact ⟨_,rfl⟩

theorem trace_extends (p q : Stmt) (s t : trace__S) (h : red_star__S (s,p) (t,q)) :
    ∃ u, t = s ++ u := by
  suffices ∀ b, red_star__S (s,p) b → ∃ u, b.1 = s ++ u from this _ h
  intro b k
  induction k with
  | refl => exact ⟨[], by simp⟩
  | @tail y z e _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨w, hw⟩ := trace_extends_step y.2 z.2 y.1 z.1 e
    exact ⟨u ++ w, by rw [hw, hu, List.append_assoc]⟩

theorem trace_extends_cons (p q : Stmt) (x : trace_step) (s t : trace__S)
    (h : red_star__S (x::s,p) (t,q)) : ∃ u, t = x::u := by
  obtain ⟨u,rfl⟩ := trace_extends _ _ _ _ h
  exact ⟨_,rfl⟩

theorem trans_append (p q r : Stmt) (s t : trace__S) (h : red_star__S ([],p) (s,q))
    (k : red_star__S (s,q) (t,r)) : ∃ u, red_star__S ([],p) (s++u,r) ∧ t = s++u := by
  obtain ⟨u,rfl⟩ := trace_extends _ _ _ _ k
  exact ⟨u,clos_rtn1_trans h k,rfl⟩

def canonical (p : Stmt) (t : trace__S) := red_star__S ([],p) (t,SSkip)

theorem empty_to_empty (p q : Stmt) (s : trace__S) (h : red_star__S (s,p) ([],q)) : s = [] := by
  obtain ⟨u,hu⟩ := trace_extends _ _ _ _ h
  exact (List.append_eq_nil_iff.mp hu.symm).1

theorem empty_to_empty_step (p q : Stmt) (s : trace__S) (h : red__S (s,p) ([],q)) : s = [] :=
  empty_to_empty p q s (.tail h .refl)

theorem skip_terminates (t : trace__S) (y : trace__S × Stmt) : ¬ red__S (t,SSkip) y :=
  fun h => nomatch h

theorem skip_non_productive (p : Stmt) (s t : trace__S) (h : red_star__S (s,SSkip) (t,p)) :
    t = s ∧ p = SSkip := by
  cases clos_rtn1_rt1n h with
  | refl => exact ⟨rfl,rfl⟩
  | head e _ => exact (skip_terminates _ _ e).elim

theorem prefix_step (s t : trace__S) (p q : Stmt) (h : red__S (s,p) (t,q)) (u : trace__S) :
    red__S (u++s,p) (u++t,q) := by
  suffices ∀ a b, red__S a b → red__S (u++a.1,a.2) (u++b.1,b.2) from this _ _ h
  intro a b e
  induction e <;> simp only [← List.append_assoc] <;> constructor <;> assumption

theorem prefix_star (s t : trace__S) (p q : Stmt) (h : red_star__S (s,p) (t,q)) (u : trace__S) :
    red_star__S (u++s,p) (u++t,q) := by
  suffices ∀ b, red_star__S (s,p) b → red_star__S (u++s,p) (u++b.1,b.2) from this _ h
  intro b e
  induction e with
  | refl => exact .refl
  | tail k _ ih => exact .tail (prefix_step _ _ _ _ k u) ih

theorem canonical_extends (p : Stmt) (s t : trace__S) (h : canonical p t) :
    red_star__S (s,p) (s++t,SSkip) := by simpa using prefix_star [] t p SSkip h s

theorem sequence_star (p p' : Stmt) (t t' : trace__S) (q : Stmt)
    (h : red_star__S (t,p) (t',p')) : red_star__S (t,SSeq p q) (t',SSeq p' q) := by
  suffices ∀ b, red_star__S (t,p) b → red_star__S (t,SSeq p q) (b.1,SSeq b.2 q) from this _ h
  intro b e
  induction e with
  | refl => exact .refl
  | tail k _ ih => exact .tail (.red_seq _ _ _ _ _ k) ih

theorem prefix_irrelevant_step (x : trace_step) (t t' : trace__S) (p p' : Stmt)
    (h : red__S (x::t,p) (x::t',p')) : red__S (t,p) (t',p') := by
  suffices ∀ a b, red__S a b → a.1 ≠ [] → red__S (a.1.tail,a.2) (b.1.tail,b.2) from
    this _ _ h (by simp)
  intro a b k
  induction k with
  | red_seq _ _ _ _ _ _ ih => exact fun hn => .red_seq _ _ _ _ _ (ih hn)
  | red_skip => exact fun _ => .red_skip _ _
  | _ =>
    intro hn
    rename_i s
    simp only at hn ⊢
    rw [List.tail_append_of_ne_nil hn]
    constructor

theorem prefix_irrelevant_cons (x : trace_step) (t t' : trace__S) (p p' : Stmt)
    (h : red_star__S (x::t,p) (x::t',p')) : red_star__S (t,p) (t',p') := by
  suffices ∀ b, red_star__S (x::t,p) b → red_star__S (t,p) (b.1.tail,b.2) from this _ h
  intro b e
  induction e with
  | refl => exact .refl
  | @tail a b k prev ih =>
    obtain ⟨u,hu⟩ := trace_extends_cons p a.2 x t a.1 prev
    obtain ⟨w,hw⟩ := trace_extends_cons p b.2 x t b.1 (.tail k prev)
    apply clos_refl_trans_n1.tail _ ih
    have g : red__S (a.1,a.2) (b.1,b.2) := k
    rw [hu,hw] at g ⊢
    exact prefix_irrelevant_step _ _ _ _ _ g

theorem prefix_irrelevant (s t t' : trace__S) (p p' : Stmt)
    (h : red_star__S (s++t,p) (s++t',p')) : red_star__S (t,p) (t',p') := by
  induction s with
  | nil => exact h
  | cons x s ih => exact ih (prefix_irrelevant_cons x _ _ _ _ h)

theorem canonical_skip (t : trace__S) : canonical SSkip t ↔ t = [] :=
  ⟨fun h => (skip_non_productive _ _ _ h).1, by rintro rfl; exact .refl⟩

theorem canonical_asgn (t : trace__S) (x : string) (e : Aexpr) :
    canonical (SAsgn x e) t ↔ t = [Asgn x e] := by
  constructor
  · intro h
    cases clos_rtn1_rt1n h with
    | head k l =>
      cases k
      exact (skip_non_productive _ _ _ (clos_rt1n_rtn1 l)).1
  · rintro rfl
    exact .tail (.red_asgn [] x e) .refl

theorem canonical_if (b : Bexpr) (p q : Stmt) (t : trace__S) :
    canonical (SIf b p q) t ↔ ∃ u,
      (t = [Cond b] ++ u ∧ canonical p u) ∨
      (t = [Cond (.BNot b)] ++ u ∧ canonical q u) := by
  constructor
  · intro h
    cases clos_rtn1_rt1n h with
    | head e l =>
      have k := clos_rt1n_rtn1 l
      cases e with
      | red_cond_true =>
        obtain ⟨u,rfl⟩ := trace_extends _ _ _ _ k
        exact ⟨u,.inl ⟨rfl,prefix_irrelevant_cons _ [] _ _ _ k⟩⟩
      | red_cond_false =>
        obtain ⟨u,rfl⟩ := trace_extends _ _ _ _ k
        exact ⟨u,.inr ⟨rfl,prefix_irrelevant_cons _ [] _ _ _ k⟩⟩
  · rintro ⟨u,⟨rfl,h⟩|⟨rfl,h⟩⟩
    · exact clos_rtn1_trans (.tail (.red_cond_true [] b p q) .refl) (canonical_extends p _ _ h)
    · exact clos_rtn1_trans (.tail (.red_cond_false [] b p q) .refl) (canonical_extends q _ _ h)

theorem canonical_while (b : Bexpr) (p : Stmt) (t : trace__S) :
    canonical (SWhile b p) t ↔ ∃ u,
      (t = [Cond b] ++ u ∧ canonical (SSeq p (SWhile b p)) u) ∨
      t = [Cond (.BNot b)] := by
  constructor
  · intro h
    cases clos_rtn1_rt1n h with
    | head e l =>
      have k := clos_rt1n_rtn1 l
      cases e with
      | red_loop_true =>
        obtain ⟨u,rfl⟩ := trace_extends _ _ _ _ k
        exact ⟨u,.inl ⟨rfl,prefix_irrelevant_cons _ [] _ _ _ k⟩⟩
      | red_loop_false => exact ⟨[],.inr (skip_non_productive _ _ _ k).1⟩
  · rintro ⟨u,⟨rfl,h⟩|rfl⟩
    · exact clos_rtn1_trans (.tail (.red_loop_true [] b p) .refl) (canonical_extends _ _ _ h)
    · exact .tail (.red_loop_false [] b p) .refl

theorem concat_sequence (p q : Stmt) (s t : trace__S) (i : canonical p s) (j : canonical q t) :
    canonical (SSeq p q) (s ++ t) :=
  clos_rtn1_trans (.tail (.red_skip s q) (sequence_star p SSkip [] s q i)) (canonical_extends q s t j)

theorem sequence_splits_step (p p' q : Stmt) (s t u : trace__S)
    (_e : red__S (s,SSeq p q) (t,SSeq p' q)) (k : red_star__S (t,SSeq p' q) (u,SSkip)) :
    ∃ w, u = t ++ w ∧ red_star__S ([],SSeq p' q) (w,SSkip) := by
  obtain ⟨w,rfl⟩ := trace_extends _ _ _ _ k
  exact ⟨w,rfl,prefix_irrelevant t [] w _ _ (by simpa using k)⟩

theorem sequence_splits (p q : Stmt) (t s : trace__S)
    (k : red_star__S (s,SSeq p q) (t,SSkip)) :
    ∃ u, red_star__S (s,p) (u,SSkip) ∧ red_star__S (u,q) (t,SSkip) := by
  suffices ∀ a b, clos_refl_trans_1n red__S a b → ∀ p s, a = (s,SSeq p q) → b = (t,SSkip) →
      ∃ u, red_star__S (s,p) (u,SSkip) ∧ red_star__S (u,q) (t,SSkip) from
    this _ _ (clos_rtn1_rt1n k) p s rfl rfl
  intro a b h
  induction h with
  | refl => rintro p s rfl e; cases e
  | head e l ih =>
    rintro p s rfl rfl
    cases e with
    | red_skip => exact ⟨s,.refl,clos_rt1n_rtn1 l⟩
    | red_seq _ p' _ t' _ step =>
      obtain ⟨u,i,j⟩ := ih p' t' rfl rfl
      exact ⟨u,clos_rtn1_trans (.tail step .refl) i,j⟩

theorem sequence_concat (u : trace__S) (p q : Stmt) (h : canonical (SSeq p q) u) :
    ∃ s t, u = s ++ t ∧ canonical p s ∧ canonical q t := by
  obtain ⟨s,i,j⟩ := sequence_splits p q u [] h
  obtain ⟨t,rfl⟩ := trace_extends _ _ _ _ j
  exact ⟨s,t,rfl,i,prefix_irrelevant s [] t _ _ (by simpa using j)⟩

theorem canonical_loop_end (b : Bexpr) (p : Stmt) (t : trace__S) (h : canonical (SWhile b p) t) :
    ∃ s, t = s ++ [Cond (.BNot b)] := by
  obtain ⟨u,⟨rfl,i⟩|rfl⟩ := (canonical_while b p t).mp h
  · obtain ⟨s,w,rfl,_,j⟩ := sequence_concat _ _ _ i
    obtain ⟨r,rfl⟩ := canonical_loop_end b p w j
    exact ⟨[Cond b] ++ s ++ r,by simp⟩
  · exact ⟨[],rfl⟩
termination_by t.length
decreasing_by subst_vars; simp; exact Nat.le_add_left _ _

abbrev indexed (A : Type) := Nat → A

def build_loop_trace (b : Bexpr) : Nat → indexed trace__S → trace__S
  | 0, _ => []
  | n+1, ts => [Cond b] ++ ts n ++ build_loop_trace b n ts

theorem build_loop_ts_extentionally_eq (b : Bexpr) (m : Nat) (ts us : indexed trace__S)
    (h : ∀ n, n < m → ts n = us n) : build_loop_trace b m ts = build_loop_trace b m us := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [build_loop_trace, build_loop_trace,h m (Nat.lt_succ_self m),
        ih (fun n hn => h n (Nat.lt_succ_of_lt hn))]

theorem lt_not_eqb (n m : Nat) (h : n < m) : (n == m) = false := by
  cases e : (n == m) with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_lt h (Nat.eq_of_beq_eq_true e))

theorem canonical_loop (b : Bexpr) (p : Stmt) (t : trace__S) (h : canonical (SWhile b p) t) :
    ∃ m ts, t = build_loop_trace b m ts ++ [Cond (.BNot b)] ∧ ∀ i, i < m → canonical p (ts i) := by
  obtain ⟨u,⟨rfl,i⟩|rfl⟩ := (canonical_while b p t).mp h
  · obtain ⟨s,w,rfl,k,j⟩ := sequence_concat _ _ _ i
    obtain ⟨m,ts,e,all⟩ := canonical_loop b p w j
    let us := fun i => if i = m then s else ts i
    have he := build_loop_ts_extentionally_eq b m us ts (by
      intro n hn; simp [us,Nat.ne_of_lt hn])
    refine ⟨m+1,us,?_,?_⟩
    · rw [build_loop_trace,he,e]; simp [us]
    · intro n hn
      by_cases eq : n = m
      · simpa [us,eq] using k
      · simpa [us,eq] using all n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hn) eq)
  · exact ⟨0,fun _ => [],rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
termination_by t.length
decreasing_by subst_vars; simp; exact Nat.le_add_left _ _

theorem loop_canonical (b : Bexpr) (p : Stmt) (m : Nat) (ts : indexed trace__S)
    (h : ∀ i, i < m → canonical p (ts i)) :
    canonical (SWhile b p) (build_loop_trace b m ts ++ [Cond (.BNot b)]) := by
  induction m with
  | zero => exact (canonical_while _ _ _).mpr ⟨[],.inr rfl⟩
  | succ m ih =>
    have k := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    apply (canonical_while _ _ _).mpr
    exact ⟨_,.inl ⟨by simp [build_loop_trace],
      concat_sequence _ _ _ _ (h m (Nat.lt_succ_self m)) k⟩⟩

end ICTAC
