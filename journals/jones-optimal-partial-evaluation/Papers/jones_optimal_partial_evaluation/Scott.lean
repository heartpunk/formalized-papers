module

public import Papers.jones_optimal_partial_evaluation.Bridge

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Affine.Scott
open Mode A

/-- The repeated partner in the call-by-value fixed-point operator. -/
@[expose] def partner (f : A) :=
  lam many (app f (lam one (app (app (var many 1) (var many 1)) (var one 0))))

/-- Figure 12. The parameter sits one binder outside each partner. -/
@[expose] def fixpoint :=
  lam many (app (partner (var many 1)) (partner (var many 1)))

/-- Abstraction branch. The inner identity-like redex keeps x unlimited. -/
@[expose] def absCase (r : A) :=
  lam many (lam many (app r (app (var many 1) (app (lam one (var many 1)) (var many 0)))))

/-- Application branch using two recursive calls. -/
@[expose] def appCase (r : A) :=
  lam many (lam one (app (app r (var many 1)) (app r (var one 0))))

/-- The body passed to the fixed-point operator in Figure 12. -/
@[expose] def body := lam many (lam one
  (app (app (app (var one 0) ident) (absCase (var many 3))) (appCase (var many 3))))

/-- Mogensen–Scott self-interpreter. -/
@[expose] def msint := app fixpoint body

/-- The unrolled fixed point of the interpreter body. -/
@[expose] def fixU := app (partner body) (partner body)

/-- Recursive call suspended under an affine binder. -/
@[expose] def recCall := lam one (app fixU (var one 0))

/-- C.5. -/
theorem fix_wf : WF [] none fixpoint := by
  have h : WF [0] none (partner (var many 1)) :=
    .unlimited (.apply (.left _) (.ordinary (by simp))
      (.linear (.apply (.right _) (.apply (.left none) (.ordinary (by simp))
        (.ordinary (by simp))) .affine)))
  exact .unlimited (.apply (.left _) h h)

/-- C.6. -/
theorem unfold_msint : SSR msint fixU := .value _ _ _

/-- C.7. -/
theorem unfold_fix : SSR fixU (app body recCall) := .value _ _ _

theorem maximal : annotate (erase msint) = msint := rfl

/-- Three handler abstractions with arbitrary modes. -/
@[expose] def pack (l m n : Mode) (b : A) := lam l (lam m (lam n b))

/-- Move an embedded tree under all three handlers. -/
@[expose] def embed (a : A) := lift 2 (lift 1 (lift 0 a))

/-- The handler application in the proof of C.8. -/
@[expose] def dispatch (q : A) := app (app (app q ident) (absCase recCall)) (appCase recCall)

private theorem dispatch_step (q : A) : Red (app fixU q) (dispatch q) :=
  .cons (.left unfold_fix) (.cons (.left (.value _ _ _)) (.cons (.affine _ _) (.refl _)))

private theorem valStep (m : Mode) (b : A) (l : Mode) (a : A) :
    SSR (app (lam m b) (lam l a)) (plug 0 (lam l a) b) := by
  cases m with
  | many => exact .value _ _ _
  | one => exact .affine _ _

private theorem dispatch_pack (l m n : Mode) (b : A) :
    Red (app fixU (pack l m n b))
      (plug 0 (appCase recCall) (plug 1 (absCase recCall) (plug 2 ident b))) := by
  apply (dispatch_step _).trans
  refine .cons (.left (.left (valStep _ _ _ _))) ?_
  refine .cons (.left (valStep _ _ _ _)) ?_
  exact .oneStep (valStep _ _ _ _)

private theorem abstract_step (m : Mode) (q : A) :
    Red (app (absCase recCall) (lam m q))
      (lam many (app fixU (plug 0 (var many 0) (lift 1 q)))) := by
  refine .cons (.value _ _ _) ?_
  change Red (lam many (app recCall (app (lift 0 (lam m q))
    (app (lam one (var many 1)) (var many 0))))) _
  apply Red.map _ (lam many) SSR.under
  refine .cons (.right (.right (.affine _ _))) ?_
  have beta : SSR (app (lift 0 (lam m q)) (var many 0)) (plug 0 (var many 0) (lift 1 q)) := by
    cases m with
    | many => exact .variableArg _ _
    | one => exact .affine _ _
  refine .cons (.right beta) ?_
  refine .cons (.affine _ _) ?_
  change Red (app fixU (plug 0 (var many 0) (lift 1 q))) _
  exact .refl _

private theorem undo (e : Term) (k : Nat) :
    subst k (.var k) (shift (k+1) e) = e := by
  induction e generalizing k with
  | var i =>
    simp only [shift, subst]
    repeat' first | rfl | omega | split | (congr 1 <;> omega)
  | lam _ ih => exact congrArg Term.lam (ih (k+1))
  | app _ _ ih jh => simp [shift, subst, ih, jh]

/-- Shift an embedded term under all three binders. -/
@[expose] def embedT (a : Term) := shift 2 (shift 1 (shift 0 a))

/-- The recursive quotation in Figure 12. -/
@[expose] def rep : Term → Term
  | .var i => .lam (.lam (.lam (.app (.var 2) (.var (i+3)))))
  | .lam b => .lam (.lam (.lam (.app (.var 1) (embedT (.lam (rep b))))))
  | .app f x => .lam (.lam (.lam (.app (.app (.var 0) (embedT (rep f))) (embedT (rep x)))))

private theorem cancelT (a x : Term) (i : Nat) : subst i x (shift i a) = a := by
  induction a generalizing i x with
  | var =>
    simp only [shift, subst]
    repeat' first | rfl | omega | split | (congr 1 <;> omega)
  | app _ _ ih jh => simp only [shift, subst, ih, jh]
  | lam _ ih => simp only [shift, subst, ih]

private def inst (b : A) :=
  plug 0 (appCase recCall) (plug 1 (absCase recCall) (plug 2 ident b))

private theorem inst_embed {q : A} {e : Term} (h : erase q = embedT e) :
    erase (inst q) = e := by
  simp only [inst, erase_plug, h, embedT, cancelT]

private theorem unpack {q : A} {e : Term} (h : erase q = .lam (.lam (.lam e))) :
    ∃ b, erase b = e ∧ Red (app fixU q) (inst b) := by
  cases q with
  | var | app => contradiction
  | lam l q => cases q with
    | var | app => simp [erase] at h
    | lam m q => cases q with
      | var | app => simp [erase] at h
      | lam n b =>
        simp only [erase, Term.lam.injEq] at h
        exact ⟨_, h, dispatch_pack l m n b⟩

private theorem isApp {q : A} {e f} (h : erase q = .app e f) :
    ∃ a b, q = app a b ∧ erase a = e ∧ erase b = f := by
  cases q <;> simp [erase] at h
  exact ⟨_, _, rfl, h⟩

private theorem isLam {q : A} {e} (h : erase q = .lam e) :
    ∃ m b, q = lam m b ∧ erase b = e := by
  cases q <;> simp [erase] at h
  exact ⟨_, _, rfl, h⟩

private theorem isVar {q : A} {i} (h : erase q = .var i) :
    ∃ m, q = var m i := by
  cases q <;> simp [erase] at h
  subst_vars
  exact ⟨_, rfl⟩

private theorem encoded_value {q : A} {e} (h : erase q = rep e) :
    ∃ m b, q = lam m b := by
  cases e <;> rw [rep] at h <;> obtain ⟨_, _, eq, _⟩ := isLam h <;> exact ⟨_, _, eq⟩

private theorem application (m : Mode) (f x : A) :
    Red (app (app (appCase recCall) (lam m f)) x)
      (app (app fixU (lam m f)) (app fixU x)) := by
  refine .cons (.left (.value _ _ _)) ?_
  refine .cons (.affine _ _) ?_
  change Red (app (app recCall (plug 0 x (lift 0 (lam m f)))) (app recCall x)) _
  rw [cancel]
  exact .both (.oneStep (.affine _ _)) (.oneStep (.affine _ _))

/-- C.8 with arbitrary input annotations and erasure of the output. -/
theorem decode_rep (e : Term) (q : A) (h : erase q = rep e) :
    ∃ t, Red (app fixU q) t ∧ erase t = e := by
  induction e generalizing q with
  | var i =>
    rw [rep] at h
    obtain ⟨_, eq, steps⟩ := unpack h
    obtain ⟨_, _, rfl, u, v⟩ := isApp eq
    obtain ⟨l, rfl⟩ := isVar u
    obtain ⟨m, rfl⟩ := isVar v
    have e : inst (app (var l 2) (var m (i+3))) = app ident (var m i) := by
      change app ident (inst (var m (i+3))) = _
      simp only [inst, plug]
      repeat' first | rfl | omega | split | simp only [plug] | (congr 1 <;> omega)
    rw [e] at steps
    exact ⟨var m i, steps.trans (.oneStep (.affine _ _)), rfl⟩
  | lam b ih =>
    rw [rep] at h
    obtain ⟨_, eq, steps⟩ := unpack h
    obtain ⟨_, a, rfl, u, v⟩ := isApp eq
    obtain ⟨l, rfl⟩ := isVar u
    change Red _ (app (absCase recCall) (inst a)) at steps
    obtain ⟨m, t, et, ht⟩ := isLam (inst_embed v)
    rw [et] at steps
    have ep : erase (plug 0 (var many 0) (lift 1 t)) = rep b := by
      rw [erase_plug, erase_lift, ht]
      exact undo _ _
    obtain ⟨z, r, ez⟩ := ih _ ep
    exact ⟨lam many z, (steps.trans (abstract_step _ _)).trans
      (r.map (lam many) SSR.under), congrArg Term.lam ez⟩
  | app f x ih jh =>
    rw [rep] at h
    obtain ⟨_, eq, steps⟩ := unpack h
    obtain ⟨_, b, rfl, u, v⟩ := isApp eq
    obtain ⟨_, a, rfl, s, t⟩ := isApp u
    obtain ⟨l, rfl⟩ := isVar s
    change Red _ (app (app (appCase recCall) (inst a)) (inst b)) at steps
    obtain ⟨z, r, ez⟩ := ih _ (inst_embed t)
    obtain ⟨w, k, ew⟩ := jh _ (inst_embed v)
    obtain ⟨m, body, eb⟩ := encoded_value (inst_embed t)
    rw [eb] at r steps
    refine ⟨app z w, (steps.trans (application _ _ _)).trans (r.both k), ?_⟩
    simp [erase, ez, ew]

/-- Lemma 5.5, including open terms and the actual maximal annotation pass. -/
theorem strong (e : Term) : Specializes (.app (erase msint) (rep e)) e := by
  obtain ⟨t, r, et⟩ := decode_rep e _ (erase_annotate _)
  have h : annotate (.app (erase msint) (rep e)) = app msint (annotate (rep e)) := rfl
  exact ⟨t, h.symm ▸ Red.cons (SSR.left unfold_msint) r, et⟩

/-- Embed an unannotated source using unlimited binders and variables, as on page 43. -/
@[expose] def plain : Term → A
  | .var i => var many i
  | .lam b => lam many (plain b)
  | .app f x => app (plain f) (plain x)

theorem erase_plain (e : Term) : erase (plain e) = e := by
  induction e <;> simp_all [erase, plain]

private theorem plain_shift (e : Term) (k : Nat) : plain (shift k e) = lift k (plain e) := by
  induction e generalizing k <;> simp_all [plain, shift, lift]

private theorem plain_subst (e x : Term) (k : Nat) :
    plain (subst k x e) = plug k (plain x) (plain e) := by
  induction e generalizing x k with
  | var => simp only [subst, plain, plug]; split <;> try split
           all_goals rfl
  | lam _ ih => simp [subst, plain, plug, ih, plain_shift]
  | app _ _ ih jh => simp [subst, plain, plug, ih, jh]

private theorem raw_embed (e : Term) : inst (plain (embedT e)) = plain e := by
  simp only [inst, embedT, plain_shift, cancel]

/-- C.8 with every annotation on the argument left unlimited as in its proof. -/
theorem plain_decode (e : Term) : Red (app fixU (plain (rep e))) (plain e) := by
  induction e with
  | var i =>
    apply (dispatch_pack _ _ _ _).trans
    change Red (app ident (inst (plain (embedT (.var i))))) _
    rw [raw_embed]
    exact .oneStep (.affine _ _)
  | lam b ih =>
    apply (dispatch_pack _ _ _ _).trans
    change Red (app (absCase recCall) (inst (plain (embedT (.lam (rep b)))))) _
    rw [raw_embed, plain]
    apply (abstract_step _ _).trans
    have eq : plug 0 (var many 0) (lift 1 (plain (rep b))) = plain (rep b) := by
      rw [← plain_shift]
      exact (plain_subst _ (.var 0) _).symm.trans (congrArg plain (undo _ _))
    rw [eq]
    exact ih.map (lam many) SSR.under
  | app f x ih jh =>
    apply (dispatch_pack _ _ _ _).trans
    change Red (app (app (appCase recCall) (inst (plain (embedT (rep f)))))
      (inst (plain (embedT (rep x))))) _
    rw [raw_embed, raw_embed]
    obtain ⟨m, b, eq⟩ := encoded_value (e := f) (erase_plain (rep f))
    rw [eq] at ih ⊢
    exact (application _ _ _).trans (ih.both jh)

end Affine.Scott
end Papers.jones_optimal_partial_evaluation
