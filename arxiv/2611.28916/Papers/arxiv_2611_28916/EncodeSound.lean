module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”, arXiv:2611.28916v1
(21 November 2026). https://arxiv.org/abs/2611.28916v1
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation formalizes the mathematical definitions and proofs.
Provided without warranties or author endorsement. See README.md for details.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EncodeArgs
public import Papers.arxiv_2611_28916.EncodeUses
public import Papers.arxiv_2611_28916.EncodeLegal

public section

namespace Papers.arxiv_2611_28916.Enc

variable {D : Decl} {A : Model} {θ : Env} {ρ : Valuation} {T : Ctx}
  {p : Packet} {e : Expr} {t : Ty} {v : V}

/-- The value match and the side-condition match select related branches
under pointwise related assignments, including the fallthrough case. -/
theorem select_exact {d : String} (bs : List Arm)
    (ht : Models D T θ) (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x))
    (hv : HasType D v (.adt d))
    (ih : ∀ b ∈ bs, ∀ {η : Env} {η' : Valuation},
      Chosen θ v (bs.map fun a => (a.1, a.2.1)) η b.2.1 → Models D (branchCtx D T d b.1) η →
      Legal D η → (∀ x, Equiv (η x) (η' x)) → Exact D A η' b.2.2 (eval D η b.2.1)) :
    (chooseArm ρ v ((bs.map arm).map fun b => (b.1, fun η => b.2.out D A η))).read =
      select θ v ((bs.map (fun b => (b.1, b.2.1))).map fun b =>
        (b.1, fun η => eval D η b.2)) := by
  induction bs with
  | nil => simp [select, chooseArm, Out.read]
  | cons b bs tail =>
    simp only [List.map_cons, arm, chooseArm, select]
    rcases pattern_agree he b.1 v with ⟨no, no'⟩ | ⟨η, η', yes, yes', rel⟩
    · rw [no, no']
      exact tail (fun u hu {_ _} hit => ih u (.tail _ hu) (.skip no hit))
    · rw [yes, yes']
      exact (ih b (.head _) (.hit yes) (branch_models ht hv yes) (bind_legal hl hv yes) rel).wrap

/-- The side condition collection for a vector is exactly the dynamic rank check. -/
theorem actuals_checked (xs : List Item)
    (h : ∀ x ∈ xs, Visit D θ (xs.map Prod.fst) x.1 → Exact D A ρ x.2.2 (eval D θ x.1)) :
    (xs.map arg).mapM (fun p => (p.out D A ρ).read) =
      (open Classical in do
        let vs ← (xs.map Prod.fst).mapM (eval D θ)
        if Args D vs (xs.map (·.2.1)) then some vs else none : Option (List V)) := by
  classical
  apply Option.ext
  intro vs
  rw [actuals xs h]
  simp [bind, Option.bind_eq_some_iff]

/-- No declared constructor value has an undeclared constructor name. -/
theorem undeclared {c : String} (hd : Good D) (hl : Legal D θ)
    (hc : D.ctor c = none) : hasCtor (eval D θ e) c = false := by
  cases hv : eval D θ e with
  | none => rfl
  | some u =>
    have typed := native_type (eval_legal hd hl hv)
    cases u with
    | ctor d k vs =>
      cases typed with
      | ctor _ eq _ =>
        have hk : k ≠ c := by intro bad; rw [bad, hc] at eq; contradiction
        simp [hasCtor, hk]
    | _ => rfl

/-- Semantic induction for Theorem 6.3. Both directions are proved together.
The induction hypotheses refer to whole circuits, so a failed guard is still
observable inside a type or constructor test. -/
theorem local_result (hd : Good D) (hm : AgreesOn D A θ e) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : Emits D T e p) :
    Exact D A ρ p (eval D θ e) := by
  classical
  induction h generalizing θ ρ with
  | lit hv =>
    rw [eval, ite_eq_left hv]
    exact ⟨(Out.read_some _ _).mpr ⟨by rw [Packet.out], by rw [Packet.out]⟩,
      fun _ h => by cases h; exact native_type hv⟩
  | @var T x =>
    rw [eval]
    constructor
    · rw [Packet.out]
      have eq := he x
      unfold Equiv at eq
      rw [eq]
      cases θ x <;> simp [embed, Out.read]
    · intro v hv
      rw [Packet.sort]
      cases hT : T x with
      | none => exact hl x v hv
      | some t =>
        obtain ⟨u, hu, hv'⟩ := ht _ _ hT
        rw [hv] at hu
        cases hu
        exact hv'
  | @un T e p op _ _ ih =>
    have hx := ih (hm.restrict .un) ht hl he
    rw [eval]
    constructor
    · rw [Packet.out, Out.read_partial, hx.cast]
      exact (unary_agree op hx.2).1
    · exact (unary_agree op hx.2).2
  | @bin T e f p q op _ _ _ _ ih ik =>
    have hx := ih (hm.restrict .left) ht hl he
    by_cases fails : eval D θ e = none
    · rw [eval, fails]
      constructor
      · rw [Packet.out, Out.read_partial, hx.cast, fails]
        rfl
      · intro v bad
        contradiction
    obtain ⟨_, ok⟩ := Option.ne_none_iff_exists'.mp fails
    have hy := ik (hm.restrict (.right ok)) ht hl he
    rw [eval]
    constructor
    · rw [Packet.out, Out.read_partial, hx.cast, hy.cast]
      exact (binary_agree op hx.2 hy.2).1
    · exact (binary_agree op hx.2 hy.2).2
  | test _ _ ih =>
    rw [eval]
    constructor
    · rw [Packet.out, Out.read_truth, (ih (hm.restrict .test) ht hl he).wrap]
    · intro v eq; cases eq; exact .bool
  | @testBad T e t bad =>
    have failure : isType D (eval D θ e) t = false := by
      simp only [isType, decide_eq_false_iff_not]
      rintro ⟨v, _, hv⟩
      exact bad hv.wf
    rw [eval, failure]
    constructor
    · rw [Packet.out]; exact Out.read_truth false
    · intro v eq; cases eq; exact .bool
  | tester _ _ ih =>
    rw [eval]
    constructor
    · rw [Packet.out, Out.read_truth, (ih (hm.restrict .tester) ht hl he).1]
    · intro v eq; cases eq; exact .bool
  | testerBad hc =>
    rw [eval, undeclared hd hl hc]
    constructor
    · rw [Packet.out]; exact Out.read_truth false
    · intro v eq; cases eq; exact .bool
  | @app T f t xs decl _ _ ih =>
    have hx := actuals_checked xs (fun x h visit =>
      ih x h (hm.restrict (.app decl visit)) ht hl he)
    rw [eval, decl]
    constructor
    · rw [Packet.out, hx]
      simp only [bind, Option.bind_some]
      cases ha : (xs.map Prod.fst).mapM (eval D θ) with
      | none => simp [Out.invoke, Out.read]
      | some vs =>
        by_cases hvs : Args D vs (xs.map (·.2.1))
        · simp [hvs, invoke_agree (t := t) (hm _ _ _ _ decl hvs (.call ha))]
        · simp [hvs, Out.invoke, Out.read]
    · intro v hv
      simp only [bind, Option.bind_some, Option.bind_eq_some_iff] at hv
      obtain ⟨vs, _, hx⟩ := hv
      split at hx
      next h => exact hd.call _ _ _ _ _ decl h hx
      next => contradiction
  | @ctor T c d xs decl _ _ ih =>
    have hx := actuals_checked xs (fun x h visit =>
      ih x h (hm.restrict (.ctor decl visit)) ht hl he)
    rw [eval, decl]
    constructor
    · rw [Packet.out, Out.read_partial, hx]
      simp only [bind, Option.bind_some]
      cases (xs.map Prod.fst).mapM (eval D θ) with
      | none => rfl
      | some vs =>
        by_cases hvs : Args D vs (xs.map (·.2.1)) <;> simp [hvs]
    · intro v hv
      simp only [bind, Option.bind_some, Option.bind_eq_some_iff] at hv
      obtain ⟨vs, _, hx⟩ := hv
      split at hx
      next h =>
        cases hx
        exact .ctor (hd.ctor _ _ _ decl).1 decl h
      next => contradiction
  | list xs _ ih =>
    constructor
    · rw [eval, Packet.out, Out.read_partial, items xs (fun x h visit =>
        ih x h (hm.restrict (.list visit)) ht hl he)]
      cases (xs.map Prod.fst).mapM (eval D θ) <;> rfl
    · intro v hv
      rw [eval] at hv
      simp only [bind, pure, Option.bind_eq_some_iff] at hv
      obtain ⟨vs, hvs, eq⟩ := hv
      cases eq
      exact .list trivial (map_legal (fun _ _ _ hx => eval_legal hd hl hx) hvs)
  | @matchE T e d p bs _ _ _ _ _ _ ih branches =>
    constructor
    · rw [eval, Packet.out, (ih (hm.restrict .scrut) ht hl he).cast]
      cases scr : eval D θ e with
      | none => simp [project, Out.read]
      | some v =>
        by_cases hv : HasType D v (.adt d)
        · rw [project_ok hv]
          simp only [bind, Option.bind_some, ite_eq_left hv]
          exact select_exact bs ht hl he hv fun b m {_ _} hit =>
            branches b m (hm.restrict (.arm scr hv hit))
        · simp [project, hv, Out.read]
    · intro v hv
      exact eval_legal hd hl hv

/-- Agreement for every call discharges the local hypotheses of the induction. -/
theorem exact_result (hd : Good D) (hm : Satisfies D A) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : Emits D T e p) :
    Exact D A ρ p (eval D θ e) :=
  local_result hd hm.localize ht hl he h

/-- Theorem 6.3. Under a model of the background equations, a successful
source result is witnessed on the SMT side, and every representable SMT result
with the guard true must agree with the actual source evaluation. -/
theorem sound (hd : Good D) (hm : Satisfies D A) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : Emits D T e p)
    {r : Option V} (hr : eval D θ e = r) :
    (r ≠ none → Passes D A ρ p ∧ Equiv r (Term.run D A ρ p.body)) ∧
      (∀ r', Passes D A ρ p ∧ Equiv r' (Term.run D A ρ p.body) → r' = r) := by
  have exactRead := (exact_result hd hm ht hl he h).1.trans hr
  simp only [passes_iff, Equiv, Packet.body, Term.run]
  constructor
  · intro defined
    cases r with
    | none => contradiction
    | some v => exact (Out.read_some _ v).mp exactRead
  · rintro (_ | v) ⟨ok, eq⟩
    · have no : (p.out D A ρ).read = none := by simp [Out.read, eq, ok, embed]
      exact no.symm.trans exactRead
    · exact ((Out.read_some _ v).mpr ⟨ok, eq⟩).symm.trans exactRead

/-- The coerced expression is guarded exactly when the source has the requested
value and that value belongs to the requested type. -/
theorem local_requested_iff (hd : Good D) (hm : AgreesOn D A θ e) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : EmitsAs D T e t p) :
    eval D θ e = some v ∧ HasType D v t ↔
      Passes D A ρ p ∧ Term.run D A ρ p.body = .rep v := by
  obtain ⟨q, emit, _, rfl⟩ := h
  rw [passes_iff, Packet.body, Term.run, ← Out.read_some, (local_result hd hm ht hl he emit).cast,
    project_some]

/-- Requested type specialization under global model agreement. -/
theorem requested_iff (hd : Good D) (hm : Satisfies D A) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : EmitsAs D T e t p) :
    eval D θ e = some v ∧ HasType D v t ↔
      Passes D A ρ p ∧ Term.run D A ρ p.body = .rep v :=
  local_requested_iff hd hm.localize ht hl he h

/-- Boolean specialization for the satisfiability query of Theorem 6.6. -/
theorem bool_iff (hd : Good D) (hm : Satisfies D A) (ht : Models D T θ)
    (hl : Legal D θ) (he : ∀ x, Equiv (θ x) (ρ x)) (h : encodeAs D T e .bool = some p) :
    eval D θ e = some (.bool true) ↔
      Passes D A ρ p ∧ Term.run D A ρ p.body = .rep (.bool true) := by
  rw [← requested_iff hd hm ht hl he (of_encode h)]
  exact ⟨fun hx => ⟨hx, .bool⟩, And.left⟩

end Papers.arxiv_2611_28916.Enc
