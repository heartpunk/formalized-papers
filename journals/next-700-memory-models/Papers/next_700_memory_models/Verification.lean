module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Symbolic

public section

namespace Papers.next_700_memory_models

variable {M H : Type} {D : Model M H} {γ : Impl} {Γ : Context}

/-- Every program variable needed to evaluate an expression has a binding. -/
@[expose] def Covered (s : Store Expr) (e : Expr) : Prop :=
  ∀ x ∈ e.vars, ∃ v, s.lookup x = some v

/-- Symbolic evaluation of a covered expression commutes with interpretation. -/
theorem eval_sub {θ : Env} {s : Store Val} {t : Store Expr}
    (e : Expr) (cov : Covered t e) (h : Realizes θ s t) :
    (e.sub t).eval θ = e.eval (lookup s) := by
  induction e with
  | fail | lit => rfl
  | var x =>
    obtain ⟨e, he⟩ := cov x (by simp [Expr.vars])
    obtain ⟨v, hv, hs⟩ := h x e he
    simp [Expr.eval, Expr.sub, lookup, he, hv, hs]
  | unary _ _ ih => simp only [Expr.eval, Expr.sub, ih cov]
  | binary _ _ _ ih₁ ih₂ =>
    simp only [Expr.eval, Expr.sub]
    rw [ih₁ (fun x hx => cov x (List.mem_append_left _ hx)),
      ih₂ (fun x hx => cov x (List.mem_append_right _ hx))]

/-- Literal initialization of an entry store, one instance of the symbolic entry
for each actual argument valuation. -/
@[expose] def quoteStore (s : Store Val) : Store Expr :=
  s.map fun p => (p.1, .lit p.2)

/-- The entry valuation is a model of the literal initialization. -/
theorem quote_realizes (θ : Env) (s : Store Val) : Realizes θ s (quoteStore s) := by
  intro x e h
  induction s with
  | nil => cases h
  | cons b s ih =>
    simp only [quoteStore, List.map_cons, List.lookup] at h ⊢
    cases hx : x == b.1 with
    | false => rw [hx] at h; exact ih h
    | true =>
      rw [hx] at h
      cases h
      exact ⟨b.2, rfl, rfl⟩

/-- A postcondition plan and the symbolic variables it shares with the precondition. -/
structure PostPlan where
  /-- Postcondition plan instantiated at the symbolic return value. -/
  query : List Expr → Answer → Expr → Plan
  /-- Logical variables shared with the precondition. -/
  vars : List Expr → Answer → List String

/-- Side conditions for a successful SL specification. The matching plan recovers the
postcondition syntactically. The free variables and the return value determine its
interpretation. These are substitution requirements independent of program execution. -/
@[expose] def WellScoped (D : Model M H) (S : Spec) (Q : PostPlan) : Prop :=
  ∀ i z,
    (∀ e o t o' u a, Consume D .ox (Q.query i z e) o t true o' u a →
      (Q.query i z e).inst a = S.post i z .ok e) ∧
    (∀ θ θ' (e e' : Expr) x, Agree (Q.vars i z) θ θ' → e'.eval θ' = e.eval θ →
      (Holds D θ' (S.post i z .ok e') x ↔ Holds D θ (S.post i z .ok e) x))

/-- An empty frame really denotes the PCM unit. -/
theorem empty_frame {θ : Env} {s : Store Val} {x : M} {t : Sym H}
    (m : Models D θ s x t) (h : t.mem = D.empty) (p : t.preds = []) :
    x = D.emp := by
  obtain ⟨a, b, j, ha, hb⟩ := m.2.2
  rw [h, D.modelsEmpty] at ha
  rw [p, Bag] at hb
  subst a b
  exact D.unique j (D.unit _)

/-- §5.6, Appendix C.8. Verify a non-recursive successful specification by
producing the precondition, running the body, checking return evaluation,
then consuming the postcondition with no resources left. Quantification over
argument instantiations expresses the verification conditions relationally. -/
@[expose] def VerifyOXAt (r : Reading) (D : Model M H) (Γ : Context) (f : FunctionDef)
    (S : Spec) (Q : PostPlan) (o : Oracle) : Prop :=
  S.mode = .ox ∧ S.arity = f.params.length ∧
  ∀ (i : List Expr) z vs, i.length = S.arity → (∃ θ, vals θ i = some vs) →
    Producible ((S.pre i).inst z) ∧
    ∀ t, Produce D ((S.pre i).inst z) ⟨quoteStore (f.enter vs), D.empty, [], []⟩ t →
      (∀ v ∈ Q.vars i z, v ∈ support D t) ∧
      ∀ k o' u, Steps r D Γ .ox o t f.body k o' u → SAT D u →
        k = .ok ∧ Covered u.store f.result ∧
        Implies D u [defined [f.result.sub u.store]] ∧
        SafeConsume D .ox (Q.query i z (f.result.sub u.store)) o' u ∧
        ∀ o'' w a, Consume D .ox (Q.query i z (f.result.sub u.store)) o' u true o'' w a →
          SAT D w → w.mem = D.empty ∧ w.preds = []


/-- Specialization to the published rules. -/
abbrev VerifyOX (D : Model M H) := VerifyOXAt .printed D

theorem vals_len {θ : Env} {es vs} (ev : vals θ es = some vs) : vs.length = es.length := by
  induction es generalizing vs with
  | nil => cases ev; rfl
  | cons e es ih =>
    cases a : e.eval θ <;> cases b : es.mapM (Expr.eval θ) <;>
      simp [vals, List.mapM_cons, a, b] at ev
    subst vs
    simp [ih b]

/-- The body obligation is needed only at entries actually produced by this precondition. -/
theorem verify_body {r : Reading} {f : FunctionDef} {S : Spec} {Q : PostPlan} {o : Oracle}
    (prod : ProduceResOX D) (cons : ConsumeResOX D)
    (body : ∀ {vs : List Val} {t θ a k q b pre}, vs.length = f.params.length →
      Produce D pre ⟨quoteStore (f.enter vs), D.empty, [], []⟩ t →
      Run r D γ (f.enter vs) a f.body k q b → Models D θ (f.enter vs) a t →
      (∀ l p u, Steps r D Γ .ox o t f.body l p u → SAT D u → Allowed l u) →
      ∃ p u η, Steps r D Γ .ox o t f.body k p u ∧ Agree (support D t) θ η ∧
        Models D η q b u)
    (scope : WellScoped D S Q) (check : VerifyOXAt r D Γ f S Q o) :
    ValidSpecAt r D γ f S := by
  obtain ⟨mode, len, verify⟩ := check
  refine ⟨len, ?_⟩
  intro θ i z vs size values
  refine ⟨?_, fun bad => (bad mode).elim⟩
  intro _ a k q b pre run
  obtain ⟨pa, branches⟩ := verify i z vs size ⟨θ, values⟩
  have start : Models D θ (f.enter vs) D.emp ⟨quoteStore (f.enter vs), D.empty, [], []⟩ :=
    ⟨quote_realizes _ _, by simp [SatPC], _, _, D.unit _, (D.modelsEmpty _ _).mpr rfl, rfl⟩
  obtain ⟨t, made, ht⟩ := produce_ox prod pa pre start (D.comm (D.unit _))
  obtain ⟨vars, casesAt⟩ := branches t made
  obtain ⟨o', u, θ', exec, agree, hu⟩ := body
    ((vals_len values).trans (size.trans len)) made run ht (by
    intro l O U ex sat
    rw [(casesAt l O U ex sat).1]
    simp [Allowed])
  obtain ⟨rfl, cov, guard, safe, empty⟩ := casesAt k o' u exec hu.sat
  obtain ⟨vs', hv⟩ := defined_iff.mp (satPC_one.mp (guard _ _ _ hu))
  rw [vals, List.mapM_cons, eval_sub _ cov hu.1] at hv
  cases ret : f.result.eval (lookup q) with
  | none => simp [ret] at hv
  | some v =>
    refine ⟨Or.inl rfl, v, rfl, ?_⟩
    intro e he
    obtain ⟨o'', w, ans, x, y, read, j, hx, hw⟩ :=
      consume_ox cons (by decide) safe hu
    obtain ⟨mem, pred⟩ := empty o'' w ans read hw.sat
    have ey := empty_frame hw mem pred
    subst y
    have bx := D.unique j (D.comm (D.unit _))
    subst b
    rw [(scope i z).1 _ _ _ _ _ _ read] at hx
    exact ((scope i z).2 θ θ' e _ x (fun v hv => agree v (vars v hv))
      ((eval_sub _ cov hu.1).trans (ret.trans he.symm))).mp hx

/-- Conditional OX analysis soundness. The required engine premise is explicit since
the literal rule in §5.3 does not establish it. -/
theorem verify_ox {f : FunctionDef} {S : Spec} {Q : PostPlan} {o : Oracle}
    (prod : ProduceResOX D) (cons : ConsumeResOX D) (ox : EngineOX D γ Γ .ox)
    (scope : WellScoped D S Q) (check : VerifyOX D Γ f S Q o) :
    ValidSpec D γ f S := by
  exact verify_body prod cons (fun _ _ run h safe => ox run h safe) scope check

/-- Extend just the proposed function's entry. -/
@[expose] def Context.insert (Γ : Context) (n : String) (S : Spec) : Context :=
  {Γ with specs := fun r => if r = n then S :: Γ.specs r else Γ.specs r}

/-- A verified specification can be added without using itself during verification. -/
theorem extend_verified {n : String} {f : FunctionDef} {S : Spec} {Q : PostPlan} {o : Oracle}
    (valid : Valid D γ Γ) (fn : γ n = some f)
    (prod : ProduceResOX D) (cons : ConsumeResOX D) (ox : EngineOX D γ Γ .ox)
    (scope : WellScoped D S Q) (certificate : VerifyOX D Γ f S Q o) :
    Valid D γ (Γ.insert n S) := by
  refine ⟨valid.1, ?_, valid.2.2⟩
  intro r T h
  by_cases eq : r = n
  · subst r
    simp [Context.insert] at h
    rcases h with rfl | mem
    · exact ⟨f, fn, verify_ox prod cons ox scope certificate⟩
    · exact valid.2.1 _ _ mem
  · simp [Context.insert, eq] at h
    exact valid.2.1 _ _ h

end Papers.next_700_memory_models
