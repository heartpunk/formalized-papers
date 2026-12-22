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

public import Papers.next_700_memory_models.Concrete
public import Papers.next_700_memory_models.Consumption

public section

namespace Papers.next_700_memory_models

variable {M H : Type}

/-- IProp. 3, OX at the memory-action boundary, with the agreement domain of Appendix C.4. -/
@[expose] def ActionOX (D : Model M H) : Prop :=
  ∀ {θ a n vi k b vu h i}, D.action a n vi k b vu → D.models θ a h →
    vals θ i = some vi →
    (∀ l h' p u, D.symbolic h n i l h' p u → SatPC θ p →
      (∃ vs, vals θ u = some vs) → l ≠ .abort) →
    ∃ h' p u θ', D.symbolic h n i k h' p u ∧ Agree (D.lv h) θ θ' ∧
      SatPC θ' p ∧ D.models θ' b h' ∧ vals θ' u = some vu

/-- IProp. 3, UX at the memory-action boundary. -/
@[expose] def ActionUX (D : Model M H) : Prop :=
  ∀ {θ h n i k h' p u vi b vu}, D.symbolic h n i k h' p u → k ≠ .abort →
    vals θ i = some vi → SatPC θ p → D.models θ b h' → vals θ u = some vu →
    ∃ a, D.models θ a h ∧ D.action a n vi k b vu

/-- A function specification takes its actual parameters by simultaneous substitution.
The postcondition additionally receives the learned substitution, outcome and result. -/
structure Spec where
  /-- Direction in which the specification is valid. -/
  mode : Mode
  /-- Number of formal arguments. -/
  arity : Nat
  /-- Matching plan for the precondition. -/
  pre : List Expr → Plan
  /-- Postcondition parameterized by arguments, substitution and result. -/
  post : List Expr → Answer → Outcome → Expr → Asrt
  /-- Names that must remain distinct from a fresh result variable. -/
  free : List String

/-- A disjunct in a user-defined predicate, with matching plan for folding. -/
structure Clause where
  /-- Matching plan for this disjunct. -/
  plan : List Expr → Plan
  /-- Arguments recovered when folding. -/
  outputs : Answer → List Expr
  /-- Assertion exposed by unfolding. -/
  body : List Expr → List Expr → Asrt

/-- Function and predicate tables for the engine. -/
structure Context where
  /-- Available specifications by function name. -/
  specs : String → List Spec
  /-- Disjuncts by predicate name. -/
  predicates : String → List Clause

/-- The successful and faulting results of executing a function, after hiding locals. -/
@[expose] def FunctionRunAt (r : Reading) (D : Model M H) (γ : Impl) (f : FunctionDef)
    (vs : List Val) (a : M) (k : Outcome) (v : Val) (b : M) : Prop :=
  ∃ q, Run r D γ (f.enter vs) a f.body k q b ∧
    (if k = .ok then f.result.eval (lookup q) else q.lookup "err") = some v


/-- Specialization to the published rules. -/
abbrev FunctionRun (D : Model M H) := FunctionRunAt .printed D

/-- Validity after internalization. Return expressions must be defined on successful
internal executions in the OX direction. UX requires an actual incoming state. -/
@[expose] def ValidSpecAt (r : Reading) (D : Model M H) (γ : Impl) (f : FunctionDef)
    (S : Spec) : Prop :=
  S.arity = f.params.length ∧
  ∀ θ i z vs, i.length = S.arity → vals θ i = some vs →
    (S.mode ≠ .ux → ∀ a k q b, Holds D θ ((S.pre i).inst z) a →
      Run r D γ (f.enter vs) a f.body k q b → (k = .ok ∨ k = .err) ∧
      ∃ v, (if k = .ok then f.result.eval (lookup q) else q.lookup "err") = some v ∧
        ∀ e : Expr, e.eval θ = some v → Holds D θ (S.post i z k e) b) ∧
    (S.mode ≠ .ox → ∀ k b (e : Expr) v, (k = .ok ∨ k = .err) →
      e.eval θ = some v → Holds D θ (S.post i z k e) b →
      ∃ a, Holds D θ ((S.pre i).inst z) a ∧ FunctionRunAt r D γ f vs a k v b)


/-- Specialization to the published rules. -/
abbrev ValidSpec (D : Model M H) := ValidSpecAt .printed D

/-- Context validity, plus the interpretation of the user-defined predicate disjuncts. -/
@[expose] def ValidAt (r : Reading) (D : Model M H) (γ : Impl) (Γ : Context) : Prop :=
  ImplWF γ ∧
  (∀ n S, S ∈ Γ.specs n → ∃ f, γ n = some f ∧ ValidSpecAt r D γ f S) ∧
  (∀ n θ i u vi vu x, vals θ i = some vi → vals θ u = some vu →
    (D.pred n vi vu x ↔ ∃ b ∈ Γ.predicates n, Holds D θ (b.body i u) x)) ∧
  (∀ n b, b ∈ Γ.predicates n → ∀ θ i z x,
    Holds D θ ((b.plan i).inst z) x → Holds D θ (b.body i (b.outputs z)) x)


/-- Specialization to the published rules. -/
abbrev Valid (D : Model M H) := ValidAt .printed D

/-- The producibility part of FunctionSpecificationContext.v:46–54,91–105.
Our posts are already instantiated. The source checks syntax before substitution. -/
@[expose] def PostSyntax (S : Spec) :=
  ∀ i z k e, (k = .ok ∨ k = .err) → Producible (S.post i z k e)

/-- Restore the production condition in addition to semantic validity. -/
@[expose] def Installed (D : Model M H) (γ : Impl) (Γ : Context) :=
  ValidAt .artifact D γ Γ ∧ ∀ n S, S ∈ Γ.specs n → PostSyntax S

/-- The oracle selects an alternative from the finite list. -/
@[expose] def choose {α : Type} (o : Oracle) (xs : List α) : Option α :=
  xs[o 0 % xs.length]?

/-- A specification may be used in its own mode, or in either direction if exact. -/
@[expose] def Applicable (Γ : Context) (m : Mode) (o : Oracle) (n : String)
    (S : Spec) : Prop := choose o (Γ.specs n) = some S ∧ (S.mode = m ∨ S.mode = .ex)

/-- Symbolic evaluation of a vector of argument expressions. -/
@[expose] def args (t : Sym H) (es : List Expr) : List Expr :=
  es.map (Expr.sub t.store)

/-- A Boolean-valued branch guard. -/
@[expose] def isBool (e : Expr) (b : Bool) : Condition :=
  ⟨[e], fun vs => vs = [some (.bool b)]⟩

/-- Failure of vector evaluation. -/
@[expose] def invalidArgs (es : List Expr) : Condition :=
  ⟨es, fun vs => vs.mapM id = none⟩

/-- Defined non-Boolean branch test. -/
@[expose] def wrongType (e : Expr) : Condition :=
  ⟨[e], fun vs => ∃ v, vs = [some v] ∧ ∀ b, v ≠ .bool b⟩

/-- Overwriting a variable retains the evaluation information on the previous value. -/
@[expose] def update (t : Sym H) (x : String) (e : Expr) : Sym H :=
  { t with store := (x, e) :: t.store, pc := defined ((t.store.lookup x).toList) :: t.pc }

/-- A symbolic error updates the special store variable. -/
@[expose] def report (t : Sym H) (e : Expr) : Sym H :=
  {t with store := ("err", e) :: t.store}

/-- Page 373:12, successful action conclusion. -/
@[expose] def successState (t : Sym H) (xs : List String) (i u : List Expr)
    (h : H) (p : Path) : Sym H :=
  ⟨xs.zip u ++ t.store, h, t.preds,
    defined (xs.filterMap (fun x => t.store.lookup x) ++ i ++ u) :: (p ++ t.pc)⟩

/-- Page 373:12, non-ok action conclusion. The vector placed in err is the output. -/
@[expose] def actionError (t : Sym H) (i u : List Expr) (h : H) (p : Path) : Sym H :=
  ⟨("err", pack u) :: t.store, h, t.preds, defined i :: (p ++ t.pc)⟩

/-- Rocq SE_CAction_err guards the overwritten binding. An absent err contributes
no constraint. The published display has no such guard and always reports err. -/
@[expose] def failure (r : Reading) (t : Sym H) (i u : List Expr) (h : H) (p : Path) :=
  actionError t (match r with
    | .printed => i
    | .artifact => (t.store.lookup "err").toList ++ i) u h p

/-- SE_CAction_err_length and SE_CAction_err_eval retain the old err test. -/
@[expose] def diagnostic (r : Reading) (t : Sym H) : Path :=
  match r with
  | .printed => []
  | .artifact => [defined (t.store.lookup "err").toList]

/-- §5 symbolic rules sharing the successful cases across readings. -/
inductive Steps (r : Reading) (D : Model M H) (Γ : Context) (m : Mode) :
    Oracle → Sym H → Cmd → Outcome → Oracle → Sym H → Prop where
  | skip {o t} : Steps r D Γ m o t .skip .ok o t
  | assign {o t x e} :
      Steps r D Γ m o t (.assign x e) .ok o (update t x (e.sub t.store))
  | assignErr {o t x e} : Steps r D Γ m o t (.assign x e) .err o
      (report (check t (invalidArgs [e.sub t.store])) (.lit (.str "ExprEval")))
  | seq {o t c o' t' d k o'' t''} : Steps r D Γ m o t c .ok o' t' →
      Steps r D Γ m o' t' d k o'' t'' → Steps r D Γ m o t (.seq c d) k o'' t''
  | seqFail {o t c d k o' u} : Steps r D Γ m o t c k o' u → k ≠ .ok →
      Steps r D Γ m o t (.seq c d) k o' u
  | branch {o t e b c d k o' u} :
      Steps r D Γ m o (check t (isBool (Expr.sub t.store e) b)) (if b then c else d) k o' u →
      Steps r D Γ m o t (.branch e c d) k o' u
  | branchErr {o t e c d} : Steps r D Γ m o t (.branch e c d) .err o
      (report (check t (invalidArgs [e.sub t.store])) (.lit (.str "ExprEval")))
  | branchType {o t e c d} : Steps r D Γ m o t (.branch e c d) .err o
      (report (check t (wrongType (e.sub t.store))) (.lit (.str "Type")))
  | act {o t xs n es h p u} : D.symbolic t.mem n (args t es) .ok h p u →
      u.length = List.length xs →
      Steps r D Γ m o t (.action xs n es) .ok o (successState t xs (args t es) u h p)
  | nonOk {o t xs n es k h p u} : D.symbolic t.mem n (args t es) k h p u → k ≠ .ok →
      Steps r D Γ m o t (.action xs n es) (if r = .printed then .err else k) o
        (failure r t (args t es) u h p)
  | length {o t xs n es h p u} : D.symbolic t.mem n (args t es) .ok h p u →
      u.length ≠ List.length xs →
      Steps r D Γ m o t (.action xs n es) .err o
        (report {t with mem := h, pc := defined (args t es ++ u) ::
          (p ++ (diagnostic r t ++ t.pc))}
          (.lit (.str "ActionArgsLength")))
  | evalErr {o t xs n es} : Steps r D Γ m o t (.action xs n es) .err o
      (report (check {t with pc := diagnostic r t ++ t.pc} (invalidArgs (args t es)))
        (.lit (.str "ExprEval")))
  | call {o t x n es S o' v z rn k u} : Applicable Γ m o n S → List.length es = S.arity →
      Consume D m (S.pre (args t es)) (shift o) (check t (defined (args t es))) true o' v z →
      rn ∉ support D v ++ support D t ++ S.free → (k = .ok ∨ k = .err) →
      Produce D (S.post (args t es) z k (.var rn)) (check v (defined [.var rn])) u →
      Steps r D Γ m o t (.call x n es) k o'
        (update u (if k = .ok then x else "err") (.var rn))
  | callAbort {o t x n es} : (¬ ∃ S, Applicable Γ m o n S) →
      Steps r D Γ m o t (.call x n es) .abort (shift o) t
  | callArity {o t x n es S} : Applicable Γ m o n S → List.length es ≠ S.arity →
      Steps r D Γ m o t (.call x n es) .err (shift o) (report t (.lit (.str "FuncArgsLength")))
  | callEval {o t x n es S} : Applicable Γ m o n S → List.length es = S.arity →
      Steps r D Γ m o t (.call x n es) .err (shift o)
        (report (check t (invalidArgs (args t es))) (.lit (.str "ExprEval")))
  | callFail {o t x n es S o' v z} : Applicable Γ m o n S → List.length es = S.arity →
      Consume D m (S.pre (args t es)) (shift o) (check t (defined (args t es))) false o' v z →
      Steps r D Γ m o t (.call x n es) .abort o' v
  | foldMode {o t n es} : r = .artifact → m ≠ .ox →
      Steps r D Γ m o t (.fold n es) .abort o
        (update t "err" (.lit (.str "CFold: only available in mode_ox")))
  | unfoldMode {o t n es} : r = .artifact → m ≠ .ox →
      Steps r D Γ m o t (.unfold n es) .abort o
        (update t "err" (.lit (.str "CUnfold only available in mode_ox")))
  | fold {o t n es b o' v z} : m = .ox → choose o (Γ.predicates n) = some b →
      Consume D m (b.plan (args t es)) (shift o) (check t (defined (args t es))) true o' v z →
      Steps r D Γ m o t (.fold n es) .ok o'
        { v with
          preds := ⟨n, args t es, b.outputs z⟩ :: v.preds
          pc := defined (b.outputs z) :: v.pc }
  | foldFail {o t n es b o' v z} : m = .ox → choose o (Γ.predicates n) = some b →
      Consume D m (b.plan (args t es)) (shift o) (check t (defined (args t es))) false o' v z →
      Steps r D Γ m o t (.fold n es) .abort o' v
  | foldMissing {o t n es} : m = .ox → Γ.predicates n = [] →
      Steps r D Γ m o t (.fold n es) .abort o t
  | unfold {o t n es o' v u outs b} : m = .ox →
      Consume D m (.pred n (args t es) id) o t true o' v (.values outs) →
      b ∈ Γ.predicates n → Produce D (b.body (args t es) outs) v u →
      Steps r D Γ m o t (.unfold n es) .ok o' u
  | unfoldFail {o t n es o' v z} : m = .ox →
      Consume D m (.pred n (args t es) id) o t false o' v z →
      Steps r D Γ m o t (.unfold n es) .abort o' v


/-- Published specialization, retained for literal checks. -/
abbrev Execute (D : Model M H) := Steps .printed D
/-- The paper excludes abort and guards miss by absence of symbolic predicates. -/
@[expose] def Allowed (k : Outcome) (t : Sym H) : Prop :=
  k ≠ .abort ∧ (k = .miss → t.preds = [])

/-- Theorem 5.2 as a proposition for one instance. -/
@[expose] def EngineOX (D : Model M H) (γ : Impl) (Γ : Context) (m : Mode) : Prop :=
  ∀ {o t c θ s a k s' b}, Eval D γ s a c k s' b → Models D θ s a t →
    (∀ l o' u, Execute D Γ m o t c l o' u → SAT D u → Allowed l u) →
    ∃ o' u θ', Execute D Γ m o t c k o' u ∧ Agree (support D t) θ θ' ∧
      Models D θ' s' b u

/-- Theorem 5.3 as a proposition for one instance. -/
@[expose] def EngineUX (D : Model M H) (γ : Impl) (Γ : Context) (m : Mode) : Prop :=
  ∀ {o t c k o' u θ s' b}, Execute D Γ m o t c k o' u → Allowed k u →
    Models D θ s' b u → ∃ s a, Eval D γ s a c k s' b ∧ Models D θ s a t

end Papers.next_700_memory_models
