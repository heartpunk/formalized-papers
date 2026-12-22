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

public import Papers.next_700_memory_models.Production

public section

namespace Papers.next_700_memory_models

/-- §3 plus the two annotation commands of §5.4. -/
inductive Cmd where
  | skip
  | assign (x : String) (e : Expr)
  | branch (e : Expr) (yes no : Cmd)
  | seq (c d : Cmd)
  | call (x name : String) (es : List Expr)
  | action (xs : List String) (name : String) (es : List Expr)
  | fold (name : String) (es : List Expr)
  | unfold (name : String) (es : List Expr)

/-- Program variables read or written by a command. -/
@[expose] def Cmd.pv : Cmd → List String
  | .skip => []
  | .assign x e => x :: e.vars
  | .branch e c d => e.vars ++ c.pv ++ d.pv
  | .seq c d => c.pv ++ d.pv
  | .call x _ es => x :: es.flatMap Expr.vars
  | .action xs _ es => xs ++ es.flatMap Expr.vars
  | .fold _ es | .unfold _ es => es.flatMap Expr.vars

/-- A function with parameters, command body and return expression. -/
structure FunctionDef where
  /-- Ordered formal parameter names. -/
  params : List String
  /-- Command executed in the callee store. -/
  body : Cmd
  /-- Expression evaluated after a successful body. -/
  result : Expr

/-- Implementation context γ. -/
abbrev Impl := String → Option FunctionDef

/-- Appendices A.2 and A.4. The return expression cannot introduce another local. -/
@[expose] def FunctionDef.WellFormed (f : FunctionDef) : Prop :=
  f.params.Nodup ∧ (∀ x ∈ f.result.vars, x ∈ f.params ++ f.body.pv) ∧
    ∀ x ∈ f.params ++ f.body.pv, x ≠ "err" ∧ x ≠ "ret"

/-- A finite partial function with well-formed entries. -/
@[expose] def ImplWF (γ : Impl) : Prop :=
  (∃ names : List String, ∀ n f, γ n = some f → n ∈ names) ∧
    ∀ n f, γ n = some f → f.WellFormed

/-- A callee receives parameters and null-initialized locals in a fresh store. -/
@[expose] def FunctionDef.enter (f : FunctionDef) (vs : List Val) : Store Val :=
  f.params.zip vs ++ (f.body.pv.filter (fun x => !f.params.contains x)).map
    (fun x => (x, .null))

/-- Concrete evaluation uses the current program store. -/
@[expose] def lookup (s : Store Val) : Env := fun x => s.lookup x

/-- Error binding in a concrete store. -/
@[expose] def fault (s : Store Val) (v : Val) : Store Val := ("err", v) :: s

/-- Store-only conclusions of a big step. Other than the two printed memory-action
rules, the details of the concrete semantics follow Appendix A.5 of the extended version. -/
inductive Local (γ : Impl) (s : Store Val) : Cmd → Outcome → Store Val → Prop where
  | skip : Local γ s .skip .ok s
  | assign {x e v} : Expr.eval (lookup s) e = some v →
      Local γ s (.assign x e) .ok ((x, v) :: s)
  | assignErr {x e} : Expr.eval (lookup s) e = none →
      Local γ s (.assign x e) .err (fault s (.str "ExprEval"))
  | branchErr {e c d} : Expr.eval (lookup s) e = none →
      Local γ s (.branch e c d) .err (fault s (.str "ExprEval"))
  | typeErr {e c d v} : Expr.eval (lookup s) e = some v → (∀ b, v ≠ .bool b) →
      Local γ s (.branch e c d) .err (fault s (.str "Type"))
  | evalErr {xs r es} : vals (lookup s) es = none →
      Local γ s (.action xs r es) .err (fault s (.str "ExprEval"))
  | missing {x n es} : γ n = none →
      Local γ s (.call x n es) .err (fault s (.str "FuncMissing"))
  | arity {x n es} {f : FunctionDef} : γ n = some f → List.length es ≠ f.params.length →
      Local γ s (.call x n es) .err (fault s (.str "FuncArgsLength"))
  | arguments {x n es} {f : FunctionDef} : γ n = some f → List.length es = f.params.length →
      vals (lookup s) es = none → Local γ s (.call x n es) .err (fault s (.str "ExprEval"))
  | fold {n es} : Local γ s (.fold n es) .ok s
  | unfold {n es} : Local γ s (.unfold n es) .ok s

/-- Returning from a function either evaluates its result or propagates a fault. -/
inductive ReturnTo (s : Store Val) (x : String) (e : Expr) (q : Store Val) :
    Outcome → Outcome → Store Val → Prop where
  | success {v} : e.eval (lookup q) = some v → ReturnTo s x e q .ok .ok ((x, v) :: s)
  | fail : e.eval (lookup q) = none → ReturnTo s x e q .ok .err (fault s (.str "ExprEval"))
  | propagate {o v} : o ≠ .ok → q.lookup "err" = some v → ReturnTo s x e q o o (fault s v)

variable {M H : Type}

/-- IProp. 2, OX frame. The smaller action can instead report miss. -/
@[expose] def FrameOX (D : Model M H) : Prop :=
  ∀ {a f w n i o b u}, D.join a f w → D.action w n i o b u →
    ∃ o' a' u', D.action a n i o' a' u' ∧
      (o' ≠ .miss → o' = o ∧ u' = u ∧ D.join a' f b)

/-- IProp. 2, UX frame. In this direction the frame is supplied at the final memory. -/
@[expose] def FrameUX (D : Model M H) : Prop :=
  ∀ {a n i o b u f w}, D.action a n i o b u → o ≠ .miss → D.join b f w →
    ∃ x, D.join a f x ∧ D.action x n i o w u

/-- Distinguish the two published action slips from the extended and Rocq rules. -/
inductive Reading where
  | printed
  | artifact
  deriving DecidableEq

/-- §3 and A.5. Only the published specialization forces equal vectors. -/
inductive Run (r : Reading) (D : Model M H) (γ : Impl) :
    Store Val → M → Cmd → Outcome → Store Val → M → Prop where
  | localStep {s a c k s'} : Local γ s c k s' → Run r D γ s a c k s' a
  | act {s a xs n es i b u} : vals (lookup s) es = some i →
      D.action a n i .ok b u → u.length = List.length xs →
      Run r D γ s a (.action xs n es) .ok (xs.zip u ++ s) b
  | length {s a xs n es i b u} : vals (lookup s) es = some i →
      D.action a n i .ok b u → u.length ≠ List.length xs →
      Run r D γ s a (.action xs n es) .err (fault s (.str "ActionArgsLength")) b
  | nonOk {s a xs n es i k b u} : vals (lookup s) es = some i →
      D.action a n i k b u → k ≠ .ok → (r = .printed → u = i) →
      Run r D γ s a (.action xs n es) k (fault s (.vec u)) b
  | seq {s a c q b d k s' w} : Run r D γ s a c .ok q b → Run r D γ q b d k s' w →
      Run r D γ s a (.seq c d) k s' w
  | seqFail {s a c d k s' w} : Run r D γ s a c k s' w → k ≠ .ok →
      Run r D γ s a (.seq c d) k s' w
  | branch {s a e b c d k s' w} : Expr.eval (lookup s) e = some (.bool b) →
      Run r D γ s a (if b then c else d) k s' w → Run r D γ s a (.branch e c d) k s' w
  | call {s a x n es f i q k b k' s'} : γ n = some f → List.length es = f.params.length →
      vals (lookup s) es = some i → Run r D γ (f.enter i) a f.body k q b →
      ReturnTo s x f.result q k k' s' → Run r D γ s a (.call x n es) k' s' b


/-- Published specialization, retained for literal checks. -/
abbrev Eval (D : Model M H) := Run .printed D
variable {D : Model M H} {γ : Impl} {s s' : Store Val} {a b f w : M} {c : Cmd} {k : Outcome}

/-- The UX frame property really lifts to arbitrary commands, including recursive calls.
Only a finite derivation is required. -/
theorem eval_frame_ux {r : Reading} (frame : FrameUX D) (run : Run r D γ s a c k s' b)
    (good : k ≠ .miss) (j : D.join b f w) :
    ∃ x, D.join a f x ∧ Run r D γ s x c k s' w := by
  induction run generalizing w with
  | localStep h => exact ⟨_, j, .localStep h⟩
  | act e h len =>
    obtain ⟨x, hx, r⟩ := frame h (by decide) j
    exact ⟨x, hx, .act e r len⟩
  | length e h len =>
    obtain ⟨x, hx, r⟩ := frame h (by decide) j
    exact ⟨x, hx, .length e r len⟩
  | nonOk e h bad same =>
    obtain ⟨x, hx, r⟩ := frame h good j
    exact ⟨x, hx, .nonOk e r bad same⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨y, hy, r₂⟩ := ih₂ good j
    obtain ⟨x, hx, r₁⟩ := ih₁ (by decide) hy
    exact ⟨x, hx, .seq r₁ r₂⟩
  | seqFail _ bad ih =>
    obtain ⟨x, hx, r⟩ := ih good j
    exact ⟨x, hx, .seqFail r bad⟩
  | branch e _ ih =>
    obtain ⟨x, hx, r⟩ := ih good j
    exact ⟨x, hx, .branch e r⟩
  | call fn arity args _ ret ih =>
    obtain ⟨x, hx, r⟩ := ih (by cases ret <;> simp_all) j
    exact ⟨x, hx, .call fn arity args r ret⟩

/-- A command postcondition can refer to both logical and program variables. -/
abbrev Assertion := Store Val → Asrt

/-- Separation-logic validity of a command quadruple. -/
@[expose] def SLAt (r : Reading) (D : Model M H) (γ : Impl) (P : Assertion)
    (c : Cmd) (Q : Outcome → Assertion) : Prop :=
  ∀ θ s a k q b, Holds D θ (P s) a → Run r D γ s a c k q b →
    k ≠ .miss ∧ Holds D θ (Q k q) b

/-- Incorrectness separation logic validity. -/
@[expose] def ISLAt (r : Reading) (D : Model M H) (γ : Impl) (P : Assertion)
    (c : Cmd) (Q : Outcome → Assertion) : Prop :=
  ∀ θ k q b, (k = .ok ∨ k = .err) → Holds D θ (Q k q) b →
    ∃ s a, Holds D θ (P s) a ∧ Run r D γ s a c k q b

/-- Exact validity requires both directions. -/
@[expose] def ESLAt (r : Reading) (D : Model M H) (γ : Impl) (P : Assertion)
    (c : Cmd) (Q : Outcome → Assertion) : Prop :=
  SLAt r D γ P c Q ∧ ISLAt r D γ P c Q


/-- Published specialization, retained for literal checks. -/
abbrev SL (D : Model M H) := SLAt .printed D

/-- Published specialization, retained for literal checks. -/
abbrev ISL (D : Model M H) := ISLAt .printed D

/-- Published specialization, retained for literal checks. -/
abbrev ESL (D : Model M H) := ESLAt .printed D

end Papers.next_700_memory_models
