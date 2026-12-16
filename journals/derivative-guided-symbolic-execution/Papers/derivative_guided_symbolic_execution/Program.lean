module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Events
public import Papers.derivative_guided_symbolic_execution.Runs

public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## Figures 4–6. Core language and its reductions

Expressions use named binders and closed value substitution. First-order leaves,
formulas and events are stored by their denotations on open environments.
This model also admits arbitrary primitive theories. Generated names use
a counter threaded through the program control, independently of the trace.
-/

/-- Change the environment in every event qualifier of an expression. -/
@[expose] def RE.reindex {A B E : Type} (f : B → A) : RE A E → RE B E
  | .zero => .zero
  | .eps => .eps
  | .lit l => .lit (fun σ => l (f σ))
  | .star r => (r.reindex f).star
  | .cat r s => (r.reindex f).cat (s.reindex f)
  | .meet r s => (r.reindex f).meet (s.reindex f)
  | .alt r s => (r.reindex f).alt (s.reindex f)
  | .neg r => (r.reindex f).neg

/-- Semantic substitution applies the same environment change throughout the word. -/
theorem RE.reindex_correct {A B E : Type} (f : B → A) (r : RE A E) (σ : B) :
    (r.reindex f).lang σ = r.lang (f σ) := by
  induction r with
  | zero | eps | lit => rfl
  | star _ ih | neg _ ih => funext w; simp [reindex, lang, ih]
  | cat _ _ ih ik | meet _ _ ih ik | alt _ _ ih ik =>
    funext w
    simp [reindex, lang, ih, ik]

mutual

/-- Symbolic values. A bare program variable can stand for a higher-order value. -/
inductive Val where
  | var (x : Nat)
  | first (q : Env → Const)
  | tuple (n : Nat) (fields : Fin n → Val)
  | lam (x : Nat) (body : Expr)
  | fix (f x : Nat) (body : Expr)

/-- Monadic normal forms of Figure 4. Applications occur in let-bindings. -/
inductive Expr where
  | val (v : Val)
  | gen (τ : Ty)
  | abort
  | assume (q : Env → Prop)
  | admitTrace (r : RE Env Event)
  | append (r : RE Env Event)
  | app (x : Nat) (f v : Val) (body : Expr)
  | bind (x : Nat) (rhs body : Expr)
  | choice (left right : Expr)

end

/-- Embedding of first-order terms in monadic normal forms. -/
@[expose] def Val.ofTerm (op : Ops) (q : Q) : Val := .first (fun ρ => q.eval op ρ)

/-- Embedding of a first-order path constraint. -/
@[expose] def Expr.ofFormula (op : Ops) (f : Formula) : Expr :=
  .assume (fun ρ => f.holds op ρ)

/-- The result of a successful assertion, admission or append. -/
@[expose] def Expr.unit : Expr := .val (.first (fun _ => .unit))

/-- Projection for substituting into first-order leaves. On well-sorted terms
a higher-order binding cannot occur in a first-order leaf, so its dummy value
is unobserved. The program substitution itself retains functions intact. -/
@[expose] def Val.data (ρ : Env) : Val → Const
  | .var x => ρ.localVar x
  | .first q => q ρ
  | .tuple n fields => .tuple n (fun i => (fields i).data ρ)
  | .lam .. | .fix .. => .unit

/-- Substitute a closed value in first-order occurrences. -/
@[expose] def Val.extend (x : Nat) (v : Val) (ρ : Env) : Env :=
  ρ.bind x (v.data ρ)

mutual

/-- Closed-value substitution respects the shadowing of both function binders. -/
@[expose] def Val.subst (x : Nat) (v : Val) : Val → Val
  | .var y => if y = x then v else .var y
  | .first q => .first (fun ρ => q (v.extend x ρ))
  | .tuple n fields => .tuple n (fun i => Val.subst x v (fields i))
  | .lam y b => .lam y (if y = x then b else b.subst x v)
  | .fix f y b => .fix f y (if y = x ∨ f = x then b else b.subst x v)

/-- Substitution under let acts on its right-hand side even when its binder shadows x. -/
@[expose] def Expr.subst (x : Nat) (v : Val) : Expr → Expr
  | .val w => .val (Val.subst x v w)
  | .gen τ => .gen τ
  | .abort => .abort
  | .assume φ => .assume (fun ρ => φ (v.extend x ρ))
  | .admitTrace r => .admitTrace (r.reindex (v.extend x))
  | .append r => .append (r.reindex (v.extend x))
  | .app y f w b =>
    .app y (Val.subst x v f) (Val.subst x v w) (if y = x then b else b.subst x v)
  | .bind y a b => .bind y (a.subst x v) (if y = x then b else b.subst x v)
  | .choice a b => .choice (a.subst x v) (b.subst x v)

end

/-- Figure 4 assertion sugar. The binder scopes over abort only. -/
@[expose] def Expr.assertion (φ : Env → Prop) : Expr :=
  .choice (.bind 0 (.assume fun ρ => ¬φ ρ) .abort) (.assume φ)

/-- Figure 4 trace assertion sugar. -/
@[expose] def Expr.affirm (r : RE Env Event) : Expr :=
  .choice (.bind 0 (.admitTrace r.neg) .abort) (.admitTrace r)

/-- The supply is explicit bookkeeping for the freshness side condition of GenSym. -/
structure Program where
  /-- Issued types, newest first. The length is the first unused name. -/
  generated : List Ty
  /-- Current monadic expression. -/
  expr : Expr

namespace Program

/-- Initial input symbols are separate from names issued by GenSym. -/
@[expose] def start (e : Expr) : Program := ⟨[], e⟩

/-- Falsification queries end at a value. -/
@[expose] def terminal (x : Program) : Prop := ∃ v, x.expr = .val v

/-- The shared expression part of Figures 5–6. The correct path and trace
updates are applied by the action and context relations in `Effects`. -/
inductive Step : Control Program World Event where
  | genSym {n τ} :
    Step ⟨n, .gen τ⟩ .skip ⟨τ :: n, .val (.first fun ρ => ρ.world (.fresh τ n.length))⟩
  | abortProp {n x e} : Step ⟨n, .bind x .abort e⟩ .skip ⟨n, .abort⟩
  | assume {n φ} :
    Step ⟨n, .assume φ⟩ (.assume (φ ∘ Env.closed)) ⟨n, .unit⟩
  | admitTrace {n r} :
    Step ⟨n, .admitTrace r⟩ (.admitTrace (r.reindex Env.closed)) ⟨n, .unit⟩
  | append {n r} :
    Step ⟨n, .append r⟩ (.append (r.reindex Env.closed)) ⟨n, .unit⟩
  | letVal {n x v e} : Step ⟨n, .bind x (.val v) e⟩ .skip ⟨n, e.subst x v⟩
  | letExp {n m x e a u b} :
    Step ⟨n, e⟩ a ⟨m, u⟩ → Step ⟨n, .bind x e b⟩ a ⟨m, .bind x u b⟩
  | left {n p q} : Step ⟨n, .choice p q⟩ .skip ⟨n, p⟩
  | right {n p q} : Step ⟨n, .choice p q⟩ .skip ⟨n, q⟩
  | letAppFun {n y x b v e} :
    Step ⟨n, .app y (.lam x b) v e⟩ .skip ⟨n, .bind y (b.subst x v) e⟩
  | letAppFix {n y f x b v e} :
    Step ⟨n, .app y (.fix f x b) v e⟩ .skip
      ⟨n, .app y (.lam f (b.subst x v)) (.fix f x b) e⟩

/-- Theorem 5.16 for the concrete language. -/
theorem sound {e : Expr} {post : RE World Event} {x : Program}
    {φ : World → Prop} {p : Path World Event} {t : RE World Event}
    (run : Search Step .free (start e) topPC ([], post) x φ (p, t))
    (v : terminal x) (sat : Reachable φ p) (bad : ¬ t.nu = true) :
    Falsified Step terminal (start e) post :=
  run.sound v sat bad

/-- Theorems 5.16 and 5.19 packaged as equivalence of falsification queries.
Either arbitrary valid prefixes or computed layers may be used. -/
theorem falsification_iff (m : Mode) (e : Expr) (post : RE World Event) :
    Falsified Step terminal (start e) post ↔
      ∃ x φ d, terminal x ∧ Search Step m (start e) topPC ([], post) x φ d ∧
        Reachable φ d.1 ∧ ¬ d.2.nu = true := by
  constructor
  · rintro ⟨x, φ, t, v, run, sat⟩
    obtain ⟨d, path, _, hn, h⟩ := run.complete m sat
    exact ⟨x, φ, d, v, path, h, hn⟩
  · rintro ⟨x, φ, d, v, run, sat, hn⟩
    exact run.sound v sat hn

/-- A fresh symbol retains its original serial number as the context grows. -/
@[expose] def SortedFresh (σ : World) : List Ty → Prop
  | [] => True
  | τ :: ts => HasSort (σ (.fresh τ ts.length)) τ ∧ SortedFresh σ ts

/-- Check the declared inputs and all symbols generated on this particular path. -/
@[expose] def Sorted (inputs : List (Ty × Nat)) (x : Program) (σ : World) : Prop :=
  (∀ p ∈ inputs, HasSort (σ (.input p.1 p.2)) p.1) ∧ SortedFresh σ x.generated

/-- An assignment sending every symbol to unit cannot witness an integer generation. -/
theorem rejects_unit (ts : List Ty) : ¬ SortedFresh (fun _ => .unit) (.int :: ts) := by
  intro h
  have bad : HasSort .unit .int := h.1
  cases bad

/-- Restricting Definition 5.1 to sorted worlds can strictly enlarge inclusion.
The qualifier x = true ∨ x = false is exhaustive only for a Boolean input. -/
theorem inclusion_gap :
    ∃ r t : RE World Event, (∀ σ w, HasSort (σ (.input .bool 0)) .bool →
      r.lang σ w → t.lang σ w) ∧ ¬ r.Incl t := by
  refine ⟨.lit (fun _ _ => True), .lit (fun σ _ =>
    σ (.input .bool 0) = .bool true ∨ σ (.input .bool 0) = .bool false), ?_, ?_⟩
  · rintro σ w h ⟨e, rfl, _⟩
    refine ⟨e, rfl, ?_⟩
    change σ (.input .bool 0) = .bool true ∨ σ (.input .bool 0) = .bool false
    generalize σ (.input .bool 0) = v at h ⊢
    cases h with
    | bool b => cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
  · intro inc
    let e : Event := ⟨0, .unit, .unit⟩
    obtain ⟨_, _, h⟩ := inc (fun _ => .unit) [e] ⟨e, rfl, trivial⟩
    cases h <;> contradiction

/-- GenSym appends one serial number. Nested let reduction propagates the supply.
Thus a sorted final assignment is sorted at each earlier step. -/
theorem sorted_before {x y : Program} {a} (step : Step x a y)
    {inputs : List (Ty × Nat)} {σ : World} (h : Sorted inputs y σ) :
    Sorted inputs x σ := by
  induction step with
  | genSym => exact ⟨h.1, h.2.2⟩
  | letExp _ ih => exact ih h
  | _ => exact h

/-- Theorem 5.19 for a given run and sorted counterexample. Keep the original
assignment, word and result, including the full path inclusion conclusion. -/
theorem typed_complete {inputs : List (Ty × Nat)} (m : Mode) {e : Expr}
    {x : Program} {φ : World → Prop} {t post : RE World Event} {σ : World}
    {w : List Event} (run : Naive Step (start e) topPC .eps x φ t)
    (b : Sorted inputs x σ ∧ φ σ) (a : t.lang σ w) (z : ¬ post.lang σ w) :
    ∃ d, Search Step m (start e) topPC ([], post) x φ d ∧ Sub d.1 t ∧
      (¬ d.2.nu = true) ∧ Sorted inputs x σ ∧ φ σ ∧ Accept d.1 σ w := by
  obtain ⟨u, hu, l⟩ := Naive.lift_word m run a
  cases hu
  obtain ⟨d, path, hd, sub⟩ := l ([], post) rfl (fun _ _ k => k)
  obtain ⟨i, _, _, _⟩ := path.simulate (.eps post) (r := .eps) (fun _ _ k => k)
  exact ⟨d, path, sub, fun n => z ((i.test hd).mp n), b.1, b.2, hd⟩

/-- The simulation preserves the very same well-sorted witness in each direction. -/
theorem typed_falsification_iff (inputs : List (Ty × Nat)) (m : Mode) (e : Expr)
    (post : RE World Event) :
    (∃ x φ t, terminal x ∧ Naive Step (start e) topPC .eps x φ t ∧
      RE.Sat (fun σ => Sorted inputs x σ ∧ φ σ) (t.meet post.neg)) ↔
    ∃ x φ d, terminal x ∧ Search Step m (start e) topPC ([], post) x φ d ∧
      Reachable (fun σ => Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true := by
  constructor
  · rintro ⟨x, φ, t, v, run, σ, w, b, a, z⟩
    obtain ⟨d, path, _, bad, sorted, pc, hd⟩ := typed_complete m run b a z
    exact ⟨x, φ, d, v, path, ⟨σ, w, ⟨sorted, pc⟩, hd⟩, bad⟩
  · rintro ⟨x, φ, d, v, run, ⟨σ, w, b, a⟩, hn⟩
    obtain ⟨i, t, k, j⟩ := run.simulate (.eps post) (r := .eps) (fun _ _ h => h)
    exact ⟨x, φ, t, v, k, σ, w, b, j _ _ a, fun z => hn ((i.test a).mpr z)⟩

end Program

end Papers.derivative_guided_symbolic_execution
