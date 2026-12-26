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
  | tupleFields (fields : List Val)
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

/-- Store a finite tuple in index order. Keeping the recursive occurrences
direct avoids a function returning a member of the mutual Val/Expr family. -/
@[expose] def Val.tuple (n : Nat) (fields : Fin n → Val) : Val :=
  .tupleFields (List.ofFn fields)

/-- Embedding of first-order terms in monadic normal forms. -/
@[expose] def Val.ofTerm (op : Ops) (q : Q) : Val := .first (fun ρ => q.eval op ρ)

/-- Embedding of a first-order path constraint. -/
@[expose] def Expr.ofFormula (op : Ops) (f : Formula) : Expr :=
  .assume (fun ρ => f.holds op ρ)

/-- The result of a successful assertion, admission or append. -/
@[expose] def Expr.unit : Expr := .val (.first (fun _ => .unit))

mutual

/-- Projection for substituting into first-order leaves. On well-sorted terms
a higher-order binding cannot occur in a first-order leaf, so its dummy value
is unobserved. The program substitution itself retains functions intact. -/
@[expose] def Val.data (ρ : Env) : Val → Const
  | .var x => ρ.localVar x
  | .first q => q ρ
  | .tupleFields fields =>
    let values := Val.dataFields ρ fields
    .tuple values.length values.get
  | .lam .. | .fix .. => .unit

/-- Project each tuple component in order. -/
@[expose] def Val.dataFields (ρ : Env) : List Val → List Const
  | [] => []
  | w :: ws => w.data ρ :: Val.dataFields ρ ws

end

/-- Substitute a closed value in first-order occurrences. -/
@[expose] def Val.extend (x : Nat) (v : Val) (ρ : Env) : Env :=
  ρ.bind x (v.data ρ)

mutual

/-- Closed-value substitution respects the shadowing of both function binders. -/
@[expose] def Val.subst (x : Nat) (v : Val) : Val → Val
  | .var y => if y = x then v else .var y
  | .first q => .first (fun ρ => q (v.extend x ρ))
  | .tupleFields fields => .tupleFields (Val.substFields x v fields)
  | .lam y b => .lam y (if y = x then b else b.subst x v)
  | .fix f y b => .fix f y (if y = x ∨ f = x then b else b.subst x v)

/-- Substitute componentwise without changing tuple arity. -/
@[expose] def Val.substFields (x : Nat) (v : Val) : List Val → List Val
  | [] => []
  | w :: ws => Val.subst x v w :: Val.substFields x v ws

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

/-- Projection preserves the original finite-index tuple semantics. -/
theorem Val.data_tuple (ρ : Env) (n : Nat) (f : Fin n → Val) :
    (Val.tuple n f).data ρ = .tuple n (fun i => (f i).data ρ) := by
  have aux : Val.dataFields ρ (List.ofFn f) = List.ofFn (fun i => (f i).data ρ) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, Val.dataFields, ih]
  unfold Val.tuple
  rw [Val.data, aux]
  generalize (fun i => (f i).data ρ) = g
  generalize h : List.ofFn g = xs
  have len : n = xs.length := by rw [← h, List.length_ofFn]
  subst n
  have eq : xs.get = g := by
    funext i
    simp [List.get_eq_getElem, ← h]
  rw [eq]

/-- Substitution preserves arity and acts pointwise on the original indices. -/
theorem Val.subst_tuple (x : Nat) (v : Val) (n : Nat) (f : Fin n → Val) :
    Val.subst x v (Val.tuple n f) = .tuple n (fun i => Val.subst x v (f i)) := by
  unfold Val.tuple
  rw [Val.subst]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, Val.substFields, ih]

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
theorem typed_complete_from {inputs : List (Ty × Nat)} (m : Mode) {origin : Program}
    {x : Program} {φ : World → Prop} {t post : RE World Event} {σ : World}
    {w : List Event} (run : Naive Step origin topPC .eps x φ t)
    (b : Sorted inputs x σ ∧ φ σ) (a : t.lang σ w) (z : ¬ post.lang σ w) :
    ∃ d, Search Step m origin topPC ([], post) x φ d ∧ Sub d.1 t ∧
      (¬ d.2.nu = true) ∧ Sorted inputs x σ ∧ φ σ ∧ Accept d.1 σ w := by
  obtain ⟨u, hu, l⟩ := Naive.lift_word m run a
  cases hu
  obtain ⟨d, path, hd, sub⟩ := l ([], post) rfl (fun _ _ k => k)
  obtain ⟨i, _, _, _⟩ := path.simulate (.eps post) (r := .eps) (fun _ _ k => k)
  exact ⟨d, path, sub, fun n => z ((i.test hd).mp n), b.1, b.2, hd⟩

/-- Theorem 5.19 for a given run and sorted counterexample. Keep the original
assignment, word and result, including the full path inclusion conclusion. -/
theorem typed_complete {inputs : List (Ty × Nat)} (m : Mode) {e : Expr}
    {x : Program} {φ : World → Prop} {t post : RE World Event} {σ : World}
    {w : List Event} (run : Naive Step (start e) topPC .eps x φ t)
    (b : Sorted inputs x σ ∧ φ σ) (a : t.lang σ w) (z : ¬ post.lang σ w) :
    ∃ d, Search Step m (start e) topPC ([], post) x φ d ∧ Sub d.1 t ∧
      (¬ d.2.nu = true) ∧ Sorted inputs x σ ∧ φ σ ∧ Accept d.1 σ w :=
  typed_complete_from m run b a z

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

/-- Figure 6 from any control, path condition and context. Each rule chooses one symbolic sample
and residual for all sorted assignments in the current scope. Unlike Run's
fixed move relation, these premises consult the source control's supply. -/
inductive ScopedFrom (inputs : List (Ty × Nat)) (origin : Program)
    (pc : World → Prop) (ctx : Context World Event) :
    Program → (World → Prop) → Context World Event → Prop where
  | init : ScopedFrom inputs origin pc ctx origin pc ctx
  | skip {x y φ c} : ScopedFrom inputs origin pc ctx x φ c → Step x .skip y →
      ScopedFrom inputs origin pc ctx y φ c
  | assume {x y φ c ψ} : ScopedFrom inputs origin pc ctx x φ c → Step x (.assume ψ) y →
      ScopedFrom inputs origin pc ctx y (fun σ => φ σ ∧ ψ σ) c
  | admitTrace {x y φ p q r v t} : ScopedFrom inputs origin pc ctx x φ (p, r) →
      Step x (.admitTrace t) y →
      (∀ σ, Sorted inputs x σ → ∀ w, Accept q σ w → t.lang σ w) →
      (∀ σ, Sorted inputs x σ → ∀ w, Accept v σ w ↔ Accept p σ w ∧ Accept q σ w) →
      ScopedFrom inputs origin pc ctx y φ (v, r)
  | append {x y φ p q r l v} {s t : RE World Event} : ScopedFrom inputs origin pc ctx x φ (p, r) →
      Step x (.append t) y →
      (∀ σ, Sorted inputs x σ → ∀ w, Accept q σ w → t.lang σ w) →
      (∀ σ, Sorted inputs x σ → ∀ w, Accept l σ w → ∀ u,
        s.lang σ u ↔ r.lang σ (w ++ u)) →
      (∀ σ, Sorted inputs x σ → ∀ w, Accept v σ w ↔ Accept q σ w ∧ Accept l σ w) →
      ScopedFrom inputs origin pc ctx y φ (p ++ v, s)

/-- Initial-state specialization of the same scoped transitions. -/
abbrev Scoped (inputs : List (Ty × Nat)) (e : Expr) (post : RE World Event) :=
  ScopedFrom inputs (start e) topPC ([], post)

namespace ScopedFrom

variable {inputs : List (Ty × Nat)} {x y z : Program} {φ ψ χ : World → Prop}
  {c d f : Context World Event}

/-- Join runs without resetting the generation supply or changing scopes. -/
theorem trans (a : ScopedFrom inputs x φ c y ψ d) (b : ScopedFrom inputs y ψ d z χ f) :
    ScopedFrom inputs x φ c z χ f := by
  induction b with
  | init => exact a
  | skip _ h ih => exact .skip ih h
  | assume _ h ih => exact .assume ih h
  | admitTrace _ h sub eq ih => exact .admitTrace ih h sub eq
  | append _ h sub der eq ih => exact .append ih h sub der eq

/-- Pull one safe suffix back to the intermediate state. The same assignment
remains sorted at each earlier control, including across GenSym. -/
theorem possible (run : ScopedFrom inputs x φ c y ψ d) {σ : World}
    (sorted : Sorted inputs y σ) (pc : ψ σ)
    (safe : ∃ w u, Accept d.1 σ w ∧ d.2.lang σ u) :
    Sorted inputs x σ ∧ φ σ ∧ ∃ w u, Accept c.1 σ w ∧ c.2.lang σ u := by
  induction run with
  | init => exact ⟨sorted, pc, safe⟩
  | skip _ step ih => exact ih (sorted_before step sorted) pc safe
  | assume _ step ih => exact ih (sorted_before step sorted) pc.1 safe
  | admitTrace _ step _ eq ih =>
    have old := sorted_before step sorted
    obtain ⟨w, u, hw, hu⟩ := safe
    exact ih old pc ⟨w, u, ((eq σ old w).mp hw).1, hu⟩
  | append _ step _ der eq ih =>
    have old := sorted_before step sorted
    obtain ⟨w, u, hw, hu⟩ := safe
    obtain ⟨a, b, rfl, ha, hb⟩ := accept_append.mp hw
    exact ih old pc ⟨a, b ++ u, ha, (der σ old b ((eq σ old b).mp hb).2 u).mp hu⟩

end ScopedFrom

namespace Scoped

variable {inputs : List (Ty × Nat)} {e : Expr} {post : RE World Event}
  {x : Program} {φ : World → Prop} {d : Context World Event}

/-- Every enumerated transition qualifies at its own source scope. -/
theorem of_search (run : Search Step .search (start e) topPC ([], post) x φ d) :
    Scoped inputs e post x φ d := by
  induction run with
  | refl => exact .init
  | snoc _ step move ih =>
    cases move with
    | skip => exact .skip ih step
    | assume => exact .assume ih step
    | admitTrace a k => exact .admitTrace ih step (fun σ _ => a.sub σ) (fun σ _ => k σ)
    | append a b k =>
      exact .append ih step (fun σ _ => a.sub σ) (fun σ _ => b.sound σ) (fun σ _ => k σ)

/-- Lemmas 5.14 and 5.15 with sorted intermediate inclusion and derivatives.
The same naïve run works for every sorted assignment. -/
theorem simulate (run : Scoped inputs e post x φ d) :
    ∃ t, Naive Step (start e) topPC .eps x φ t ∧
      ∀ σ, Sorted inputs x σ → ∀ w, Accept d.1 σ w →
        t.lang σ w ∧ ∀ u, d.2.lang σ u ↔ post.lang σ (w ++ u) := by
  induction run with
  | init =>
    refine ⟨.eps, .refl, ?_⟩
    intro σ _ w h
    exact ⟨h, Derivative.eps post σ w h⟩
  | skip _ step ih | assume _ step ih =>
    obtain ⟨t, path, inv⟩ := ih
    exact ⟨t, .snoc path step rfl, fun σ h => inv σ (sorted_before step h)⟩
  | admitTrace _ step sample conj ih =>
    obtain ⟨t, path, inv⟩ := ih
    refine ⟨_, .snoc path step rfl, ?_⟩
    intro σ h w hw
    have old := sorted_before step h
    obtain ⟨a, b⟩ := (conj σ old w).mp hw
    obtain ⟨c, k⟩ := inv σ old w a
    exact ⟨⟨c, sample σ old w b⟩, k⟩
  | append _ step sample deriv conj ih =>
    obtain ⟨t, path, inv⟩ := ih
    refine ⟨_, .snoc path step rfl, ?_⟩
    intro σ h w hw
    have old := sorted_before step h
    obtain ⟨a, b, rfl, ha, hb⟩ := accept_append.mp hw
    obtain ⟨c, k⟩ := inv σ old a ha
    obtain ⟨q, l⟩ := (conj σ old b).mp hb
    refine ⟨⟨a, b, rfl, c, sample σ old b q⟩, ?_⟩
    intro u
    rw [List.append_assoc]
    exact (deriv σ old b l u).trans (k _)

/-- Theorem 5.16 for every sorted-only declarative run, including those that
would fail an inclusion or derivative test at a malformed assignment. -/
theorem sound (run : Scoped inputs e post x φ d)
    {σ : World} {w : List Event} (h : Sorted inputs x σ) (hw : Accept d.1 σ w)
    (bad : ¬ d.2.nu = true) :
    ∃ t, Naive Step (start e) topPC .eps x φ t ∧ (t.meet post.neg).lang σ w := by
  obtain ⟨t, path, inv⟩ := run.simulate
  obtain ⟨a, b⟩ := inv σ h w hw
  refine ⟨t, path, a, ?_⟩
  intro ok
  apply bad
  apply (RE.nullable _ σ).mpr
  apply (b []).mpr
  rwa [List.append_nil]

/-- Theorem 5.19 at a fixed assignment and word, retaining the given naïve
endpoint and inclusion for every interpretation of the symbols in scope. -/
theorem complete {σ : World} {w : List Event} {t : RE World Event}
    (run : Naive Step (start e) topPC .eps x φ t)
    (h : Sorted inputs x σ ∧ φ σ) (bad : (t.meet post.neg).lang σ w) :
    ∃ c, Scoped inputs e post x φ c ∧ Accept c.1 σ w ∧ (¬ c.2.nu = true) ∧
      ∀ δ, Sorted inputs x δ → ∀ u, Accept c.1 δ u → t.lang δ u := by
  obtain ⟨c, path, sub, hn, _, _, hw⟩ := typed_complete (post := post) .search run h bad.1 bad.2
  exact ⟨c, of_search path, hw, hn, fun δ _ => sub δ⟩

/-- Theorem 5.20 for the original program, as the proof on p. 37 of the full
version uses it. Deadness is checked at the intermediate scope only. -/
theorem dead (prefixRun : Scoped inputs e post x φ d)
    {y : Program} {ψ : World → Prop} {c : Context World Event}
    (suffixRun : ScopedFrom inputs x φ d y ψ c) (v : terminal y)
    (sat : Reachable (fun σ => Sorted inputs y σ ∧ ψ σ) c.1)
    (none : ¬ ∃ σ w, Sorted inputs x σ ∧ φ σ ∧ SeqLang (Accept d.1 σ) (d.2.lang σ) w) :
    ∃ t, terminal y ∧ Naive Step (start e) topPC .eps y ψ t ∧
      RE.Sat (fun σ => Sorted inputs y σ ∧ ψ σ) (t.meet post.neg) := by
  obtain ⟨σ, w, h, hw⟩ := sat
  have bad : ¬ c.2.nu = true := by
    intro hn
    obtain ⟨s, pc, a, b, ha, hb⟩ :=
      suffixRun.possible h.1 h.2 ⟨w, [], hw, (RE.nullable _ σ).mp hn⟩
    exact none ⟨σ, a ++ b, s, pc, a, b, rfl, ha, hb⟩
  obtain ⟨t, run, violation⟩ := sound (prefixRun.trans suffixRun) h.1 hw bad
  exact ⟨t, v, run, σ, w, h, violation⟩

/-- DAppend can take the universal one-event sample for a Boolean tautology.
The same sample fails the raw premise at a unit-valued assignment. -/
theorem boolean_append :
    let r : RE Env Event := .lit (fun ρ _ =>
      ρ.world (.input .bool 0) = .bool true ∨ ρ.world (.input .bool 0) = .bool false)
    let p : Path World Event := [fun _ _ => True]
    Scoped [(.bool, 0)] (.append r) .zero (start .unit) topPC (p, .zero) ∧
      ¬ Sub p (r.reindex Env.closed) := by
  intro r p
  constructor
  · refine ScopedFrom.append (q := p) (l := p) (v := p) .init .append ?_ ?_ ?_
    · intro σ h w hw
      cases w with
      | nil => cases hw
      | cons a u =>
        have eq : u = [] := hw.2
        subst u
        refine ⟨a, rfl, ?_⟩
        have hs : HasSort (σ (.input .bool 0)) .bool := h.1 _ (List.mem_singleton_self _)
        change σ (.input .bool 0) = .bool true ∨ σ (.input .bool 0) = .bool false
        generalize σ (.input .bool 0) = v at hs ⊢
        cases hs with
        | bool b => cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
    · exact fun _ _ _ _ _ => Iff.rfl
    · exact fun _ _ _ => ⟨fun h => ⟨h, h⟩, And.left⟩
  · intro sub
    obtain ⟨_, _, h⟩ := sub (fun _ => .unit) [⟨0, .unit, .unit⟩] ⟨trivial, rfl⟩
    cases h <;> contradiction

end Scoped

end Program

end Papers.derivative_guided_symbolic_execution
