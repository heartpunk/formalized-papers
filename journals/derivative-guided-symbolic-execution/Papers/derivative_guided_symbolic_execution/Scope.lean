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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.Signature

public section

namespace Papers.derivative_guided_symbolic_execution

/-! Figure 4 and §4, pp. 50:13–14. The paper specifies closure and
types in prose. These judgments make the corresponding scopes explicit.
They are separate from the open semantic interfaces. -/

namespace Scope

/-- Scope of a source term at a specific program point. -/
structure Frame where
  /-- Declared symbolic parameters. -/
  inputs : List (Ty × Nat)
  /-- Issued names, following Program.generated. -/
  generated : List Ty
  /-- Pure primitive types. -/
  ops : Signature
  /-- Effectful API types. -/
  api : Signature

/-- Local parameters of a qualifier, in lexical order. -/
abbrev Locals := Nat → Option Ty

/-- No program variables in scope. -/
@[expose] def closed : Locals := fun _ => none

/-- A local binder shadows an earlier binder of the same name. -/
@[expose] def bind (g : Locals) (x : Nat) (t : Ty) : Locals :=
  fun y => if y = x then some t else g y

/-- First issued name has serial zero. -/
inductive Issued : List Ty → Nat → Ty → Prop where
  | newest {ts t} : Issued (t :: ts) ts.length t
  | prior {ts t i u} : Issued ts i t → Issued (u :: ts) i t

/-- A generated reference always precedes the next free serial. -/
theorem Issued.lt {xs j a} (ok : Issued xs j a) : j < xs.length := by
  induction ok with
  | newest => exact Nat.lt_succ_self _
  | prior _ ih => exact Nat.lt_succ_of_lt ih

/-- Changing a sort cannot reuse the serial of a different generated symbol. -/
theorem issued_unique {ts i t u} (h : Issued ts i t) (k : Issued ts i u) : t = u := by
  induction h with
  | newest =>
    cases k with
    | newest => rfl
    | prior p => exact (Nat.lt_irrefl _ p.lt).elim
  | prior p ih =>
    cases k with
    | newest => exact (Nat.lt_irrefl _ p.lt).elim
    | prior q => exact ih q

/-- In particular GenSym cannot capture any earlier reference. -/
theorem fresh (ts : List Ty) (t : Ty) : ¬ Issued ts ts.length t := by
  intro h
  exact Nat.lt_irrefl _ h.lt

/-- Input names and issued names are obtained from different declarations. -/
inductive Declared (g : Frame) : Symbol → Ty → Prop where
  | input {t i} : (t, i) ∈ g.inputs → Declared g (.input t i) t
  | fresh {t i} : Issued g.generated i t → Declared g (.fresh t i) t

/-- Typing for all first-order forms, including finite products and tagged sums. -/
inductive Term (g : Frame) (l : Locals) : Q → Ty → Prop where
  | val {c t} : HasSort c t → Term g l (.val c) t
  | var {x t} : l x = some t → Term g l (.var x) t
  | sym {x t} : Declared g x t → Term g l (.sym x) t
  | op {f q t u} : g.ops f = some (t, u) → Term g l q t → Term g l (.op f q) u
  | tuple {n qs ts} : (∀ i : Fin n, Term g l (qs i) (ts i)) →
      Term g l (.tuple n qs) (.prod n ts)
  | ctor {n tags ts q} (i : Fin n) : Term g l q (ts i) →
      Term g l (.ctor (tags i) q) (.sum n tags ts)

/-- Every Boolean leaf must have type bool. -/
@[expose] def Predicate (g : Frame) (l : Locals) : Formula → Prop
  | .atom q => Term g l q .bool
  | .bot | .top => True
  | .neg p => Predicate g l p
  | .conj p q | .disj p q => Predicate g l p ∧ Predicate g l q

/-- In the closed case the two event binders are the only local variables.
Binding follows Qual.test, including shadowing if names coincide. -/
@[expose] def Qualifier (g : Frame) : Qual → Prop
  | .atom f a b p => ∃ t u, g.api f = some (t, u) ∧
      Predicate g (bind (bind closed a t) b u) p
  | .neg p => Qualifier g p
  | .meet p q | .join p q => Qualifier g p ∧ Qualifier g q

/-- Primitive interpretation respects its declared domain and codomain. -/
@[expose] def Models (g : Frame) (op : Ops) : Prop :=
  ∀ f a b, g.ops f = some (a, b) → ∀ c, HasSort c a → HasSort (op f c) b

/-- Agreement is only required on names in scope. -/
@[expose] def Agree (g : Frame) (l : Locals) (ρ δ : Env) : Prop :=
  (∀ x t, Declared g x t → ρ.world x = δ.world x) ∧
  ∀ x t, l x = some t → ρ.localVar x = δ.localVar x

variable {g : Frame} {l : Locals} {ρ δ : Env} {op : Ops}

/-- The program's actual sortedness condition gives every declared symbol
its claimed sort. -/
theorem sorted {x : Program} {s : World} {v t}
    (h : Program.Sorted g.inputs x s) (eq : g.generated = x.generated)
    (decl : Declared g v t) : HasSort (s v) t := by
  cases decl with
  | input m => exact h.1 _ m
  | fresh m =>
    rw [eq] at m
    have aux {ts i u} (ok : Issued ts i u) (k : Program.SortedFresh s ts) :
        HasSort (s (.fresh u i)) u := by
      induction ok with
      | newest => exact k.1
      | prior _ ih => exact ih k.2
    exact aux m h.2

/-- Evaluation preserves sorts, conditional only on primitive and environment typing. -/
theorem evaluated {q t} (ok : Term g l q t) (model : Models g op)
    (vars : ∀ x u, l x = some u → HasSort (ρ.localVar x) u)
    (syms : ∀ v u, Declared g v u → HasSort (ρ.world v) u) :
    HasSort (q.eval op ρ) t := by
  induction ok with
  | val h => exact h
  | var m => exact vars _ _ m
  | sym m => exact syms _ _ m
  | op m _ ih => exact model _ _ _ m _ ih
  | tuple _ ih => exact .tuple ih
  | ctor i _ ih => exact .ctor i ih

/-- No future serial, undeclared input or unbound local influences evaluation. -/
theorem stable {q t} (ok : Term g l q t) (h : Agree g l ρ δ) :
    q.eval op ρ = q.eval op δ := by
  induction ok with
  | val => rfl
  | var m => exact h.2 _ _ m
  | sym m => exact h.1 _ _ m
  | op _ _ ih | ctor _ _ ih => simp only [Q.eval, ih]
  | tuple _ ih => simp only [Q.eval, funext ih]

/-- Support of the complete formula, including negated subterms. -/
theorem formula {p} (ok : Predicate g l p) (h : Agree g l ρ δ) :
    p.holds op ρ ↔ p.holds op δ := by
  induction p with
  | bot | top => rfl
  | atom q => exact iff_of_eq (congrArg (· = Const.bool true) (stable (op := op) ok h))
  | neg _ ih => exact not_congr (ih ok)
  | conj _ _ ih ik => exact and_congr (ih ok.1) (ik ok.2)
  | disj _ _ ih ik => exact or_congr (ih ok.1) (ik ok.2)

/-- Event-local bindings never leak out of their own qualifier. -/
theorem qualifier {p} (ok : Qualifier g p) (h : Agree g closed ρ δ) (e : Event) :
    p.test op ρ e ↔ p.test op δ e := by
  induction p with
  | atom f a b p =>
    obtain ⟨t, u, _, hp⟩ := ok
    apply and_congr_right
    intro _
    apply formula hp
    refine ⟨h.1, ?_⟩
    intro x ty m
    by_cases hb : x = b
    · simp [Env.bind, hb]
    by_cases ha : x = a
    · simp [Env.bind, ha]
    simp [bind, hb, ha, closed] at m
  | neg _ ih => exact not_congr (ih ok)
  | join _ _ ih ik => exact or_congr (ih ok.1) (ik ok.2)
  | meet _ _ ih ik => exact and_congr (ih ok.1) (ik ok.2)

/-- Boolean evaluation uses a constructor test even for terms of unknown sort.
This avoids assuming decidable equality for arbitrary environments. -/
@[expose] def decideFormula (ops : Ops) (env : Env) : Formula → Bool
  | .atom q => match q.eval ops env with
    | .bool true => true
    | _ => false
  | .bot => false
  | .top => true
  | .neg p => !decideFormula ops env p
  | .conj p q => decideFormula ops env p && decideFormula ops env q
  | .disj p q => decideFormula ops env p || decideFormula ops env q

/-- Exact agreement with the denotation in Definition 4.1. -/
theorem decision (p : Formula) :
    decideFormula op ρ p = true ↔ p.holds op ρ := by
  induction p with
  | atom q =>
    rw [decideFormula, Formula.holds]
    cases q.eval op ρ <;> simp
    rename_i b
    cases b <;> simp
  | neg p ih => simp [decideFormula, Formula.holds, ← ih]
  | _ => simp [decideFormula, Formula.holds, *]

/-- Evaluate a compound symbolic event at a given assignment and event. -/
@[expose] def decideEvent (ops : Ops) : Qual → Env → Event → Bool
  | .atom f a b p, env, e =>
    decide (e.fn = f) && decideFormula ops ((env.bind a e.arg).bind b e.ret) p
  | .neg p, env, e => !decideEvent ops p env e
  | .meet p q, env, e => decideEvent ops p env e && decideEvent ops q env e
  | .join p q, env, e => decideEvent ops p env e || decideEvent ops q env e

/-- The executable test agrees with the symbolic event. -/
theorem tested (q : Qual) (e : Event) :
    decideEvent op q ρ e = true ↔ q.test op ρ e := by
  induction q with
  | neg p ih => simp [decideEvent, Qual.test, ← ih]
  | _ => simp [decideEvent, Qual.test, decision, *]

/-- Check all atoms, including those beneath complement or repetition. -/
@[expose] def WellFormed (frame : Frame) : SFA Qual → Prop
  | .atom a => Qualifier frame a
  | .zero | .eps | .any => True
  | .neg r | .star r => WellFormed frame r
  | .seq r t | .meet r t | .alt r t | .diff r t => WellFormed frame r ∧ WellFormed frame t

/-- The SRE supplied to admit and append is closed over the stated frame.
Even changing all local program variables cannot affect its language. -/
theorem support {r : SFA Qual} (ok : WellFormed g r) (h : Agree g closed ρ δ) :
    (r.denote (decideEvent op)).lang ρ = (r.denote (decideEvent op)).lang δ := by
  induction r with
  | atom q =>
    funext w
    apply propext
    simp only [SFA.denote, RE.lang, tested, qualifier ok h]
  | zero | eps | any => rfl
  | star _ ih | neg _ ih => funext w; simp only [SFA.denote, RE.lang, ih ok]
  | seq _ _ ih ik | meet _ _ ih ik | alt _ _ ih ik | diff _ _ ih ik =>
    funext w
    simp only [SFA.denote, RE.lang, ih ok.1, ik ok.2]

/-- Closure applies through the concrete machine. A typed word is accepted
exactly when the computed append language contains its erasure under any
environment agreeing on the declared symbolic variables. -/
theorem append_iff {r : SFA Qual} (ok : WellFormed g r)
    {s : World} (h : Agree g closed ρ (Env.closed s))
    (w : List (Signature.Letter g.api)) :
    let t := r.denote (decideEvent op)
    Signature.Step g.api ⟨g.generated, .append t⟩
      (.append (Signature.restrict g.api (t.reindex Env.closed))) ⟨g.generated, .unit⟩ ∧
    (SFA.accepts (decideEvent op) ρ r (w.map Subtype.val) = true ↔
      (Signature.restrict g.api (t.reindex Env.closed)).lang s w) := by
  intro t
  refine ⟨Signature.Step.lift (Program.Step.append (r := t)), ?_⟩
  rw [SFA.accepts_iff, Signature.erase, RE.reindex_correct]
  exact iff_of_eq (congrFun (support (op := op) ok h) _)

/-- A future Boolean may evaluate to true under a raw valuation. This does
not make it a permitted test in an earlier scope. -/
theorem future (g : Frame) :
    ¬ Predicate g closed (.atom (.sym (.fresh .bool g.generated.length))) := by
  intro h
  cases h with
  | sym d => cases d with
    | fresh m => exact fresh _ _ m

/-- Bridge to the §6 stratified event table. -/
theorem stratified (q : Qual) (e : Event) :
    decideEvent op q ρ e = true ↔ Strat.test (q.stratify op) ρ e :=
  (tested q e).trans (Qual.stratify_correct ..).symm

/-- A qualifier receives typed bindings on the matching operation. -/
theorem local_sorts {e : Signature.Letter g.api} {a b : Nat} {t u : Ty}
    (sig : g.api e.val.fn = some (t, u)) (x : Nat) (v : Ty)
    (hx : bind (bind closed a t) b u x = some v) :
    HasSort (((ρ.bind a e.val.arg).bind b e.val.ret).localVar x) v := by
  obtain ⟨_, _, h, arg, ret⟩ := e.property
  rw [sig] at h
  cases h
  by_cases hb : x = b
  · simp [bind, hb] at hx
    subst v
    simpa [Env.bind, hb] using ret
  by_cases ha : x = a
  · simp only [bind, ite_eq_right hb, ite_eq_left ha, Option.some.injEq] at hx
    subst v
    simp only [Env.bind, ite_eq_right hb, ite_eq_left ha]
    exact arg
  simp [bind, closed, hb, ha] at hx

/-- A checked atomic event therefore evaluates its Boolean leaf at type
bool whenever the operation matches, without reading any default local. -/
theorem leaf {a b : Nat} {t u : Ty} {q : Q} {x : Program} {s : World}
    (e : Signature.Letter g.api) (sig : g.api e.val.fn = some (t, u))
    (hq : Term g (bind (bind closed a t) b u) q .bool) (model : Models g op)
    (hs : Program.Sorted g.inputs x s) (gen : g.generated = x.generated) :
    HasSort (q.eval op (((Env.closed s).bind a e.val.arg).bind b e.val.ret)) .bool :=
  evaluated hq model (local_sorts (e := e) sig) (fun _ _ d => sorted hs gen d)

/-- A Boolean API call whose result is true. Both event binders shadow
any ambient values. The example has a genuine typed event and evaluates
without any primitive interpretation assumptions. -/
theorem example_call (g : Frame) (sig : g.api 0 = some (.unit, .bool)) (ops : Ops) (s : World) :
    let r : SFA Qual := .atom (.atom 0 1 2 (.atom (.var 2)))
    let e : Signature.Letter g.api := ⟨⟨0, .unit, .bool true⟩, _, _, sig, .unit, .bool true⟩
    WellFormed g r ∧
    (Signature.restrict g.api ((r.denote (decideEvent ops)).reindex Env.closed)).lang s [e] := by
  intro r e
  have wf : WellFormed g r := ⟨_, _, sig, Term.var rfl⟩
  exact ⟨wf, (append_iff (op := ops) wf (s := s) (ρ := Env.closed s)
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ [e]).2.mp rfl⟩

end Scope

end Papers.derivative_guided_symbolic_execution
