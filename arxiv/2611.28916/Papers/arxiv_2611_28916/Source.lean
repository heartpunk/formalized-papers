module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EquationQuery
public import Papers.arxiv_2611_28916.EncodeFree

public section

namespace Papers.arxiv_2611_28916.Check.Source

open Enc Front.Data
open scoped Classical

variable {D : Decl} {Ψ : Functions D}

/-- The result is raw until it leaves the expression. In particular a surrounding
tester must see a failing argument, even in the middle of a vector. -/
abbrev Code (D : Decl) (α : Type) := (Option α → Tree (Val D)) → Tree (Val D)

/-- Sequence operand computations in the order of List.mapM, stopping at failure. -/
@[expose] def vector : List (Code D V) → Code D (List V)
  | [], k => k (some [])
  | x :: xs, k => x fun
    | none => k none
    | some v => vector xs fun vs => k (vs.map (v :: ·))

/-- Pattern matching commits to the first hit, including a failing arm. -/
@[expose] def chooseArm (θ : Env) (v : V) :
    List (Enc.Pattern × (Env → Code D V)) → Code D V
  | [], k => k none
  | (p, body) :: bs, k => match p.bind θ v with
    | none => chooseArm θ v bs k
    | some η => body η k

/-- A call consults the source context by an explicit request. The placeholder
D.call is never used to construct a computation. -/
@[expose] noncomputable def request (D : Decl) (f : String) (ts : List Ty)
    (r : Option (List V)) : Code D V := fun k =>
  match r with
  | none => k none
  | some vs =>
    if Args D vs ts then
      match vs.mapM (checked D) with
      | none => k none
      | some xs => .ask f xs (fun a => k (a.map Subtype.val))
    else k none

/-- Interpret the actual source expression as a request tree before assuming
termination. Both the interpreter and the SMT encoder consume this syntax. -/
@[expose] noncomputable def compile (D : Decl) (θ : Env) : Expr → Code D V
  | .lit v => fun k => k (if HasType D v .dyn then some v else none)
  | .var x => fun k => k (θ x)
  | .un op e => fun k => compile D θ e fun r => k (r.bind op.eval)
  | .test e t => fun k => compile D θ e fun r => k (some (.bool (isType D r t)))
  | .isCtor e c => fun k => compile D θ e fun r => k (some (.bool (hasCtor r c)))
  | .bin op e a => fun k => compile D θ e fun
    | none => k none
    | some v => compile D θ a fun r => k (r.bind (op.eval v))
  | .app f es => fun k => match D.func f with
    | none => k none
    | some (ts, _) => vector (es.map (fun x => compile D θ x)) fun r => request D f ts r k
  | .ctor c es => fun k => match D.ctor c with
    | none => k none
    | some (ts, d) => vector (es.map (fun x => compile D θ x)) fun r =>
      k (r.bind fun vs => if Args D vs ts then some (.ctor d c vs) else none)
  | .list es => fun k => vector (es.map (fun x => compile D θ x)) fun r => k (r.map V.list)
  | .matchE e d bs => fun k => compile D θ e fun
    | none => k none
    | some v =>
      if HasType D v (.adt d) then
        chooseArm θ v (bs.map fun b => (b.1, fun η => compile D η b.2)) k
      else k none
termination_by e => sizeOf e
decreasing_by
  all_goals first | decreasing_tactic | skip
  all_goals
    rename_i h
    have := List.sizeOf_lt_of_mem h
    cases b
    simp at *
    omega

/-- Evaluation reaches the continuation with the specified result. Every
request there remains a direct request of the initial computation. -/
@[expose] def Continues (h : Valid Ψ) (x y : Tree (Val D)) : Prop :=
  Front.Data.eval h x = Front.Data.eval h y ∧
    ∀ c, Requests (expand Ψ) y c → Requests (expand Ψ) x c

variable {h : Valid Ψ} {x y z : Tree (Val D)} {θ : Env}

theorem Continues.same (h : Valid Ψ) (x : Tree (Val D)) : Continues h x x :=
  ⟨rfl, fun _ r => r⟩

theorem Continues.trans (a : Continues h x y) (b : Continues h y z) : Continues h x z :=
  ⟨a.1.trans b.1, fun c r => a.2 c (b.2 c r)⟩

theorem types (h : Valid Ψ) (v : V) (t : Ty) :
    HasType (backend h) v t ↔ HasType D v t :=
  ⟨type_transfer (D := backend h) (D' := D) rfl rfl,
    type_transfer (D := D) (D' := backend h) rfl rfl⟩

theorem args (h : Valid Ψ) (vs : List V) (ts : List Ty) :
    Args (backend h) vs ts ↔ Args D vs ts := by
  induction vs generalizing ts with
  | nil => constructor <;> intro a <;> cases a <;> exact .nil
  | cons v vs ih =>
    constructor
    · intro a
      cases a with
      | cons hv rest => exact .cons ((types h _ _).mp hv) ((ih _).mp rest)
    · intro a
      cases a with
      | cons hv rest => exact .cons ((types h _ _).mpr hv) ((ih _).mpr rest)

theorem vector_result (h : Valid Ψ) (es : List Expr)
    (ih : ∀ e ∈ es, ∀ k, Continues h (compile D θ e k) (k (Enc.eval (backend h) θ e)))
    (k : Option (List V) → Tree (Val D)) :
    Continues h (vector (es.map (compile D θ)) k) (k (es.mapM (Enc.eval (backend h) θ))) := by
  induction es generalizing k with
  | nil => exact .same _ _
  | cons e es tail =>
    rw [List.map_cons, vector, List.mapM_cons]
    apply (ih e (.head _) _).trans
    cases Enc.eval (backend h) θ e with
    | none => exact .same _ _
    | some v =>
      apply (tail (fun a m => ih a (.tail _ m)) (fun r => k (r.map (v :: ·)))).trans
      cases es.mapM (Enc.eval (backend h) θ) <;> exact .same _ _

theorem arm_result (h : Valid Ψ) (v : V) (bs : List (Enc.Pattern × Expr))
    (ih : ∀ b ∈ bs, ∀ η k, Continues h (compile D η b.2 k) (k (Enc.eval (backend h) η b.2)))
    (k : Option V → Tree (Val D)) :
    Continues h (chooseArm θ v (bs.map fun b => (b.1, fun η => compile D η b.2)) k)
      (k (Enc.select θ v (bs.map fun b => (b.1, fun η => Enc.eval (backend h) η b.2)))) := by
  induction bs with
  | nil => exact .same _ _
  | cons b bs tail =>
    simp only [List.map_cons, chooseArm, Enc.select]
    cases b.1.bind θ v with
    | none => exact tail (fun a m => ih a (.tail _ m))
    | some η => exact ih b (.head _) η k

theorem result (h : Valid Ψ) (e : Expr) (k : Option V → Tree (Val D)) :
    Continues h (compile D θ e k) (k (Enc.eval (backend h) θ e)) := by
  induction e using fv.induct generalizing θ k with
  | case1 =>
    simp only [compile, Enc.eval, types h]
    exact .same _ _
  | case2 => rw [compile, Enc.eval]; exact .same _ _
  | case3 _ _ ih | case5 _ _ ih =>
    rw [compile, Enc.eval]
    exact ih _
  | case4 e t ih =>
    rw [compile, Enc.eval]
    have same : ∀ r, isType (backend h) r t = isType D r t := by
      intro r
      simp only [isType, types h]
    rw [same]
    exact ih _
  | case6 op e a left right =>
    rw [compile, Enc.eval]
    apply (left _).trans
    cases Enc.eval (backend h) θ e with
    | none => exact .same _ _
    | some v => exact right (fun r => k (r.bind (op.eval v)))
  | case7 f es ih =>
    rw [compile, Enc.eval, show (backend h).func = D.func from rfl]
    cases D.func f with
    | none => exact .same _ _
    | some sig =>
      rcases sig with ⟨ts, t⟩
      apply (vector_result h es (fun a m => ih a m) _).trans
      cases es.mapM (Enc.eval (backend h) θ) with
      | none => exact .same _ _
      | some vs =>
        simp only [request, Bind.bind, Option.bind_some, args h]
        split
        · change Continues h _ (k (denote h f vs))
          unfold denote
          cases vs.mapM (checked D) with
          | none => exact .same _ _
          | some xs =>
            exact ⟨eval_eq h (.ask f xs _), fun _ r => .later (eval_spec h _) r⟩
        · exact .same _ _
  | case8 c es ih =>
    rw [compile, Enc.eval, show (backend h).ctor = D.ctor from rfl]
    cases D.ctor c with
    | none => exact .same _ _
    | some sig =>
      rcases sig with ⟨ts, d⟩
      apply (vector_result h es (fun a m => ih a m) _).trans
      simp only [Bind.bind, Option.bind_some, args h]
      exact .same _ _
  | case9 es ih =>
    rw [compile, Enc.eval]
    apply (vector_result h es (fun a m => ih a m) _).trans
    cases es.mapM (Enc.eval (backend h) θ) <;> exact .same _ _
  | case10 e d bs scrut arms =>
    rw [compile, Enc.eval]
    apply (scrut _).trans
    cases Enc.eval (backend h) θ e with
    | none => exact .same _ _
    | some v =>
      simp only [Bind.bind, Option.bind_some, types h]
      split
      · exact arm_result h v bs (fun b m η k => arms b m (θ := η) k) k
      · exact .same _ _

theorem reached (h : Valid Ψ) {es : List Expr} {e : Expr} {c}
    (visit : Visit (backend h) θ es e)
    (req : ∀ k, Requests (expand Ψ) (compile D θ e k) c)
    (k : Option (List V) → Tree (Val D)) :
    Requests (expand Ψ) (vector (es.map (compile D θ)) k) c := by
  induction visit generalizing k with
  | head => rw [List.map_cons, vector]; exact req _
  | tail ev _ ih =>
    rw [List.map_cons, vector]
    apply (result h _ _).2
    rw [ev]
    exact ih req _

theorem chosen_request {bs : List (Enc.Pattern × Expr)} {η : Env} {e : Expr} {v : V}
    {c} (hit : Chosen θ v bs η e) (k : Option V → Tree (Val D))
    (req : Requests (expand Ψ) (compile D η e k) c) :
    Requests (expand Ψ) (chooseArm θ v
      (bs.map fun b => (b.1, fun ρ => compile D ρ b.2)) k) c := by
  induction hit with
  | hit eq => simp only [List.map_cons, chooseArm, eq]; exact req
  | skip eq _ ih => simp only [List.map_cons, chooseArm, eq]; exact ih req

theorem uses_request (h : Valid Ψ) {f : String} {ts : List Ty} {t : Ty}
    {e : Expr} {vs : List V} {xs : List (Val D)}
    (decl : D.func f = some (ts, t)) (typed : Args D vs ts)
    (check : vs.mapM (checked D) = some xs)
    (use : Uses (backend h) θ e f vs) (k : Option V → Tree (Val D)) :
    Requests (expand Ψ) (compile D θ e k) (f, xs) := by
  induction use generalizing k with
  | @call θ f es vs ev =>
    rw [compile, decl]
    apply (vector_result h es (fun a _ => result h a) _).2
    rw [ev]
    simp only [request, ite_eq_left typed, check]
    exact .here
  | un _ ih | left _ ih | test _ ih | tester _ ih | scrut _ ih =>
    rw [compile]
    exact ih decl typed check _
  | right ev _ ih =>
    rw [compile]
    apply (result h _ _).2
    rw [ev]
    exact ih decl typed check _
  | app fn visit _ ih | ctor fn visit _ ih =>
    rw [compile]
    simp only [backend] at fn
    rw [fn]
    exact reached h visit (ih decl typed check) _
  | list visit _ ih =>
    rw [compile]
    exact reached h visit (ih decl typed check) _
  | arm ev ty hit _ ih =>
    rw [compile]
    apply (result h _ _).2
    rw [ev]
    simp only [ite_eq_left ((types h _ _).mp ty)]
    exact chosen_request hit _ (ih decl typed check _)

/-- Reuse the source evaluator's bindings and checked value boundary. -/
@[expose] def raw (ρ : Front.Data.Bindings D) : Env := fun x => (ρ x).map Subtype.val

/-- Return a checked source value or propagate failure at the function boundary. -/
@[expose] noncomputable def finish (D : Decl) (r : Option V) : Tree (Val D) :=
  .done (r.bind (checked D))

/-- One syntax for both the source implementation and the equations. -/
@[expose] noncomputable def function (D : Decl) (d : SMT.Definition)
    (ts : List Ty) (t : Ty) : Func D where
  params := d.names.zip ts
  result := t
  pre ρ _ := compile D (raw ρ) d.pre (finish D)
  body ρ _ := compile D (raw ρ) d.body (finish D)

/-- Compile exactly the functions declared in the source signature. -/
@[expose] noncomputable def source (D : Decl) (F : String → SMT.Definition) : Functions D :=
  fun f => (D.func f).map fun p => function D (F f) p.1 p.2

variable {F : String → SMT.Definition}

/-- The same list of formal parameters occurs in the source and signature (§4.4). -/
@[expose] def Arity (D : Decl) (F : String → SMT.Definition) : Prop :=
  ∀ f ts t, D.func f = some (ts, t) → (F f).names.length = ts.length

theorem zip_params (ns : List String) (ts : List Ty) (len : ns.length = ts.length) :
    (ns.zip ts).map Prod.fst = ns ∧ (ns.zip ts).map Prod.snd = ts := by
  induction ns generalizing ts with
  | nil => cases ts <;> simp_all
  | cons n ns ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨a, b⟩ := ih ts (Nat.succ.inj len)
      simp [a, b]

theorem bind_raw (ns : List String) (xs : List (Val D)) :
    raw (update empty ns xs) = bindMany (fun _ => none) ns (xs.map Subtype.val) := by
  funext x
  induction ns generalizing xs with
  | nil => cases xs <;> rfl
  | cons n ns ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      by_cases eq : x = n
      · subst x
        simp [raw, update, bindMany]
      · specialize ih ys
        simp [raw, update, bindMany, eq] at ih ⊢
        simpa only [List.lookup, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true,
          ↓reduceIte] using ih

theorem checked_args {ts : List Ty} {vs : List V} (a : Args D vs ts) :
    ∃ xs : List (Val D), vs.mapM (checked D) = some xs ∧ xs.map Subtype.val = vs := by
  induction vs generalizing ts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    cases a with
    | cons hv rest =>
      obtain ⟨xs, _, rfl⟩ := ih rest
      let ys : List (Val D) := ⟨v, .dyn hv⟩ :: xs
      exact ⟨ys, checked_fields ys, rfl⟩

theorem finish_iff (h : Valid Ψ) (e : Expr) (v : Val D) :
    Eval (expand Ψ) (compile D θ e (finish D)) (some v) ↔
      Enc.eval (backend h) θ e = some v.val := by
  rw [← eval_iff h, (result h _ _).1, finish, eval_eq]
  constructor
  · intro eq
    obtain ⟨u, hu, check⟩ := Option.bind_eq_some_iff.mp eq
    unfold checked at check
    split at check
    · cases check
      exact hu
    · contradiction
  · intro eq
    rw [eq]
    exact checked_val v

theorem function_bind (d : SMT.Definition) (ts : List Ty) (t : Ty)
    (len : d.names.length = ts.length) (xs : List (Val D)) :
    raw ((function D d ts t).bind xs) = SMT.parameters d (xs.map Subtype.val) := by
  unfold Func.bind
  rw [bind_raw]
  change bindMany _ ((d.names.zip ts).map Prod.fst) _ = _
  rw [(zip_params _ _ len).1]
  rfl

theorem denotes (h : Valid (source D F)) (arity : Arity D F) :
    SMT.Denotes (backend h) F := by
  intro f ts t decl vs ha
  change D.func f = some (ts, t) at decl
  have a := (args h _ _).mp ha
  obtain ⟨xs, chk, rfl⟩ := checked_args a
  have len := arity f ts t decl
  have fn : source D F f = some (function D (F f) ts t) := by simp [source, decl]
  have typed : Args D (xs.map Subtype.val) ((function D (F f) ts t).params.map Prod.snd) := by
    rw [function, (zip_params _ _ len).2]
    exact a
  have bind := function_bind (F f) ts t len xs
  constructor
  · rw [admissible h]
    constructor
    · intro ok
      refine ⟨_, xs, fn, chk, typed, ?_⟩
      unfold Func.guard
      change Eval _ (compile D (raw _) (F f).pre _) _
      rw [bind, finish_iff h]
      exact ok
    · rintro ⟨g, ys, hg, hy, _, guard⟩
      cases Option.some.inj (fn.symm.trans hg)
      cases Option.some.inj (chk.symm.trans hy)
      unfold Func.guard at guard
      change Eval _ (compile D (raw _) (F f).pre _) _ at guard
      rw [bind, finish_iff h] at guard
      exact guard
  · intro v call
    obtain ⟨g, ys, y, hg, hy, _, _, body, _, rfl⟩ := (call_iff h _ _ _).mp call
    cases Option.some.inj (fn.symm.trans hg)
    cases Option.some.inj (chk.symm.trans hy)
    unfold Func.actual at body
    change Eval _ (compile D (raw _) (F f).body _) _ at body
    rw [bind, finish_iff h] at body
    exact body

/-- A request made before returning survives the addition of a continuation. -/
theorem first_request {ψ : Expand (Val D)} {c} {k : Option (Val D) → Tree (Val D)}
    (req : Requests ψ x c) : Requests ψ (x.thenDo k) c := by
  induction req with
  | here => exact .here
  | later ev _ ih => exact .later ev ih

/-- A request made after returning follows the evaluated branch. -/
theorem next_request {ψ : Expand (Val D)} {c} {k : Option (Val D) → Tree (Val D)}
    {r : Option (Val D)} (ev : Eval ψ x r) (req : Requests ψ (k r) c) :
    Requests ψ (x.thenDo k) c := by
  induction ev with
  | done => exact req
  | ask a _ _ ih => exact .later a (ih req)

/-- Every dependency of an emitted equation is a direct source request.
The precondition runs unconditionally. An enabled call evaluates the body. -/
theorem correspondence (h : Valid (source D F)) (arity : Arity D F)
    (b a : String × List V) (edge : SMT.Dependency (backend h) F b a) :
    ∃ xs ys, a.2.mapM (checked D) = some xs ∧ b.2.mapM (checked D) = some ys ∧
      Requests (expand (source D F)) (expand (source D F) a.1 xs) (b.1, ys) := by
  obtain ⟨ts, t, us, u, decl, av, callee, bv, edge⟩ := edge
  change D.func a.1 = some (ts, t) at decl
  change D.func b.1 = some (us, u) at callee
  have aa := (args h _ _).mp av
  have ba := (args h _ _).mp bv
  obtain ⟨xs, chk, eq⟩ := checked_args aa
  obtain ⟨ys, check, _⟩ := checked_args ba
  refine ⟨xs, ys, chk, check, ?_⟩
  have len := arity a.1 ts t decl
  let g := function D (F a.1) ts t
  have fn : source D F a.1 = some g := by simp [source, decl, g]
  have typed : Args D (xs.map Subtype.val) (g.params.map Prod.snd) := by
    change Args D _ (((F a.1).names.zip ts).map Prod.snd)
    rw [eq, (zip_params _ _ len).2]
    exact aa
  have bind : raw (g.bind xs) = SMT.parameters (F a.1) a.2 :=
    (function_bind _ _ _ len xs).trans (congrArg _ eq)
  rw [expand_eq fn typed, Func.unfoldAt]
  rcases edge with pre | ⟨enabled, body⟩
  · apply first_request
    change Requests _ (compile D (raw (g.bind xs)) (F a.1).pre (finish D)) _
    rw [bind]
    exact uses_request h callee ba check pre _
  · obtain ⟨f, zs, found, hz, _, ev⟩ := (admissible h _ _).mp enabled
    cases Option.some.inj (fn.symm.trans found)
    cases Option.some.inj (chk.symm.trans hz)
    apply next_request ev
    rw [Func.enter, ite_eq_left rfl]
    apply first_request
    change Requests _ (compile D (raw (g.bind xs)) (F a.1).body (finish D)) _
    rw [bind]
    exact uses_request h callee ba check body _

/-- The induction order is derived from source validity on the same syntax. -/
theorem wellFounded (h : Valid (source D F)) (arity : Arity D F) :
    WellFounded (SMT.Dependency (backend h) F) :=
  dependency_of_requests h (correspondence h arity)

/-- Converse for genuine translations. No denotation, dependency or correspondence
premise remains. The validity condition is the source condition of §4.4. -/
theorem satisfies (h : Valid (source D F)) (wf : WellFormed (source D F))
    (arity : Arity D F) {A : Model} (gen : SMT.Generated (backend h) F A) :
    Satisfies (backend h) A :=
  gen.satisfies (good h wf) (denotes h arity) (wellFounded h arity)

variable {R H M P : Type} {B : SMT.Reals R} {T : Ctx} {e : Expr} {p : Packet}
  {solve : Query → Answer} {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M}
  {view : View M H P}

/-- An inhabited generated model, even for recursive source definitions. -/
theorem model (h : Valid (source D F)) (wf : WellFormed (source D F))
    (arity : Arity D F) (typed : SMT.ConsistentDefinitions (backend h) F) :
    ∃ A, SMT.Theory (backend h) A ∧ SMT.Generated (backend h) F A :=
  SMT.model_equations (good h wf) (denotes h arity) typed

/-- Both directions for the emitted query on the source definitions. -/
theorem query_iff (h : Valid (source D F)) (wf : WellFormed (source D F))
    (arity : Arity D F) (typed : SMT.ConsistentDefinitions (backend h) F)
    (hp : encodeAs (backend h) T e .bool = some p) :
    Sat (backend h) T e ↔ WithEquations B (backend h) F ⟨T, fv e, p⟩ :=
  equations_iff B (good h wf) (denotes h arity) typed (wellFounded h arity) hp

/-- From the source definitions to the external contract. Only the source
validity and typing conditions are needed for logical functions. -/
theorem verify {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)}
    {cmd : Front.Cmd Env (List (String × V) × M)}
    {e : Front.Engine Env (List (String × V) × M)}
    {signatures : String → Option (Signature M)} {a : Signature M} {q : Contract M}
    {name : String} (signature : signatures name = some a) (unique : q.logical.Nodup)
    (arity : q.logical.length = a.params.length)
    (valid : Valid (source D F)) (wf : WellFormed (source D F)) (formal : Arity D F)
    (typed : SMT.ConsistentDefinitions (backend valid) F)
    (ok : Compliant (Query.sorted (backend valid))
      (WithEquations B (backend valid) F) solve)
    (support : SupportsOX (backend valid) m)
    (cover : Covers (backend valid) m own join view) {returns : Returns M}
    (old : Front.Valid γ Γ) (found : γ name = some cmd)
    (ext : e.specs = Front.insertSpec Γ (successSpec name a q))
    (lemmas : Front.ValidLemmas e.lemmas)
    (v : Checked (checkSat (backend valid) solve) view returns e
      (asGuard (with_equations (good valid wf) (denotes valid formal) typed
        (wellFounded valid formal) ok) support cover .state) (successSpec name a q) cmd)
    (link : ReturnCoverage (backend valid) returns e
      (asGuard (with_equations (good valid wf) (denotes valid formal) typed
        (wellFounded valid formal) ok) support cover .state)
      (successSpec name a q) cmd (fun s => a.ret s.1)) :
    External γ signatures name q true := by
  exact Check.verify_external signature unique arity valid wf (denotes valid formal) typed
    (correspondence valid formal) ok support cover old found ext lemmas v link


end Papers.arxiv_2611_28916.Check.Source
