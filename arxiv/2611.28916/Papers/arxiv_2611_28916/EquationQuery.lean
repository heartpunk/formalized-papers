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

public import Papers.arxiv_2611_28916.EndToEnd
public import Papers.arxiv_2611_28916.SMTConverse

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

variable {D : Decl} {F : String → SMT.Definition} {R : Type} {B : SMT.Reals R}
  {T : Ctx} {e : Expr} {p : Packet} {solve : Query → Answer}

/-- Query with exactly the generated logical equations in place of semantic
agreement with the source functions. The model may choose arbitrary fallback values. -/
@[expose] def WithEquations (B : SMT.Reals R) (D : Decl) (F : String → SMT.Definition)
    (q : Query) : Prop :=
  ∃ A gs, SMT.Generated D F A ∧ SMT.GroundGuards B D q.types q.names gs ∧
    let η := restrict q.types q.names (SMT.values B D q.types gs) .absent
    Passes D A η q.terms ∧ Term.run D A η q.terms.body = .rep (.bool true)

/-- Both directions of §6.6 for the generated equations. For OX, construct a
model satisfying the equations. For UX, any such model suffices by induction
on the dependencies of the recursive source presentation. -/
theorem equations_iff (B : SMT.Reals R) (hd : Good D) (src : SMT.Denotes D F)
    (typed : SMT.ConsistentDefinitions D F) (wf : WellFounded (SMT.Dependency D F))
    (hp : encodeAs D T e .bool = some p) :
    Sat D T e ↔ WithEquations B D F ⟨T, fv e, p⟩ := by
  constructor
  · intro h
    obtain ⟨A, gs, theory, g, yes⟩ :=
      (SMT.ground_sat_iff B D _).mpr ((encoded_iff (encoding hd) hp).mp h)
    exact ⟨A, gs, theory.generated hd src typed, g, yes⟩
  · rintro ⟨A, gs, gen, guarded, yes⟩
    obtain ⟨g, rest⟩ := restricted ((SMT.ground_guards_iff B gs).mp guarded)
    obtain ⟨θ, ht, hl, agree⟩ := to_source g rest
    exact ⟨θ, hl, ht, (Enc.bool_iff hd (gen.satisfies hd src wf) ht hl agree hp).mpr yes⟩

/-- The solver need only respect the generated equations. In particular no
agreement with a preselected interpretation of recursive calls is assumed. -/
theorem with_equations (hd : Good D) (src : SMT.Denotes D F)
    (typed : SMT.ConsistentDefinitions D F) (wf : WellFounded (SMT.Dependency D F))
    (solver : Compliant (Query.sorted D) (WithEquations B D F) solve) :
    Reliable D (checkSat D solve) := by
  intro T e
  refine decide_sound solver (rejected hd) ?_
  intro q ok h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have ctx : ContextWF D T := Classical.byContradiction fun bad => ok (.inr bad)
  exact ⟨⟨ctx, sorted_as hd ctx (by trivial : Wf D .bool) hp⟩,
    equations_iff B hd src typed wf hp⟩

variable {Ψ : Front.Data.Functions D}
  {H M P : Type} {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M}
  {view : View M H P}

/-- Symbolic evaluation of the return expression on an output path. -/
abbrev Returns (M : Type) := Front.Path Env (List (String × V) × M) → Expr → Prop

/-- A.3 quantifies over all evaluations, including the vacuous case of none.
The internal post represents the return substitution extensionally. -/
@[expose] def Checked (check : Checker) (view : View M H P) (returns : Returns M)
    (e : Front.Engine Env (List (String × V) × M))
    (g : Front.Guard Env (List (String × V) × M))
    (f : Front.Spec Env (List (String × V) × M))
    (cmd : Front.Cmd Env (List (String × V) × M)) : Prop :=
  ∀ k flag u, Front.Exec e cmd (Front.start e.resources f) k flag u → g.keep u →
    k = .ok ∧ ∀ x, returns u x →
      (∃ s, view u = some s ∧ entails check s (.test x .dyn)) ∧
      Front.Discharged e.resources g u (f.post .ok)

/-- The bridge needs a return expression representing each retained output.
This separate premise prevents vacuity in the universal rule. -/
@[expose] def ReturnCoverage (D : Decl) (returns : Returns M)
    (e : Front.Engine Env (List (String × V) × M))
    (g : Front.Guard Env (List (String × V) × M))
    (f : Front.Spec Env (List (String × V) × M))
    (cmd : Front.Cmd Env (List (String × V) × M))
    (ret : Front.Return (List (String × V) × M) V) : Prop :=
  ∀ k flag u, Front.Exec e cmd (Front.start e.resources f) k flag u → g.keep u →
    ∃ x, returns u x ∧ ∀ θ b, u θ b → ret b = Enc.eval D θ x

/-- Discharge semantic return definedness using the two solver obligations. -/
theorem Checked.verified {check : Checker} {returns : Returns M} {e g f cmd ret}
    (sound : Reliable D check) (cover : Covers D m own join view)
    (v : Checked check view returns e g f cmd)
    (link : ReturnCoverage D returns e g f cmd ret) : Front.Verified e g f cmd ret := by
  intro k flag u run keep
  obtain ⟨x, hx, repr⟩ := link k flag u run keep
  obtain ⟨ok, all⟩ := v k flag u run keep
  obtain ⟨⟨s, hs, query⟩, done⟩ := all x hx
  refine ⟨ok, ?_, done⟩
  intro θ b h
  obtain ⟨w, hw, _⟩ := membership.mp (entails_sound sound query (cover u s hs θ b h))
  rw [repr θ b h, hw]
  rfl

/-- Instantiate recursive verification using solver compliance for the emitted
equations. This combines the source termination and typing premises, functional
induction, state queries and the independent depth induction for program calls. -/
theorem verify_with_equations {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)}
    {f : Front.Spec Env (List (String × V) × M)}
    {cmd : Front.Cmd Env (List (String × V) × M)}
    {e : Front.Engine Env (List (String × V) × M)}
    {ret : Front.Return (List (String × V) × M) V}
    (valid : Front.Data.Valid Ψ) (wf : Front.Data.WellFormed Ψ)
    (src : SMT.Denotes (Front.Data.backend valid) F)
    (typed : SMT.ConsistentDefinitions (Front.Data.backend valid) F)
    (wfCalls : WellFounded (SMT.Dependency (Front.Data.backend valid) F))
    (ok : Compliant (Query.sorted (Front.Data.backend valid))
      (WithEquations B (Front.Data.backend valid) F) solve)
    (support : SupportsOX (Front.Data.backend valid) m)
    (cover : Covers (Front.Data.backend valid) m own join view) {returns : Returns M}
    (old : Front.Valid γ Γ) (found : γ f.name = some cmd)
    (ext : e.specs = Front.insertSpec Γ f) (lemmas : Front.ValidLemmas e.lemmas)
    (v : Checked (checkSat (Front.Data.backend valid) solve) view returns e
      (asGuard (with_equations (Front.Data.good valid wf) src typed wfCalls ok)
        support cover .state) f cmd)
    (link : ReturnCoverage (Front.Data.backend valid) returns e
      (asGuard (with_equations (Front.Data.good valid wf) src typed wfCalls ok)
        support cover .state) f cmd ret) :
    Front.Valid γ e.specs :=
  Front.recursive_verification old found ext lemmas
    (v.verified (with_equations (Front.Data.good valid wf) src typed wfCalls ok) cover link)

/-- Appendix A.1. External assertions cannot read the internal program store. -/
structure Contract (M : Type) where
  /-- Logical parameters in declaration order. -/
  logical : List String
  /-- Heap precondition. -/
  pre : Front.Path Env M
  /-- Only the projected return value or error is visible. -/
  post : Front.Posts Env (V × M)

/-- The implementation metadata erased by the generic command semantics. -/
structure Signature (M : Type) where
  /-- Formal program parameters. -/
  params : List String
  /-- Body variables. -/
  locals : List String
  /-- Evaluation of the implementation's return expression. -/
  ret : List (String × V) → Option V

/-- Bind actual values and initialize non-parameter locals to null. -/
@[expose] def entryPath (a : Signature M) (q : Contract M) :
    Front.Path Env (List (String × V) × M) :=
  fun θ b => q.pre θ b.2 ∧ ∃ vs, q.logical.mapM θ = some vs ∧
    b.1 = a.params.zip vs ++
      (a.locals.filter (fun x => x ∉ a.params)).map (fun x => (x, V.null))

/-- Existential closure hides every local, including the return expression inputs. -/
@[expose] def project (a : Signature M) (Q : Front.Posts Env (List (String × V) × M))
    (k : Front.Outcome) (θ : Env) (v : V) (μ : M) : Prop :=
  ∃ s, Q k θ (s, μ) ∧
    (if k = .ok then a.ret s else s.lookup "err") = some v

/-- Appendix A.1. Implementation lookup returns both the signature and body.
Internal posts imply external posts for OX. UX reverses that implication. -/
@[expose] def External (γ : Front.Impl Env (List (String × V) × M))
    (signatures : String → Option (Signature M)) (name : String) (q : Contract M)
    (ox : Bool) : Prop :=
  ∃ a c, signatures name = some a ∧ γ name = some c ∧
    q.logical.Nodup ∧ q.logical.length = a.params.length ∧
    ∃ Q, if ox then
      Front.SL γ none (entryPath a q) c Q ∧
        ∀ k, k = .ok ∨ k = .err → ∀ θ v μ, project a Q k θ v μ → q.post k θ (v, μ)
    else
      Front.ISL γ (entryPath a q) c Q ∧
        ∀ k, k = .ok ∨ k = .err → ∀ θ v μ, q.post k θ (v, μ) → project a Q k θ v μ

/-- Export a verified internal specification through the OX projection. -/
theorem external_ox {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)} {f : Front.Spec Env (List (String × V) × M)}
    {signatures : String → Option (Signature M)} {a : Signature M} {q : Contract M}
    (valid : Front.Valid γ Γ) (member : Γ f) (found : signatures f.name = some a)
    (unique : q.logical.Nodup) (arity : q.logical.length = a.params.length)
    (entry : f.pre = entryPath a q)
    (exit : ∀ k, k = .ok ∨ k = .err → ∀ θ v μ, project a f.post k θ v μ → q.post k θ (v, μ)) :
    External γ signatures f.name q true := by
  obtain ⟨c, hc, sl⟩ := valid f member
  rw [entry] at sl
  refine ⟨a, c, found, hc, unique, arity, f.post, ?_⟩
  simp only [ite_true]
  exact ⟨sl, exit⟩

/-- Internalize the single-success specification of Appendix A.3. The
postcondition reads the actual return expression and only the external heap. -/
@[expose] def successSpec (name : String) (a : Signature M) (q : Contract M) :
    Front.Spec Env (List (String × V) × M) :=
  ⟨name, entryPath a q, Front.bindReturn (fun s => a.ret s.1)
    (fun θ v s => q.post .ok θ (v, s.2)), false, false⟩

/-- Exporting this internalization needs no user-supplied projection lemma. -/
theorem success_external {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)}
    {signatures : String → Option (Signature M)} {a : Signature M} {q : Contract M}
    {name : String} (valid : Front.Valid γ Γ) (member : Γ (successSpec name a q))
    (found : signatures name = some a) (unique : q.logical.Nodup)
    (arity : q.logical.length = a.params.length) : External γ signatures name q true := by
  apply external_ox valid member found unique arity rfl
  rintro k _ θ v μ ⟨s, ⟨rfl, w, hw, post⟩, eq⟩
  change a.ret s = some w at hw
  change a.ret s = some v at eq
  cases Option.some.inj (hw.symm.trans eq)
  exact post

open Front.Data in
/-- The missing translation obligation is local: each syntactic dependency
must be requested in the caller's actual unfolding. No induction premise is
required for the source trees, whose evaluations are finite by §4.4. -/
theorem dependency_of_requests (valid : Front.Data.Valid Ψ)
    (link : ∀ b a, SMT.Dependency (backend valid) F b a →
      ∃ xs ys, a.2.mapM (checked D) = some xs ∧ b.2.mapM (checked D) = some ys ∧
        Requests (expand Ψ) (expand Ψ a.1 xs) (b.1, ys)) :
    WellFounded (SMT.Dependency (backend valid) F) := by
  have acc : ∀ c : String × List (Front.Data.Val D), ∀ a : String × List V,
      a.1 = c.1 → a.2.mapM (checked D) = some c.2 →
      Acc (SMT.Dependency (backend valid) F) a := by
    intro c
    induction c using (requests_wf (terminates_call valid)).induction with
    | h c ih =>
      intro a name args
      constructor
      intro b edge
      obtain ⟨xs, ys, hx, hy, req⟩ := link b a edge
      cases Option.some.inj (hx.symm.trans args)
      rw [name] at req
      exact ih (b.1, ys) req b rfl hy
  constructor
  intro a
  constructor
  intro b edge
  obtain ⟨_, ys, _, hy, _⟩ := link b a edge
  exact acc (b.1, ys) b rfl hy

/-- A.3 to A.1 for a success contract, with the declaration and return
expression shared by initialization, checking, projection and external validity. -/
theorem verify_external {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)}
    {cmd : Front.Cmd Env (List (String × V) × M)}
    {e : Front.Engine Env (List (String × V) × M)}
    {signatures : String → Option (Signature M)} {a : Signature M} {q : Contract M}
    {name : String} (signature : signatures name = some a) (unique : q.logical.Nodup)
    (arity : q.logical.length = a.params.length)
    (valid : Front.Data.Valid Ψ) (wf : Front.Data.WellFormed Ψ)
    (src : SMT.Denotes (Front.Data.backend valid) F)
    (typed : SMT.ConsistentDefinitions (Front.Data.backend valid) F)
    (calls : ∀ b c, SMT.Dependency (Front.Data.backend valid) F b c →
      ∃ xs ys, c.2.mapM (Front.Data.checked D) = some xs ∧
        b.2.mapM (Front.Data.checked D) = some ys ∧
        Front.Data.Requests (Front.Data.expand Ψ) (Front.Data.expand Ψ c.1 xs) (b.1, ys))
    (ok : Compliant (Query.sorted (Front.Data.backend valid))
      (WithEquations B (Front.Data.backend valid) F) solve)
    (support : SupportsOX (Front.Data.backend valid) m)
    (cover : Covers (Front.Data.backend valid) m own join view) {returns : Returns M}
    (old : Front.Valid γ Γ) (found : γ name = some cmd)
    (ext : e.specs = Front.insertSpec Γ (successSpec name a q))
    (lemmas : Front.ValidLemmas e.lemmas)
    (v : Checked (checkSat (Front.Data.backend valid) solve) view returns e
      (asGuard (with_equations (Front.Data.good valid wf) src typed
        (dependency_of_requests valid calls) ok) support cover .state) (successSpec name a q) cmd)
    (link : ReturnCoverage (Front.Data.backend valid) returns e
      (asGuard (with_equations (Front.Data.good valid wf) src typed
        (dependency_of_requests valid calls) ok) support cover .state)
      (successSpec name a q) cmd (fun s => a.ret s.1)) :
    External γ signatures name q true := by
  have internal := verify_with_equations (f := successSpec name a q) valid wf src typed
    (dependency_of_requests valid calls) ok support cover old found ext lemmas v link
  exact success_external internal (by rw [ext]; exact Or.inr rfl) signature unique arity

end Papers.arxiv_2611_28916.Check
