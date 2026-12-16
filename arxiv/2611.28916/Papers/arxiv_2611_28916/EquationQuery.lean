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
    (cover : Covers (Front.Data.backend valid) m own join view) (test : Command)
    (old : Front.Valid γ Γ) (found : γ f.name = some cmd)
    (ext : e.specs = Front.insertSpec Γ f) (lemmas : Front.ValidLemmas e.lemmas)
    (v : Front.Verified e (asGuard
      (with_equations (Front.Data.good valid wf) src typed wfCalls ok) support cover test)
      f cmd ret) :
    Front.Valid γ e.specs :=
  Front.recursive_verification old found ext lemmas v

end Papers.arxiv_2611_28916.Check
