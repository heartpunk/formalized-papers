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

public import Papers.arxiv_2611_28916.GhostCheck
public import Papers.arxiv_2611_28916.FrontVerify
public import Papers.arxiv_2611_28916.FrontDataBridge
public import Papers.arxiv_2611_28916.EncodeSound
public import Papers.arxiv_2611_28916.EncodeTyping
public import Papers.arxiv_2611_28916.SMTBackground

public section

namespace Papers.arxiv_2611_28916.Check

open Enc

variable {D : Decl} {Ψ : Front.Data.Functions D} {solve : Query → Answer}
  {H M P R : Type} {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M}
  {view : View M H P} {B : SMT.Reals R}

/-- Boolean specialization of the two directions of Theorem 6.3. -/
theorem encoding (hd : Good D) : BooleanEncoding D := by
  intro A T θ ρ e p hm ht hl agree h
  exact Enc.bool_iff hd hm ht hl agree h

/-- Theorem 6.6, with all internal encoder and query obligations discharged. -/
theorem reliable (hd : Good D) (ok : SolverOK D solve) :
    Reliable D (checkSat D solve) :=
  of_encoding hd (encoding hd) ok

/-- Discharge function typing from the source definitions. Solver compliance is
stated on guarded, ground values, before normalization to target circuits. -/
theorem from_functions (valid : Front.Data.Valid Ψ) (wf : Front.Data.WellFormed Ψ)
    (ok : Compliant (Query.sorted (Front.Data.backend valid))
      (SMT.GroundSat B (Front.Data.backend valid)) solve) :
    Reliable (Front.Data.backend valid) (checkSat (Front.Data.backend valid) solve) :=
  reliable (Front.Data.good valid wf) (SMT.compliant ok)

/-- Combine §§3–6. A solver check at either granularity can guard the recursive
verification rule. The view need only cover each materialized path, and the memory
must supply its implicit constraints. The old contracts and lemmas remain premises. -/
theorem verify_with_solver {γ : Front.Impl Env (List (String × V) × M)}
    {Γ : Front.Specs Env (List (String × V) × M)}
    {f : Front.Spec Env (List (String × V) × M)}
    {cmd : Front.Cmd Env (List (String × V) × M)}
    {e : Front.Engine Env (List (String × V) × M)}
    {ret : Front.Return (List (String × V) × M) V}
    (valid : Front.Data.Valid Ψ) (wf : Front.Data.WellFormed Ψ)
    (ok : Compliant (Query.sorted (Front.Data.backend valid))
      (SMT.GroundSat B (Front.Data.backend valid)) solve)
    (support : SupportsOX (Front.Data.backend valid) m)
    (cover : Covers (Front.Data.backend valid) m own join view) (test : Command)
    (old : Front.Valid γ Γ) (found : γ f.name = some cmd)
    (ext : e.specs = Front.insertSpec Γ f) (lemmas : Front.ValidLemmas e.lemmas)
    (v : Front.Verified e (asGuard (from_functions valid wf ok) support cover test) f cmd ret) :
    Front.Valid γ e.specs :=
  Front.recursive_verification old found ext lemmas v

/-- A semantic oracle decides every positively typed Boolean example. This checks
that the two solver guarantees have content even without an executable SMT solver. -/
theorem oracle_iff (hd : Good D) {T : Ctx} {e : Expr} (ht : Typed D T e .bool) :
    checkSat D (oracle (Query.sat D)) T e = .sat ↔ Sat D T e := by
  classical
  constructor
  · exact (reliable hd (oracle_compliant _ _) T e).ux
  · intro sat
    obtain ⟨p, hp⟩ := Enc.total ht
    have good : ¬Reject D T e := fun h => rejected hd h sat
    have yes := (encoded_iff (encoding hd) hp).mp sat
    simp [checkSat, decideQuery, good, translate, hp, oracle, yes]

/-- Negative typing short-circuits the solver, including when it would decline. -/
theorem reject_nat (D : Decl) (T : Ctx) (n : Nat) (solve : Query → Answer) :
    checkSat D solve T (.lit (.nat n)) = .unsat := by
  have no : Reject D T (.lit (.nat n)) := .inl (.lit .nat (nat_apart_bool D))
  simp [checkSat, decideQuery, no]

end Papers.arxiv_2611_28916.Check
