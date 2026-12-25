module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Symbolic
public import Papers.katamaran.Postprocess

/-! # Reflective success and its limits
The test in v3 theories/Symbolic/Executor.v:1690–1715 inspects the root
after pruning. Apply this test to the Lean postprocessor. Its instrumentation
and pruning do not implement solve_evars or solve_uvars of Propositions.v:1417.
-/

public section

namespace Papers.katamaran

variable {L : Language} {G A : Type}

/-- Recognize a completely discharged obligation. -/
@[expose] def Tree.block : Tree G → Bool
  | .top => true
  | _ => false

/-- v3 ok, with block represented by the successful leaf. -/
@[expose] def Tree.ok (p : Tree G) := p.prune.block

theorem Tree.ok_sound (p : Tree G) (g : G) (h : p.ok = true) : p.sat g := by
  apply (Tree.prune_sat _ _).mp
  unfold Tree.ok at h
  generalize p.prune = u at *
  cases u <;> simp [Tree.block, Tree.sat] at *

/-- A short-circuit test for the root of the pruned tree. This avoids
traversing existential bodies that pruning cannot discharge by itself. -/
@[expose] def Tree.closed {G : Type} : Tree G → Bool
  | .top => true
  | .bot => false
  | .conj p q => p.closed && q.closed
  | .disj p q => p.closed || q.closed
  | .quant .angelic _ _ | .guard .angelic _ _ => false
  | .quant .demonic _ p | .guard .demonic _ p | .debug _ _ p => p.closed

theorem Tree.closed_prune (p : Tree G) :
    p.prune.closed = p.closed ∧ p.ok = p.closed := by
  induction p with
  | top | bot => exact ⟨rfl, rfl⟩
  | conj a b ia ib =>
    unfold Tree.ok at *
    rw [Tree.prune, Tree.closed]
    generalize a.prune = x at *
    generalize b.prune = y at *
    unfold Tree.andNode
    split <;> simp_all [Tree.closed, Tree.block]
  | disj a b ia ib =>
    unfold Tree.ok at *
    rw [Tree.prune, Tree.closed]
    generalize a.prune = x at *
    generalize b.prune = y at *
    unfold Tree.orNode
    split <;> simp_all [Tree.closed, Tree.block]
  | quant m _ p ih | guard m _ p ih =>
    unfold Tree.ok at *
    cases m <;> rw [Tree.prune, Tree.closed] <;>
      generalize p.prune = x at * <;> cases x <;> simp_all [Tree.quantNode, Tree.guardNode,
        Tree.closed, Tree.block]
  | debug _ _ p ih =>
    unfold Tree.ok at *
    rw [Tree.prune, Tree.closed]
    generalize p.prune = x at *
    cases x <;> simp_all [Tree.debugNode, Tree.closed, Tree.block]

theorem Tree.closed_instrument (p : Tree G) : p.instrument.closed = p.closed := by
  induction p with
  | guard m _ _ _ | quant m _ _ _ => cases m <;> simp_all [Tree.instrument, Tree.closed]
  | _ => simp_all [Tree.instrument, Tree.closed]

/-- Apply the reflective test to an actual generated and postprocessed tree. -/
@[expose] def reflectVC (solve : Solver) (c : Contract L.chunk G A) (e : Exp L G A) :=
  (VC solve c e).instrument.prune.ok

theorem reflect_sound (solve : Solver) (c : Contract L.chunk G A) (e : Exp L G A)
    (h : reflectVC solve c e = true) : (VC solve c e).sat () :=
  (Tree.postprocess_sat _ _).mp (Tree.ok_sound _ _ h)

private theorem pending (e : Exp L G A) (w : World) (k : Box (K L.chunk G A) w)
    (s : Sym G w) (h : Cells L.chunk w)
    (post : ∀ {u} (a : Arrow w u) v t r, (k a v t r).closed = false) :
    (Exec Pointwise.defer e w k s h).closed = false := by
  induction e generalizing w with
  | ret | set => exact post _ _ _ _
  | call => rfl
  | letE _ _ ih ik =>
    rw [Exec]
    apply ih
    intro u a x t r
    apply ik
    exact fun _ _ _ _ => post _ _ _ _
  | ite _ _ _ ih _ =>
    rw [Exec, Tree.closed]
    apply Bool.and_eq_false_iff.mpr
    left
    unfold guard guardResult Pointwise.defer
    simp only [Tree.closed]
    apply ih
    exact fun _ _ _ _ => post _ _ _ _
  | split _ _ _ ih _ =>
    rw [Exec, Tree.closed]
    apply Bool.and_eq_false_iff.mpr
    left
    unfold arm choose guard guardResult Pointwise.defer
    simp only [Tree.closed]
    apply ih
    exact fun _ _ _ _ => post _ _ _ _

/-- Deferral always leaves an existential witness or a call to resolve.
The validity proof and a successful computation of ok are distinct claims. -/
theorem defer_pending (c : Contract L.chunk G A) (e : Exp L G A) :
    reflectVC Pointwise.defer c e = false := by
  unfold reflectVC
  rw [(Tree.closed_prune _).2, (Tree.closed_prune _).1, Tree.closed_instrument]
  unfold VC guard guardResult Pointwise.defer
  simp only [Tree.closed]
  apply pending
  intros
  rfl

end Papers.katamaran
