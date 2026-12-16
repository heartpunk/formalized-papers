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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Constraints

public section

namespace Papers.katamaran

/-! §§3.5–3.6. Instrument proof obligations, then remove solved goals.
All rules below work over empty types unless explicitly restricted. -/

namespace Tree

variable {G H D : Type}

/-- Record the current context at each explicit failure and each assertion. An
application can project the recorded tuple to display the relevant variables.
User-supplied debug nodes remain in place. -/
@[expose] def instrument {G : Type} : Tree G → Tree G
  | .top => .top
  | .bot => .debug G .var .bot
  | .conj p q => .conj p.instrument q.instrument
  | .disj p q => .disj p.instrument q.instrument
  | .quant m A p => .quant m A p.instrument
  | .guard .angelic s p => .debug G .var (.guard .angelic s p.instrument)
  | .guard .demonic s p => .guard .demonic s p.instrument
  | .debug D d p => .debug D d p.instrument

/-- Debugging changes neither satisfiability nor validity, pointwise. -/
theorem instrument_sat (p : Tree G) (g : G) : p.instrument.sat g ↔ p.sat g := by
  induction p with
  | guard m s p ih => cases m <;> simp only [instrument, sat, ih]
  | quant m A p ih => cases m <;> simp only [instrument, sat, Mode.choose, ih]
  | _ => simp_all only [instrument, sat]

/-- Transport a persistent debug payload through the triangular substitution.
It prints the same data at the projected valuation whenever the unifier holds. -/
theorem debug_transport (t : Tri G H) (d : Term G D) (g : G) (h : t.agrees g) :
    (Term.sub t.build d).eval (t.project g) = d.eval g := by
  change t.build.eval (t.project g) = g at h
  simp [h]

/-- Delete a solved conjunct while retaining the other subtree and its annotations. -/
@[expose] def andNode : Tree G → Tree G → Tree G
  | .top, p => p
  | p, .top => p
  | p, q => .conj p q

/-- A single solved alternative suffices. Failed alternatives keep their diagnostics
when every choice fails. -/
@[expose] def orNode : Tree G → Tree G → Tree G
  | .top, _ | _, .top => .top
  | p, q => .disj p q

/-- A solved universal obligation can always be deleted. A solved existential
body may still leave a witness to supply. -/
@[expose] def quantNode (m : Mode) (A : Type) (p : Tree (G × A)) : Tree G :=
  match m, p with
  | .demonic, .top => .top
  | _, _ => .quant m A p

/-- Drop assumptions with a solved continuation. Keep assertions even then. -/
@[expose] def guardNode (m : Mode) (s : Solution G) (p : Tree s.ctx) : Tree G :=
  match m, p with
  | .demonic, .top => .top
  | _, _ => .guard m s p

/-- Discard the debug information for a solved obligation only. -/
@[expose] def debugNode (d : Term G D) : Tree G → Tree G
  | .top => .top
  | p => .debug D d p

/-- Remove solved proof obligations from the leaves up. Unification and the
distribution heuristic are accounted for separately in Constraints. -/
@[expose] def prune {G : Type} : Tree G → Tree G
  | .top => .top
  | .bot => .bot
  | .conj p q => andNode p.prune q.prune
  | .disj p q => orNode p.prune q.prune
  | .quant m A p => quantNode m A p.prune
  | .guard m s p => guardNode m s p.prune
  | .debug _ d p => debugNode d p.prune

private theorem and_sat (g : G) (p q : Tree G) :
    (andNode p q).sat g ↔ p.sat g ∧ q.sat g := by
  unfold andNode
  split <;> simp [sat]

private theorem or_sat (g : G) (p q : Tree G) :
    (orNode p q).sat g ↔ p.sat g ∨ q.sat g := by
  unfold orNode
  split <;> simp [sat]

private theorem quant_sat (g : G) (m : Mode) (A : Type) (p : Tree (G × A)) :
    (quantNode m A p).sat g ↔ m.choose (fun a => p.sat (g, a)) := by
  unfold quantNode
  split <;> simp [sat, Mode.choose]

private theorem guard_sat (g : G) (m : Mode) (s : Solution G) (p : Tree s.ctx) :
    (guardNode m s p).sat g ↔ m.guard (s.holds g) (p.sat (s.tri.project g)) := by
  unfold guardNode
  split <;> simp [sat, Mode.guard]

private theorem debug_sat (g : G) (d : Term G D) (p : Tree G) :
    (debugNode d p).sat g ↔ p.sat g := by
  unfold debugNode
  split <;> rfl

/-- Pruning preserves the verification condition at every valuation. -/
theorem prune_sat (p : Tree G) (g : G) : p.prune.sat g ↔ p.sat g := by
  induction p with
  | quant m A p ih => cases m <;> simp only [prune, sat, quant_sat, Mode.choose, ih]
  | _ => simp_all only [prune, sat, and_sat, or_sat, guard_sat, debug_sat]

/-- Instrumentation and pruning together preserve the original proof obligations. -/
theorem postprocess_sat (p : Tree G) (g : G) : p.instrument.prune.sat g ↔ p.sat g :=
  (prune_sat _ _).trans (instrument_sat p g)

/-- The universal simplification of §3.6 is exact on inhabited domains. -/
theorem forall_bot (A : Type) [Nonempty A] : (∀ _ : A, False) ↔ False :=
  ⟨fun h => Nonempty.elim ‹Nonempty A› h, False.elim⟩

/-- On the empty type, replacing the first obligation by false loses completeness.
Replacing the second by true loses soundness. -/
theorem empty_polarities (g : G) :
    (quant .demonic Empty .bot).sat g ∧ ¬ (quant .angelic Empty .top).sat g :=
  ⟨fun x => Empty.elim x, fun ⟨x, _⟩ => Empty.elim x⟩

end Tree

end Papers.katamaran
