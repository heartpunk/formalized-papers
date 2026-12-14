module
import Voogd

open Voogd

#print axioms phi_append
#print axioms concrete
#print axioms disjoint
#print axioms deterministic
#print axioms canonical
#print axioms bijection
#print axioms via_trace
#print axioms accumulated
#print axioms direct_exact
#print axioms Calls.clock
#print axioms Calls.stable
#print axioms Calls.unique
#print axioms Calls.unbounded

-- A repeated guard makes the second branch infeasible even if its body halts.
example {L : Sig} (b : Form L) (s : Store L) :
    ¬(phi [.test b, .test (.neg b)]).pre s := by
  rw [phi_fold]
  simp [fold, Piece.seq, Piece.guard, atom, Form.holds]
  exact fun h hn => False.elim (hn h)

-- A procedure call can return globals while keeping the caller's parameter.
example (g u : Nat) :
    Calls.Run (N := Unit) (fun _ => .action fun s => (s.2, 0)) 1
      (.call () fun s => s.1 + 1) (g, u) (g + 1, u) := by
  exact Calls.Run.call (v := (g + 1, 0)) .action
