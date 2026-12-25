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

public import Papers.katamaran.Shallow

public section

namespace Papers.katamaran

/-!
Fig. 4 passes unit to the continuation. Fig. 8 passes the assigned value.
The latter agrees with Katamaran 0.2.0, theories/Shallow/Executor.v, where
exec_aux returns the saved right-hand side after the unit-returning update.
-/

variable {L : Language} {G A : Type} {p : Prop} {s : G} {h : List L.chunk}

/-- Fig. 8 assignment. Keep the value from the first binding across the update. -/
@[expose] def assignValue (update : G × A → G) (e : Exp L G A) : Exp L G A :=
  .letE e
    (.letE (.set (fun x => (update x.1, x.2)) (.app Prod.snd .var))
      (.ret (.app (fun x => x.1.2) .var)))

/-- Fig. 4. Evaluate the right-hand side once, then update its resulting store. -/
theorem assign_wp (update : G × A → G) (e : Exp L G A) (q : Cont L.chunk G Unit) :
    exec (assign update e) q = exec e (fun v t r => q () (update (t, v)) r) :=
  rfl

/-- The value-returning convention uses the same store but preserves the result. -/
theorem assignValue_wp (update : G × A → G) (e : Exp L G A) (q : Cont L.chunk G A) :
    exec (assignValue update e) q = exec e (fun v t r => q v (update (t, v)) r) :=
  rfl

/-- The corresponding unit-returning Hoare rule. -/
theorem Triple.assignUnit (update : G × A → G) {e : Exp L G A} {q : Cont L.chunk G Unit}
    (rhs : Triple L p e s h (fun v t r => q () (update (t, v)) r)) :
    Triple L p (assign update e) s h q :=
  .letE rhs (fun _ _ _ => .set id)

/-- Fig. 8, bottom rule. The same update returns the value given to the assignment. -/
theorem Triple.assignValue (update : G × A → G) {e : Exp L G A} {q : Cont L.chunk G A}
    (rhs : Triple L p e s h (fun v t r => q v (update (t, v)) r)) :
    Triple L p (Papers.katamaran.assignValue update e) s h q :=
  .letE rhs (fun _ _ _ =>
    .letE (mid := fun _ t r => q t.2 t.1 r) (.set id) (fun _ _ _ => .ret id))

/-- Both figures give the same predicate transformer when the result is discarded.
This includes effectful right-hand sides and arbitrary heap continuations. -/
theorem assign_discard (update : G × A → G) (e : Exp L G A) (q : Cont L.chunk G Unit) :
    exec (assignValue update e) (fun _ => q ()) = exec (assign update e) q :=
  rfl

end Papers.katamaran
