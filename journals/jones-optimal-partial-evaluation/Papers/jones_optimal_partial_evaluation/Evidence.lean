module

public import Papers.jones_optimal_partial_evaluation.Typing

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Typed
open K

/-- Kind of a type transformer. -/
@[expose] def unary := arr star star
/-- Kind of an arrow handler. -/
@[expose] def binary := arr star unary
/-- Kind of a recursive-type handler. -/
@[expose] def muK := arr functorK unary
/-- Kind inhabitant used by the artifact’s stripAll generator. -/
@[expose] def inhabit : K → Ty
  | .star => .all star (.var 0)
  | .arr a b => .lam a (inhabit b)

theorem inhabit_kind (k : K) (g : List K) : Kinded .repaired g (inhabit k) k := by
  induction k generalizing g with
  | star => exact .all (.var rfl)
  | arr _ _ _ ih => exact .lam (ih _)

/-- Leibniz equality, with its two type arguments supplied. -/
@[expose] def eqTy (a b : Ty) :=
  Ty.all unary (.arrow (.app (.var 0) a.weaken) (.app (.var 0) b.weaken))

/-- Figure 25 term before applying the type parameter. -/
@[expose] def reflTerm := Tm.tabs star (.tabs unary (.lam (.app (.var 0) (.var 1)) (.var 0)))

/-- Artifact generator refl, building the specialized term directly. -/
@[expose] def reflAt (a : Ty) := Tm.tabs unary (.lam (.app (.var 0) a.weaken) (.var 0))

/-- The literal application in D.6 has a type-beta redex. -/
theorem refl_redex (a : Ty) : ∃ e, Step (.tapp reflTerm a) e := ⟨_, .typeBeta _ _ _⟩

theorem refl_not_value (a : Ty) : ¬ Value (.tapp reflTerm a) := by
  intro h
  cases h with
  | neutral n => cases n with
    | tapp f => cases f

/-- D.6 for the generator. -/
theorem refl_normal (a : Ty) : Value (reflAt a) := .tabs (.lam (.neutral (.var _)))

/-- Type-level identity. -/
@[expose] def idTy := Ty.lam star (.var 0)

/-- Artifact definition of All with default branches returning the bottom type. -/
@[expose] def allTy (out inp t : Ty) :=
  branch (.lam star (.lam star (inhabit star))) out inp
    (.lam functorK (.lam star (inhabit star))) t

/-- Type of the Typecase characterization in Figure 27. -/
@[expose] def tcType (t : Ty) :=
  let u := liftMany t 4
  Ty.all binary (.all unary (.all unary (.all muK
    (eqTy (branch (.var 3) (.var 2) (.var 1) (.var 0) u) (allTy (.var 2) (.var 1) u)))))

/-- Type of the converse specialization of All. -/
@[expose] def unType (t : Ty) :=
  Ty.all unary (eqTy (allTy (.var 0) idTy t.weaken) (.app (.var 0) t.weaken))

/-- Figure 27 literal type and the artifact pair encoding. -/
@[expose] def isAllType (s : Version) (t : Ty) :=
  let f := Ty.arrow (tcType t.weaken) (.arrow (unType t.weaken) (.var 0))
  Ty.all star (match s with | .printed => f | .repaired => .arrow f (.var 0))

/-- Insert n variables between the nearest binder and the surrounding context. -/
@[expose] def beneath (n : Nat) (t : Ty) := t.rename (up (fun i => i+n))

/-- Keep literal applications distinct from specialized evidence. -/
@[expose] def makeRefl (s : Version) (a : Ty) :=
  match s with
  | .printed => Tm.tapp reflTerm a
  | .repaired => reflAt a

/-- Specialized TcAll proof. -/
@[expose] def tcProof (s : Version) (k : K) (t : Ty) :=
  Tm.tabs binary (.tabs unary (.tabs unary (.tabs muK
    (makeRefl s (.app (.var 2) (.all k (.app (.var 2) (beneath 4 t))))))))

/-- Specialized UnAll proof. -/
@[expose] def unProof (s : Version) (k : K) (t : Ty) :=
  Tm.tabs unary (makeRefl s (.app (.var 0) (.all k (beneath 1 t))))

/-- Build the pair of proofs using the artifact’s handler type. -/
@[expose] def isAll (s : Version) (k : K) (t : Ty) :=
  let b := beneath 1 t
  let u := Ty.all k b
  Tm.tabs star (.lam (.arrow (tcType u) (.arrow (unType u) (.var 0)))
    (.app (.app (.var 0) (tcProof s k b)) (unProof s k b)))

/-- Figure 29 instantiation. -/
@[expose] def inst (k : K) (t a : Ty) :=
  Tm.tabs unary (.lam (.all k (.app (.var 1) (beneath 1 t))) (.tapp (.var 0) a.weaken))

/-- Figure 29 elimination of a vacuous quantifier. -/
@[expose] def stripAll (k : K) :=
  Tm.tabs star (.lam (.all k (.var 1)) (.tapp (.var 0) (inhabit k)))

/-- Figure 29 mapping under a quantified type. -/
@[expose] def underAll (k : K) (t : Ty) :=
  let b := beneath 2 t
  let a := Ty.all star (.arrow (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))
  Tm.tabs unary (.tabs unary (.lam a (.lam (.all k (.app (.var 2) b))
    (.tabs k (.app (.tapp (.var 1) b) (.tapp (.var 0) (.var 0)))))))

/-- Even a closed, well-kinded instance of D.7 contains a redex. -/
theorem printed_isAll_counterexample :
    Kinded .printed [] (.all star (.var 0)) star ∧
    ∃ e, Step (isAll .printed star (.var 0)) e :=
  ⟨.all (.var rfl), _, .tabs (.lam (.right (.tabs (.typeBeta _ _ _))))⟩

/-- D.7 for generated evidence. -/
theorem isAll_normal (k : K) (t : Ty) : Value (isAll .repaired k t) :=
  .tabs (.lam (.neutral (.app (.app (.var _)
    (.tabs (.tabs (.tabs (.tabs (refl_normal _)))))) (.tabs (refl_normal _)))))

/-- D.8. -/
theorem inst_normal (k : K) (t a : Ty) : Value (inst k t a) :=
  .tabs (.lam (.neutral (.tapp (.var _))))

/-- D.9. -/
theorem strip_normal (k : K) : Value (stripAll k) :=
  .tabs (.lam (.neutral (.tapp (.var _))))

/-- D.10. -/
theorem under_normal (k : K) (t : Ty) : Value (underAll k t) :=
  .tabs (.tabs (.lam (.lam (.tabs (.neutral
    (.app (.tapp (.var _)) (.neutral (.tapp (.var _)))))))))

end Typed

end Papers.jones_optimal_partial_evaluation
