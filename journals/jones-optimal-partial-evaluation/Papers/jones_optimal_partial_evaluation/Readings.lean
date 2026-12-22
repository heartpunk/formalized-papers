module

public import Papers.jones_optimal_partial_evaluation.InterpreterTyping
public import Papers.jones_optimal_partial_evaluation.PrintedTyping
public import Papers.jones_optimal_partial_evaluation.Derivations
public import Papers.jones_optimal_partial_evaluation.PreDecode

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

/- Adapted from the checks in PR #16, issuecomment-7823832648 (@jtheory). -/
namespace Typed

/-- Every Figure 16 output except a bare variable contains a type application,
whatever the source term is. So the obstruction in `printed_quotation_failure`
is not special to polymorphic identity or to its evidence terms. -/
theorem every_quotation_has_tapp {g d n m e t q} (h : Literal g d n m e t q) :
    (∃ i, q = .var i) ∨ noTypeApp q = false := by
  cases h <;> simp [noTypeApp, atTypes]

/-- In particular no closed term at all has a quotation typable with Figure 14's
rules as typeset. -/
theorem no_closed_quotation {e t q} (h : Literal [] [] 0 0 e t q) (third : Ty) (u : Ty) :
    ¬ Nonempty (Der .printed [] [] (literalWrap third q) u) := by
  rintro ⟨p⟩
  have ok := printed_fragment p
  have bad : noTypeApp q = false := by
    rcases every_quotation_has_tapp h with ⟨i, rfl⟩ | b
    · cases h with
      | var k => simp at k
    · exact b
  simp [literalWrap, noTypeApp, bad] at ok

/-- The same rules also reject the paper's own self-interpreter (Figure 17),
independently of quotation. -/
theorem printed_rejects_unquote (u : Ty) :
    ¬ Nonempty (Der .printed [] [] interpreter u) := by
  rintro ⟨p⟩
  have ok := printed_fragment p
  have bad : noTypeApp interpreter = false := rfl
  rw [bad] at ok
  contradiction

/-- Terms that differ only by replacing type annotations with equivalent types. -/
inductive SameUpToTypes : Tm → Tm → Prop where
  | var (i) : SameUpToTypes (.var i) (.var i)
  | lam {a b e f} : Equal a b → SameUpToTypes e f → SameUpToTypes (.lam a e) (.lam b f)
  | app {e f x y} : SameUpToTypes e f → SameUpToTypes x y →
      SameUpToTypes (.app e x) (.app f y)
  | tapp {e f a b} : SameUpToTypes e f → Equal a b → SameUpToTypes (.tapp e a) (.tapp f b)

  | tabs {k e f} : SameUpToTypes e f → SameUpToTypes (.tabs k e) (.tabs k f)
  | fold {a b x y e f} : Equal a b → Equal x y → SameUpToTypes e f →
      SameUpToTypes (.fold a x e) (.fold b y f)
  | unfold {a b x y e f} : Equal a b → Equal x y → SameUpToTypes e f →
      SameUpToTypes (.unfold a x e) (.unfold b y f)

theorem SameUpToTypes.erased {e f} (h : SameUpToTypes e f) : te e = te f := by
  induction h <;> simp_all only [te]

theorem d5_outputs_equivalent :
    SameUpToTypes (openQuote .repaired (fixedDer false)) (openQuote .repaired (fixedDer true)) := by
  have v : Equal identityTy alternate := alternate_equal.symm
  exact .app (.tapp (.tapp (.var _) (.refl _)) v) (.lam (.refl _) (.var _))

theorem d5_same_erasure :
    te (openQuote .repaired (fixedDer false)) = te (openQuote .repaired (fixedDer true)) :=
  d5_outputs_equivalent.erased

/-- The erased six-handler body computed directly from syntax, without a derivation.
Type constructors leave handler applications even when te erases them in the source.
The erased pair of reflexivity proofs is syntactically Church.u (a handler applied
to two identities), as erase_isAll shows. No interpreter law is used here. -/
@[expose] def erasedBody (n : Nat) : Tm → Term
  | .var i => .var i
  | .lam _ e => .app (.var (n+5)) (.lam (erasedBody (n+1) e))
  | .app f x => .app (.app (.var (n+4)) (erasedBody n f)) (erasedBody n x)
  | .tabs _ e =>
    .app (.app (.app (.app (.var (n+3)) Church.u) Church.ident)
      (.lam (.lam (.app (.var 1) (.var 0))))) (erasedBody n e)
  | .tapp e _ => .app (.app (.app (.var (n+2)) Church.u) Church.ident) (erasedBody n e)
  | .fold _ _ e => .app (.var (n+1)) (erasedBody n e)
  | .unfold _ _ e => .app (.var n) (erasedBody n e)

theorem preQuote_erased (s : Version) {g d e t} (p : Der .repaired g d e t) (n m : Nat) :
    te (preQuote s p n m) = erasedBody n e := by
  induction p generalizing n m <;>
    simp_all only [preQuote, atTypes, elimTerm, te, erase_isAll, erase_strip, erase_inst,
      erase_under, erasedBody, Church.u, call]

theorem Literal.erased {g d n m e t q} (h : Literal g d n m e t q) :
    te q = erasedBody n e := by
  induction h <;>
    simp_all only [atTypes, te, erase_isAll, erase_strip, erase_inst,
      erase_under, erasedBody, Church.u, call]

/-- The closed code consumed after type erasure. -/
@[expose] def erasedCode (e : Tm) : Term :=
  .lam (.lam (.lam (.lam (.lam (.lam (erasedBody 0 e))))))

theorem represent_erased (s : Version) {e t} (p : Der .repaired [] [] e t) :
    te (represent s p) = erasedCode e := by
  simp only [represent, wrap, te, preQuote_erased, erasedCode]

theorem literal_erased {e t q} (h : Literal [] [] 0 0 e t q) (third : Ty) :
    te (literalWrap third q) = erasedCode e := by
  simp only [literalWrap, te, h.erased, erasedCode]

end Typed

end Papers.jones_optimal_partial_evaluation
