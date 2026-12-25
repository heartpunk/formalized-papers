import Lean
import Papers.arxiv_2606_21698.SortedWrite
import Papers.arxiv_2606_21698.ArraySOS
import Papers.arxiv_2606_21698.ArrayValues
import Papers.arxiv_2606_21698.RandomWhile
import Papers.arxiv_2606_21698.Progress
import Papers.arxiv_2606_21698.Arrays
import Papers.arxiv_2606_21698.Example
import Papers.arxiv_2606_21698.Sampling
import Papers.arxiv_2606_21698.WhileExamples
import TCS.Maps

open Papers.arxiv_2606_21698

#print axioms Progress.enabled_not_preserved
#print axioms Progress.step_enabled
#print axioms Progress.sstep_enabled
#print axioms Progress.while_coverage
#print axioms Progress.abs_first
#print axioms Progress.abs_second
#print axioms Progress.abs_substitution
#print axioms Progress.abs_store
#print axioms Progress.abs_execution
#print axioms Arrays.SortedWrite.present
#print axioms Arrays.SortedWrite.step
#print axioms Arrays.write_success
#print axioms Arrays.write_error
#print axioms While.signature_example
#print axioms Arrays.check_if
#print axioms Arrays.branch_if
#print axioms Arrays.loop_error
#print axioms Arrays.loop_exit
#print axioms Arrays.loop_safe
#print axioms Arrays.unroll
#print axioms Arrays.reserved
#print axioms RandomWhile.path_coverage
#print axioms RandomWhile.step
#print axioms RandomWhile.path
#print axioms RandomWhile.sound
#print axioms RandomWhile.complete
#print axioms RandomWhile.two_draws
#print axioms Arrays.sparse
#print axioms Arrays.no_delta
#print axioms Arrays.no_delta_read
#print axioms Arrays.integer_fallback
#print axioms Arrays.no_update_instance
#print axioms Arrays.guard_collision
#print axioms eval_unique
#print axioms operations_alone
#print axioms subst_units
#print axioms subst_assoc
#print axioms eval_extension
#print axioms subst_extension
#print axioms flatten_natural
#print axioms eval_flatten
#print axioms eval_after
#print axioms satisfies_after
#print axioms meta_substitution
#print axioms concrete_rule
#print axioms coverage
#print axioms coverage_enabled
#print axioms terminal_boundary
#print axioms nested_boundary
#print axioms identity_bisimulation
#print axioms correctness
#print axioms completeness
#print axioms While.abs_symbolic
#print axioms While.abs_branch_feasible
#print axioms While.abs_final
#print axioms While.loop_once
#print axioms While.seq_boundary
#print axioms Arrays.assignment_guard
#print axioms Arrays.concrete_assignment
#print axioms Sampling.sample_agreement
#print axioms Sampling.sample_index
#print axioms Example.assignment_outputs
#print axioms Example.guard_changes

/- Specialize iFM Lemma 1 to the journal artifact's expression language.
   checks/TCS/Auxiliary.v transports these two statements to the original Rocq statements.
   The standalone iFM package has no dependency on TCS. -/
namespace IFMCheck

open TCS

inductive Op where
  | lit (n : Nat)
  | plus

def arity : Op → Nat
  | .lit _ => 0
  | .plus => 2

def natOps : Algebra arity Nat
  | .lit n, _ => n
  | .plus, f => f (0 : Fin 2) + f (1 : Fin 2)

def pair {α : Type} (x y : α) (i : Fin 2) := if i.val = 0 then x else y

def term : Aexpr → Expr arity TCS.string
  | .AConst n => .app (.lit n) Fin.elim0
  | .AVar x => .var x
  | .APlus a b => .app .plus (pair (term a) (term b))

inductive Connective where
  | top | bot | neg | conj | impl

def nargs : Connective → Nat
  | .top | .bot => 0
  | .neg => 1
  | .conj | .impl => 2

def logic : Algebra nargs Bool
  | .top, _ => true
  | .bot, _ => false
  | .neg, f => !(f (0 : Fin 1))
  | .conj, f => f (0 : Fin 2) && f (1 : Fin 2)
  | .impl, f => !(f (0 : Fin 2)) || f (1 : Fin 2)

def leq : Predicates (fun _ : Unit => 2) Nat := fun _ f => Nat.ble (f (0 : Fin 2)) (f (1 : Fin 2))

def formula : Bexpr → Formula arity (fun _ : Unit => 2) nargs TCS.string
  | .BTrue => .op .top Fin.elim0
  | .BFalse => .op .bot Fin.elim0
  | .BNot b => .op .neg fun _ => formula b
  | .BAnd a b => .op .conj (pair (formula a) (formula b))
  | .BImpl a b => .op .impl (pair (formula a) (formula b))
  | .BLeq a b => .atom () (pair (term a) (term b))

private theorem congr2 {A B : Type} (f : A → A → B) {x x' y y' : A}
    (hx : x = x') (hy : y = y') : f x y = f x' y' := by rw [hx, hy]

theorem eval_term (v : Valuation) (e : Aexpr) :
    (term e).eval natOps v = Aeval v e := by
  induction e with
  | APlus a b i j => exact congr2 Nat.add i j
  | _ => rfl

theorem subst_term (v : Valuation) (s : sub) (e : Aexpr) :
    ((term e).subst (term ∘ s)).eval natOps v = Aeval v (Aapply s e) := by
  induction e with
  | AConst => rfl
  | AVar x => exact eval_term v (s x)
  | APlus a b i j => exact congr2 Nat.add i j

theorem eval_formula (v : Valuation) (b : Bexpr) :
    (formula b).eval natOps leq logic v = Beval v b := by
  induction b with
  | BTrue | BFalse => rfl
  | BNot _ i => exact congrArg Bool.not i
  | BAnd _ _ i j => exact congr2 Bool.and i j
  | BImpl _ _ i j => exact congr2 Bool.or (congrArg Bool.not i) j
  | BLeq a b => exact congr2 Nat.ble (eval_term v a) (eval_term v b)

theorem subst_formula (v : Valuation) (s : sub) (b : Bexpr) :
    ((formula b).subst (term ∘ s)).eval natOps leq logic v = Beval v (Bapply s b) := by
  induction b with
  | BTrue | BFalse => rfl
  | BNot _ i => exact congrArg Bool.not i
  | BAnd _ _ i j => exact congr2 Bool.and i j
  | BImpl _ _ i j => exact congr2 Bool.or (congrArg Bool.not i) j
  | BLeq a b => exact congr2 Nat.ble (subst_term v s a) (subst_term v s b)

theorem state (v : Valuation) (s : sub) : after natOps v (term ∘ s) = Comp v s :=
  funext fun x => eval_term v (s x)

-- Re-derive both statements via iFM, without invoking either TCS proof.
theorem arithmetic (v : Valuation) (s : sub) (e : Aexpr) :
    Aeval (Comp v s) e = Aeval v (Aapply s e) := by
  have h := eval_after natOps v (term ∘ s) (term e)
  rwa [state, eval_term, subst_term] at h

theorem boolean (v : Valuation) (s : sub) (b : Bexpr) :
    Beval (Comp v s) b = Beval v (Bapply s b) := by
  have h := formula_eval_after natOps leq logic v (term ∘ s) (formula b)
  rwa [state, eval_formula, subst_formula] at h

-- Lean must elaborate each pair at the same type.
example : @arithmetic = @TCS.comp_sub := rfl
example : @boolean = @TCS.comp_subB := rfl

#print axioms arithmetic
#print axioms boolean

end IFMCheck

-- Audit all declarations in the imported iFM modules, including private helpers.
-- The two bridge proofs live in this file, outside the standalone package.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut names := #[``IFMCheck.arithmetic, ``IFMCheck.boolean]
  for mod in header.moduleNames, data in header.moduleData do
    if `Papers.arxiv_2606_21698 |>.isPrefixOf mod then
      names := names ++ data.constNames
  for name in names do
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{name} uses unexpected axiom {ax}"
  logInfo m!"Checked axioms of {names.size} declarations including the two bridge proofs."
