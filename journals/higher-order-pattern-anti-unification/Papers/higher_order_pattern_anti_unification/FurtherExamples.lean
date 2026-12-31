module

/- Baumgartner, Kutsia, Levy, Villaret (2017), Examples 1 and 2.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent encodings at a single base type. -/
public import Papers.higher_order_pattern_anti_unification.Examples
public import Papers.higher_order_pattern_anti_unification.Coordinates

public section
namespace Papers.higher_order_pattern_anti_unification.Examples

/-- The curried type of three arguments in Example 1. -/
@[expose] def ternary : Ty := .arr ι binary

/-- The three simultaneous permutations of Example 1, second bullet. -/
@[expose] def permutationProblem : AUP :=
  let g₃ := Term.const ⟨"g", ternary⟩
  let l := Term.const f
  let r := Term.const h
  ⟨⟨"Root", ternary⟩, [],
    .lam ι (.lam ι (.lam ι (g₃.apps
      [l.apps [.bound 2,.bound 0], l.apps [.bound 1,.bound 0], l.apps [.bound 1,.bound 2]]))),
    .lam ι (.lam ι (.lam ι (g₃.apps
      [r.apps [.bound 1,.bound 2], r.apps [.bound 2,.bound 1], r.apps [.bound 0,.bound 1]]))),
    ternary⟩

/-- Vary only the rigid head of the displayed result to isolate the f/g discrepancy. -/
@[expose] def permutationResult (head : Symbol) : Term :=
  let call := Term.free ⟨"Y₁", ternary⟩
  .lam ι (.lam ι (.lam ι ((Term.const head).apps
    [call.apps [.bound 2,.bound 1,.bound 0], call.apps [.bound 1,.bound 2,.bound 0],
     call.apps [.bound 1,.bound 0,.bound 2]])))

theorem permutation_printed_binary : (permutationResult f).typeOf [] = none := by decide +kernel

/-- Even giving the displayed f a ternary overload cannot produce the printed
result from the compact frame, regardless of the choices made at Mer. -/
theorem permutation_printed_overload (calls rest : List Term) :
    (Compact.compile permutationProblem.left permutationProblem.right).1.plug calls ≠
      some (permutationResult ⟨"f", ternary⟩, rest) := by
  rcases calls with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> intro e
  · cases e
  · cases e
  · cases e
  · have bad : "g" = "f" := congrArg (fun t : Option (Term × List Term) =>
      match t with
      | some (.lam _ (.lam _ (.lam _ (.app (.app (.app (.const v) _) _) _))), _) => v.name
      | _ => "") e
    exact absurd bad (by decide)

/-- Example 1, third bullet, with the additional abstraction on the first branch. -/
@[expose] def nestedProblem : AUP :=
  let op := Term.const ⟨"f", .arr unary unary⟩
  let u := Term.free ⟨"U", ternary⟩
  let k := Term.const ⟨"h", ternary⟩
  ⟨⟨"Root", binary⟩, [],
    .lam ι (.lam ι (op.apps [.lam ι (u.apps [.bound 0,.bound 1,.bound 2]),
      u.apps [.bound 1,.bound 0,.bound 1]])),
    .lam ι (.lam ι (op.apps [.lam ι (k.apps [.bound 1,.bound 0,.bound 2]),
      k.apps [.bound 0,.bound 1,.bound 1]])), binary⟩

/-- Printed result for the nested example, with two distinct free heads. -/
@[expose] def nestedResult : Term :=
  let op := Term.const ⟨"f", .arr unary unary⟩
  .lam ι (.lam ι (op.apps [.lam ι ((Term.free ⟨"Y₁", ternary⟩).apps
    [.bound 2,.bound 1,.bound 0]), (Term.free ⟨"Y₂", binary⟩).apps [.bound 1,.bound 0]]))

theorem further_inputs (q : AUP) (hq : q = permutationProblem ∨ q = nestedProblem) :
    q.wellFormed ∧ q.generalizer ∉ q.variables := by
  rcases hq with rfl | rfl
  all_goals refine ⟨⟨rfl, List.nodup_nil, ?_, ?_⟩, by decide +kernel⟩
  all_goals
    repeat' first
      | apply LongNormal.lam
      | apply LongNormal.base
      | apply Neutral.app
      | exact Neutral.const _ _
      | exact Neutral.free _ _
      | exact Neutral.bound rfl

theorem further_least (q : AUP) (hq : q = permutationProblem ∨ q = nestedProblem) :
    ∃ p, antiUnifyReference q = some p ∧ Pattern [] p q.metaType ∧
      Generalizes q.metaType p (close q.args q.left) ∧
      Generalizes q.metaType p (close q.args q.right) ∧
      ∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) → Generalizes q.metaType u p := by
  exact antiUnifyReference_correct q (further_inputs q hq).1 (further_inputs q hq).2

namespace Quadratic
open Compact

/-- Curried type for n arguments. -/
@[expose] def arity : Nat → Ty
  | 0 => ι
  | n+1 => .arr ι (arity n)

/-- n outer binders. -/
@[expose] def wrap : Nat → Term → Term
  | 0, t => t
  | n+1, t => .lam ι (wrap n t)

/-- A family instantiating Example 2 with distinct base constants for the two sides. -/
@[expose] def side (n : Nat) (c : String) : Term :=
  wrap n ((Term.const ⟨"f", arity n⟩).apps (List.replicate n (.const ⟨c,ι⟩)))

theorem spine (Γ : Context) (n : Nat) (c : String) (t : Term)
    (h : Neutral Γ t (arity n)) :
    LongNormal Γ (t.apps (List.replicate n (.const ⟨c,ι⟩))) ι := by
  induction n generalizing t with
  | zero => exact .base h
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih _ (.app h (.base (.const _ _)))

theorem wrapped (n : Nat) (t : Term) (h : ∀ Γ, LongNormal Γ t ι) (Γ : Context) :
    LongNormal Γ (wrap n t) (arity n) := by
  induction n generalizing Γ with
  | zero => exact h _
  | succ n ih => exact .lam (ih _)

theorem typed (n : Nat) (c : String) : LongNormal [] (side n c) (arity n) :=
  wrapped n _ (fun Γ => spine Γ n c _ (.const _ _)) []

theorem input_size (n : Nat) (c : String) : (side n c).nodeSize = 2*n + 1 := by
  have w (k : Nat) (t : Term) : (wrap k t).nodeSize = k + t.nodeSize := by
    induction k with
    | zero => simp [wrap]
    | succ k ih => rw [wrap, Term.nodeSize, ih]; omega
  simp [side, w, Term.nodeSize_apps, Term.nodeSize]
  omega

/-- All n disagreements have the same enclosing context. -/
@[expose] def disagreement (Γ : Context) : Hole :=
  ⟨Γ,.const ⟨"a",ι⟩,.const ⟨"b",ι⟩⟩

theorem children (n fuel : Nat) (Γ : Context) (f : Frame) (acc : List Hole) :
    (branches (visit fuel Γ) f (List.replicate n (.const ⟨"a",ι⟩))
      (List.replicate n (.const ⟨"b",ι⟩))).1.pending acc =
    f.pending (List.replicate n (disagreement Γ) ++ acc) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, branches]
    simp only [ih, Frame.pending, List.replicate_succ, List.cons_append]
    cases fuel <;> rfl

theorem prefix_visit (k fuel : Nat) (Γ : Context) (t s : Term) :
    (visit (fuel+k) Γ (wrap k t) (wrap k s)).1.pending [] =
      (visit fuel (List.replicate k ι ++ Γ) t s).1.pending [] := by
  induction k generalizing Γ with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, wrap, wrap, visit, inspect, inspect]
    simp only [dispatch, Frame.pending, ih, List.replicate_succ', List.append_assoc,
      List.singleton_append]

theorem shared (n : Nat) :
    (compile (side n "a") (side n "b")).1.pending [] =
      List.replicate n (disagreement (List.replicate n ι)) := by
  unfold compile
  simp only [measure_spec, input_size]
  rw [show 2*n+1 = n+1+n by omega, side, side, prefix_visit, List.append_nil, visit,
    inspect_apps, inspect_apps]
  simp only [List.append_nil, inspect, dispatch, common, decide_true, ite_true, children,
    Frame.pending]

theorem expanded_size (n : Nat) :
    (((compile (side n "a") (side n "b")).1.pending []).map (fun q => q.ctx.length)).sum =
      n*n := by
  rw [shared]
  simp [disagreement]

end Quadratic
end Papers.higher_order_pattern_anti_unification.Examples
