module

public import Papers.higher_order_pattern_anti_unification.Rules

public section

namespace Papers.higher_order_pattern_anti_unification.RuleExamples

/-- The common base type of the Sol example. -/
@[expose] def base : Ty := .base "ι"
/-- Original generalization symbol of the Sol example. -/
@[expose] def x : Symbol := ⟨"X", base⟩
/-- Fresh generalization symbol introduced by the Sol step. -/
@[expose] def y : Symbol := ⟨"Y", base⟩
/-- The left rigid constant of the Sol example. -/
@[expose] def c : Symbol := ⟨"c", base⟩
/-- The right rigid constant of the Sol example. -/
@[expose] def d : Symbol := ⟨"d", base⟩

/-- The Sol example AUP with two distinct base-type constants and no opened binders. -/
@[expose] def problem : AUP := ⟨x, [], .const c, .const d, base⟩
/-- The Sol example's initial state with one pending disagreement. -/
@[expose] def initial : State := ⟨[problem], [], []⟩
/-- The Sol example's final state with the trimmed disagreement and actual updated substitution. -/
@[expose] def finished : State :=
  ⟨[], [solChild problem y], initial.subst.comp [(x, close [] (solChild problem y).call)]⟩

theorem initial_wellFormed : initial.wellFormed := by
  unfold State.wellFormed initial State.problems
  simp only [List.append_nil, List.mem_singleton]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q e
    subst q
    exact ⟨rfl, List.nodup_nil, .base (.const [] c), .base (.const [] d)⟩
  · decide
  · intro q hq p hp
    subst q
    subst p
    decide
  · intro v
    rfl
  · simp

theorem initial_fresh : initial.fresh [y] := by
  unfold State.fresh
  decide

theorem initial_clash : clash problem := by
  unfold clash
  exact Or.inl (by decide)

theorem solve : Step initial finished :=
  Step.sol initial problem [] y "ι" initial_wellFormed (.refl _) rfl
    initial_clash initial_fresh rfl

theorem one_step : Steps initial 1 finished := .cons solve (.refl _)

theorem result : finished.subst.apply x = .free y := by decide

theorem remaining_store : finished.store = [solChild problem y] := rfl

end Papers.higher_order_pattern_anti_unification.RuleExamples
