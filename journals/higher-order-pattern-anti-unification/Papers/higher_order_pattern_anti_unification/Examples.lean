module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Example 1 and Lemma 4,
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.ExecutablePhases

public section

namespace Papers.higher_order_pattern_anti_unification

namespace Examples

/-- The base type used in the paper's first example and collision counterexample. -/
@[expose] def ι : Ty := .base "ι"
/-- The type of a function from the example base type to itself. -/
@[expose] def unary : Ty := .arr ι ι
/-- The curried type of a binary operation on the example base type. -/
@[expose] def binary : Ty := .arr ι unary
/-- The opened binder x of the examples. -/
def x : Symbol := ⟨"x", ι⟩
/-- The opened binder y of the examples. -/
def y : Symbol := ⟨"y", ι⟩
/-- The binary rigid head f used in the example result and collision inputs. -/
@[expose] def f : Symbol := ⟨"f", binary⟩
/-- The unary rigid head g used in the first example's disagreements. -/
def g : Symbol := ⟨"g", unary⟩
/-- The binary rigid head h on the right side of the example disagreements. -/
@[expose] def h : Symbol := ⟨"h", binary⟩
/-- The free binary symbol U from the paper's input. -/
def U : Symbol := ⟨"U", binary⟩
/-- The free binary generalization variable Y₁ in the example result. -/
def Y : Symbol := ⟨"Y₁", binary⟩

/-- The first left-side disagreement, U(g(x), y). -/
def firstDisagreement : Term :=
  (Term.free U).apps [.app (.const g) (.free x), .free y]
/-- The second left-side disagreement, U(g(y), x). -/
def secondDisagreement : Term :=
  (Term.free U).apps [.app (.const g) (.free y), .free x]
/-- The first right-side disagreement, h(y, g(x)). -/
def firstRight : Term :=
  (Term.const h).apps [.free y, .app (.const g) (.free x)]
/-- The second right-side disagreement, h(x, g(y)). -/
def secondRight : Term :=
  (Term.const h).apps [.free x, .app (.const g) (.free y)]

/-- The simultaneous matching problem of the final Mer step of Example 1.
The two AUPs are represented with their shared enclosing binders opened as
free symbols x and y. -/
def exampleOneMerge : Problem :=
  [(firstDisagreement, secondDisagreement), (firstRight, secondRight)]

theorem example_one_merge_computes :
    (matcher [x, y] [x, y] exampleOneMerge).map
      (fun π => (π.apply x, π.apply y)) = some (y, x) := by decide +kernel

theorem example_one_disagreement_typed :
    firstDisagreement.typeOf [] = some ι ∧ secondDisagreement.typeOf [] = some ι ∧
    firstRight.typeOf [] = some ι ∧ secondRight.typeOf [] = some ι := by decide +kernel

/-- The result printed in Example 1 (first bullet). -/
def exampleOneResult : Term :=
  .lam ι (.lam ι ((Term.const f).apps
    [(Term.free Y).apps [.bound 1, .bound 0],
     (Term.free Y).apps [.bound 0, .bound 1]]))

theorem example_one_result_normal :
    LongNormal [] exampleOneResult binary := by
  unfold exampleOneResult binary unary Term.apps
  apply LongNormal.lam
  apply LongNormal.lam
  apply LongNormal.base
  apply Neutral.app
  · apply Neutral.app
    · apply Neutral.const
    · apply LongNormal.base
      apply Neutral.app
      · apply Neutral.app
        · apply Neutral.free
        · exact LongNormal.base (Neutral.bound rfl)
      · exact LongNormal.base (Neutral.bound rfl)
  · apply LongNormal.base
    apply Neutral.app
    · apply Neutral.app
      · apply Neutral.free
      · exact LongNormal.base (Neutral.bound rfl)
    · exact LongNormal.base (Neutral.bound rfl)

/-- Both free-head occurrences satisfy the Miller restriction even though
their argument orders differ. -/
theorem example_one_result_pattern :
    Pattern [] exampleOneResult binary := by
  refine ⟨example_one_result_normal, ?_⟩
  unfold exampleOneResult Term.apps
  apply PatternShape.lam
  apply PatternShape.lam
  apply PatternShape.app (Rigid.app (Rigid.const f))
  · apply PatternShape.app (Rigid.const f)
    · apply PatternShape.const
    · change PatternShape [ι, ι] ((Term.free Y).apps [.bound 1, .bound 0])
      exact PatternShape.free (is := [1, 0]) (by decide)
        (.cons rfl (.base _ _) (.cons rfl (.base _ _) .nil))
  · change PatternShape [ι, ι] ((Term.free Y).apps [.bound 0, .bound 1])
    exact PatternShape.free (is := [0, 1]) (by decide)
      (.cons rfl (.base _ _) (.cons rfl (.base _ _) .nil))

/-- Matching each pair separately would succeed, but the demanded single
permutation cannot satisfy both. -/
theorem incompatible_pairs_rejected :
    matcher [x, y] [x, y]
      [(firstDisagreement, secondDisagreement), (firstRight,
        firstRight)] = none := by decide +kernel

/-- The counterexample's source f(y, x), with y rigid and x selected. -/
def collisionLeft : Term := (Term.const f).apps [.free y, .free x]
/-- The counterexample's target f(y, y), with y selected. -/
def collisionRight : Term := (Term.const f).apps [.free y, .free y]
/-- The singleton simultaneous matching problem exhibiting the range-symbol collision. -/
def collisionProblem : Problem := [(collisionLeft, collisionRight)]

/-- Under the literal hypotheses of Definition 2 and Lemma 4, a range
symbol may already occur rigidly in the source. The required matcher exists. -/
theorem collision_matcher_exists :
    (matcher [x] [y] collisionProblem).isSome = true := by decide +kernel

theorem collision_source_occurs : x ∈ collisionLeft.freeOccurrences := by decide +kernel
theorem collision_range_occurs : y ∈ collisionRight.freeOccurrences := by decide +kernel

theorem collision_inputs_normal :
    LongNormal [] collisionLeft ι ∧ LongNormal [] collisionRight ι := by
  constructor <;> apply LongNormal.base <;> apply Neutral.app
  · exact Neutral.app (.const [] f) (.base (.free [] y))
  · exact LongNormal.base (.free [] x)
  · exact Neutral.app (.const [] f) (.base (.free [] y))
  · exact LongNormal.base (.free [] y)

/-- Yet the two closures prescribed by Lemma 4 are not α-equivalent:
their de Bruijn representations differ. This does not refute the
globally fresh binder case used by rule Mer. -/
theorem collision_closures_distinct :
    close (selectedOrder [x] [collisionLeft]) collisionLeft ≠
      close (selectedOrder [y] [collisionRight]) collisionRight := by decide +kernel

/-- The full closed input pair in the first bullet of Example 1,
including both outer binders and their common rigid head. -/
def exampleOneProblem : AUP :=
  ⟨⟨"Root",binary⟩,[],
    close [x,y] ((Term.const f).apps [firstDisagreement,secondDisagreement]),
    close [x,y] ((Term.const f).apps [firstRight,secondRight]),binary⟩

/-- Both full example inputs are typed η-long normal terms. -/
theorem example_one_initial_wellFormed : exampleOneProblem.wellFormed := by
  have a : LongNormal [] firstDisagreement ι := .base (.app
    (.app (.free [] U) (.base (.app (.const [] g) (.base (.free [] x)))))
    (.base (.free [] y)))
  have b : LongNormal [] secondDisagreement ι := .base (.app
    (.app (.free [] U) (.base (.app (.const [] g) (.base (.free [] y)))))
    (.base (.free [] x)))
  have c : LongNormal [] firstRight ι := .base (.app
    (.app (.const [] h) (.base (.free [] y)))
    (.base (.app (.const [] g) (.base (.free [] x)))))
  have d : LongNormal [] secondRight ι := .base (.app
    (.app (.const [] h) (.base (.free [] x)))
    (.base (.app (.const [] g) (.base (.free [] y)))))
  have l : LongNormal [] ((Term.const f).apps [firstDisagreement,secondDisagreement]) ι :=
    .base (.app (.app (.const [] f) a) b)
  have r : LongNormal [] ((Term.const f).apps [firstRight,secondRight]) ι :=
    .base (.app (.app (.const [] f) c) d)
  refine ⟨rfl,List.nodup_nil,?_,?_⟩
  · change LongNormal [] (close [x,y] _) binary
    rw [close_bindLams]
    exact LongNormal.bindLams (a := ι) [x,y] (by simpa using l.abstractAll [x,y])
  · change LongNormal [] (close [x,y] _) binary
    rw [close_bindLams]
    exact LongNormal.bindLams (a := ι) [x,y] (by simpa using r.abstractAll [x,y])

theorem example_one_initial_fresh :
    exampleOneProblem.generalizer ∉ exampleOneProblem.variables := by
  decide +kernel

/-- The full executable reference run is certified least by the
general correctness theorem, using the actual paper example inputs. -/
theorem example_one_reference_least :
    ∃ p, antiUnifyReference exampleOneProblem = some p ∧
      Pattern [] p exampleOneProblem.metaType ∧
      Generalizes exampleOneProblem.metaType p exampleOneProblem.left ∧
      Generalizes exampleOneProblem.metaType p exampleOneProblem.right ∧
      ∀ u, Pattern [] u exampleOneProblem.metaType →
        Generalizes exampleOneProblem.metaType u exampleOneProblem.left →
        Generalizes exampleOneProblem.metaType u exampleOneProblem.right →
        Generalizes exampleOneProblem.metaType u p := by
  exact antiUnifyReference_correct exampleOneProblem
    example_one_initial_wellFormed example_one_initial_fresh

end Examples

end Papers.higher_order_pattern_anti_unification
