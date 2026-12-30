module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Example 1 and Lemma 4,
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.Matcher

public section

namespace Papers.higher_order_pattern_anti_unification

namespace Examples

/-- The base type used in the paper's first example and collision counterexample. -/
def ι : Ty := .base "ι"
/-- The type of a function from the example base type to itself. -/
def unary : Ty := .arr ι ι
/-- The curried type of a binary operation on the example base type. -/
def binary : Ty := .arr ι unary
/-- The opened binder x of the examples. -/
def x : Symbol := ⟨"x", ι⟩
/-- The opened binder y of the examples. -/
def y : Symbol := ⟨"y", ι⟩
/-- The binary rigid head f used in the example result and collision inputs. -/
def f : Symbol := ⟨"f", binary⟩
/-- The unary rigid head g used in the first example's disagreements. -/
def g : Symbol := ⟨"g", unary⟩
/-- The binary rigid head h on the right side of the example disagreements. -/
def h : Symbol := ⟨"h", binary⟩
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

/-- The result printed in Example 1 (first bullet); the complete transition
sequence and its two instance witnesses are not yet formalized. -/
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
      [(firstDisagreement, secondDisagreement), (firstRight, firstRight)] = none := by decide +kernel

/-- Convert a free variable into a binder at depth k. Existing bound
indices that cross the inserted binder are raised. -/
def abstractFree (v : Symbol) (k : Nat) : Term → Term
  | .bound i => .bound (if i < k then i else i + 1)
  | .free w => if v = w then .bound k else .free w
  | .const c => .const c
  | .lam a b => .lam a (abstractFree v (k + 1) b)
  | .app t u => .app (abstractFree v k t) (abstractFree v k u)

/-- Abstract and bind the selected free symbols in the specified order. -/
def close (vs : List Symbol) (t : Term) : Term :=
  vs.foldr (fun v b => .lam v.ty (abstractFree v 0 b)) t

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

end Examples

end Papers.higher_order_pattern_anti_unification
