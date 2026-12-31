module

/- Jaffar, Maghareh, Godboley and Ha, TracerX: Dynamic Symbolic Execution
with Interpolation, arXiv:2012.00556v1, §§4–5. Independent mathematical
formalization. Original Lean code MIT OR Apache-2.0. -/

public import Papers.tracerx_fase_2020.Report.Traversal

@[expose] public section
namespace Papers.tracerx_fase_2020.Report.Example

/-- Current values of x, y and z at the split in Figure 8. -/
abbrev Store := Int × Int × Int

/-- Conjuncts in the two guard queries. The printed interval is one conjunct. -/
inductive Fact where
  | range | zeroY | oneZ | atB | positive | nonpositive | leftX | rightX | upper | lower
  deriving DecidableEq

open Fact

/-- Figure 8 inequalities over mathematical integers. -/
def test : Fact → Store → Bool
  | range, (x,_,_) => decide (-1 < x ∧ x < 2)
  | zeroY, (_,y,_) => y == 0
  | oneZ, (_,_,z) => z == 1
  | .atB, (_,y,z) => decide (y = 1 ∧ z = 2)
  | positive, (x,_,_) => decide (0 < x)
  | nonpositive, (x,_,_) => decide (x ≤ 0)
  | leftX, (x,_,_) => decide (-4 < x ∧ x < 5)
  | rightX, (x,_,_) => decide (-6 < x ∧ x < 3)
  | upper, (_,y,z) => decide (y < z + 33)
  | lower, (_,y,z) => decide (y > z - 2)

/-- Propositional meaning for the finite solver interface. -/
def eval (a : Fact) (s : Store) := test a s = true

/-- Representatives of all joint truth patterns of the x predicates. -/
def xs : List Int := [-6,-5,-3,0,1,2,3,5]

/-- Representatives for both incoming contexts and the three ranges of y-z. -/
def pairs : List (Int × Int) :=
  [(1,2), (0,1), (0,2), (0,0), (0,-33), (-1,1), (1,1), (34,1), (-2,0), (2,0), (33,0)]

/-- The solver ranges over truth patterns, not a bounded integer domain. -/
def stores : List Store := xs.flatMap fun x => pairs.map fun p => (x,p)

theorem representatives (s : Store) :
    ∃ t ∈ stores, ∀ a : Fact, test a t = test a s := by
  obtain ⟨x,y,z⟩ := s
  have hx : ∃ u ∈ xs, (-1 < u ∧ u < 2 ↔ -1 < x ∧ x < 2) ∧
      (0 < u ↔ 0 < x) ∧ (-4 < u ∧ u < 5 ↔ -4 < x ∧ x < 5) ∧
      (-6 < u ∧ u < 3 ↔ -6 < x ∧ x < 3) := by
    simp [xs]
    omega
  have hp : ∃ p ∈ pairs, (p.1 = 0 ↔ y = 0) ∧ (p.2 = 1 ↔ z = 1) ∧
      (p.1 = 1 ∧ p.2 = 2 ↔ y = 1 ∧ z = 2) ∧
      (p.1 < p.2 + 33 ↔ y < z + 33) ∧ (p.1 > p.2 - 2 ↔ y > z - 2) := by
    by_cases h : y = 1 ∧ z = 2
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨(1,2), List.mem_cons_self, .rfl, .rfl, .rfl, .rfl, .rfl⟩
    · simp [pairs,h]
      omega
  obtain ⟨u,hu,h₁,h₂,h₃,h₄⟩ := hx
  obtain ⟨⟨v,w⟩,hp,h₅,h₆,h₇,h₈,h₉⟩ := hp
  refine ⟨(u,v,w), List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨_,hp,rfl⟩⟩, ?_⟩
  intro a
  cases a <;> apply Bool.eq_iff_iff.mpr <;> simp [test] <;> omega

/-- Variable numbers 0,1,2 stand for x,y,z respectively. -/
def logic : Logic Fact where
  vars
    | zeroY => [1]
    | oneZ => [2]
    | .atB | upper | lower => [1,2]
    | _ => [0]
  entails p q := stores.all fun s =>
    !(p.all fun a => test a s) || (q.all fun a => test a s)

theorem exact_query : Exact logic eval := by
  intro p q
  simp only [logic, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hp
    obtain ⟨t,ht,agree⟩ := representatives s
    have u := h t ht
    simp only [agree] at u
    exact u.resolve_left (by simpa [holds, eval] using hp)
  · intro h s _
    by_cases hp : holds eval p s
    · exact .inr (h s hp)
    · left
      simpa [holds, eval] using hp

/-- Assertion at both leaves of the example. -/
def target (x y z : Int) : Prop := -3 < x ∧ x < 6 ∧ y < z

theorem assignments (x y z : Int) :
    (target (x+1) y (z+33) ↔ holds eval [leftX,upper] (x,y,z)) ∧
    (target (x+3) (-y) (-z+2) ↔ holds eval [rightX,lower] (x,y,z)) := by
  simp [target, holds, eval, test]
  omega

/-- At 2a. The independent t > 1 component has been projected away. -/
def incoming := [range,zeroY,oneZ]

/-- Undo the two assumptions and combine the resulting summaries. -/
def learned : Answer Fact :=
  match backProp logic incoming (.assume positive nonpositive) (.summary [leftX,upper]),
        backProp logic incoming (.assume nonpositive positive) (.summary [rightX,lower]) with
  | .summary a, .summary b => .summary (a ++ b)
  | _, _ => .error

theorem computation :
    core logic (incoming ++ [positive]) [leftX,upper] = incoming ∧
    core logic (incoming ++ [nonpositive]) [rightX,lower] = incoming ∧
    learned = .summary [range,upper,range,lower] := by
  decide +kernel

/-- Interpret only successful summaries as reusable. -/
def covers (q : Answer Fact) (s : Store) : Prop :=
  match q with
  | .summary p => holds eval p s
  | _ => False

theorem reuse (x : Int) (hx : -1 < x ∧ x < 2) :
    covers learned (x,0,1) ∧ covers learned (x,1,2) ∧ ¬ holds eval incoming (x,1,2) := by
  rw [computation.2.2]
  simp [covers, holds, eval, test, incoming, hx]

theorem safe_suffix (x y z : Int) (h : covers learned (x,y,z)) :
    if 0 < x then target (x+1) y (z+33) else target (x+3) (-y) (-z+2) := by
  rw [computation.2.2] at h
  simp [covers, holds, eval, test] at h
  split <;> unfold target <;> omega

/-- Projecting t away is exact for both incoming branches. -/
theorem independent_t (x : Int) :
    ((∃ t : Int, 0 < t ∧ -1 < x ∧ x < 2 ∧ 1 < t) ↔ -1 < x ∧ x < 2) ∧
    ((∃ t : Int, 0 < t ∧ -1 < x ∧ x < 2 ∧ t ≤ 1) ↔ -1 < x ∧ x < 2) := by
  exact ⟨⟨fun ⟨_,_,a,b,_⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨2,by decide,a,b,by decide⟩⟩,
    ⟨fun ⟨_,_,a,b,_⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨1,by decide,a,b,by decide⟩⟩⟩

/-- The second incoming context after projecting out t. -/
def incomingB := [range, atB]

/-- Guard fork at location 2. The two leaves use the exact assignment
preimages proved in assignments. The cache keys can represent the printed
point numbers or distinguish the two different outgoing assignments. -/
def forkAt (l r : Nat) (ctx : List Fact) : SET Fact :=
  .fork 2 ctx (.assume positive nonpositive)
    (.leaf l (ctx ++ [positive]) [leftX, upper])
    (.assume nonpositive positive)
    (.leaf r (ctx ++ [nonpositive]) [rightX, lower])

/-- Distinguish the two assignment sites to reproduce the prose computation. -/
def suffix := forkAt 30 31

/-- The positive and nonpositive guards cannot both hold. -/
def impossible (p : List Fact) := logic.entails p [positive, nonpositive]

theorem impossible_exact (p : List Fact) :
    impossible p = true ↔ ¬ ∃ s, holds eval p s := by
  rw [impossible, exact_query]
  constructor
  · rintro h ⟨⟨x,y,z⟩, hp⟩
    have bad := h _ hp
    simp [holds, eval, test] at bad
    omega
  · exact fun h s hp => False.elim (h ⟨s,hp⟩)

/-- Actual completed summaries at the end of the first visit. -/
def cacheA : Table Fact :=
  [(2,[range,upper,range,lower]), (31,[rightX,lower]), (30,[leftX,upper])]

theorem first_visit :
    dsei logic impossible (suffix incoming) [] =
      (.summary [range,upper,range,lower], cacheA) := by decide +kernel

/-- The second invocation returns from the cache for any continuation.
The unweakened incoming context would miss. -/
theorem cache_hit (work : Unit → Answer Fact × Table Fact) :
    visit logic impossible 2 incomingB cacheA work =
      (.summary [range,upper,range,lower], cacheA) ∧
    logic.entails incomingB incoming = false := by
  have feasible : impossible incomingB = false := by decide +kernel
  have found : cacheA.find? (fun item =>
      item.1 == 2 && logic.entails incomingB item.2) =
      some (2,[range,upper,range,lower]) := by decide +kernel
  exact ⟨by rw [visit, feasible]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [found],
    by decide +kernel⟩

theorem visits :
    let first := dsei logic impossible (suffix incoming) []
    first.1 = learned ∧ dsei logic impossible (suffix incomingB) first.2 = first := by
  rw [first_visit]
  refine ⟨computation.2.2.symm, ?_⟩
  rw [suffix, forkAt, dsei]
  exact (cache_hit _).1

/-- Example 5.5 identifies equal numbers as the same program point. With
a number-only cache, 3b reuses 3a despite the different assignment.
The resulting summary does not ensure safety for all stores satisfying it.
This witness is outside the two original incoming contexts. -/
theorem numeric_key :
    dsei logic impossible (forkAt 3 3 incoming) [] =
      (.summary [range, upper, range, upper],
        [(2,[range, upper, range, upper]), (3,[leftX, upper])]) ∧
    holds eval [range, upper, range, upper] (0, 0, 2) ∧
    ¬ target (0+3) (-0) (-2+2) := by
  exact ⟨by decide +kernel, by simp [holds, eval, test], by unfold target; decide⟩

end Papers.tracerx_fase_2020.Report.Example
