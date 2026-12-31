module

/- Arpita Dutta, Rasool Maghareh, Joxan Jaffar, Sangharatna Godboley and Xiao Liang Yu,
TracerX: Pruning Dynamic Symbolic Execution with Deletion and Weakest Precondition
Interpolation (Competition Contribution), FASE 2024, pp. 320–325, §1.
https://doi.org/10.1007/978-3-031-57259-3_19
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Independent formalization, counterexamples and repairs. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.tracerx_fase_2024.Interpolation

@[expose] public section
namespace Papers.tracerx_fase_2024

/-- Three independent Boolean variables x, y and z. -/
abbrev Bits := Bool × Bool × Bool

/-- Exhaustive domain, including both guard outcomes. -/
def cube : Space Bits where
  states := [true,false].flatMap fun x =>
    [true,false].flatMap fun y => [true,false].map fun z => (x,y,z)
  complete := by
    rintro ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> decide

/-- Variable x. -/
def ax : Atom Bits := ⟨[0], fun s => s.1⟩
/-- Variable y. -/
def ay : Atom Bits := ⟨[1], fun s => s.2.1⟩
/-- Variable z. -/
def az : Atom Bits := ⟨[2], fun s => s.2.2⟩
/-- Equality connects x and y in the target. -/
def same : Atom Bits := ⟨[0,1], fun s => s.1 == s.2.1⟩

/-- A single assumption requiring x. -/
def assumeX : Program Bits := .step (.assume ax) .leaf

/-- The connected reading groups the incoming y and z separately.
Both are guard-independent. Only the independent target z survives.
This example does not depend on taking an empty replacement. -/
theorem connected_failure :
    let p := [ay,az]
    let q := [same,az]
    let bad : Bits := (true,false,true)
    entails cube (holds p) (treeWP (erase assumeX) (holds q)) = true ∧
    holds (candidate cube .connected assumeX p q) bad = true ∧
    treeWP (erase assumeX) (holds q) bad = false ∧
    prune cube .connected assumeX p q [az] = false ∧
    prune cube .connected assumeX p q p = true := by
  decide

/-- A genuine two-path tree whose common target is x or y. -/
def splitZ : Program Bits :=
  .fork (.step (.assume az) .leaf)
        (.step (.assume ⟨[2], fun s => !s.2.2⟩) .leaf)

/-- A target that cannot be expressed as a subset of the incoming conjuncts. -/
def eitherBit : Atom Bits := ⟨[0,1], fun s => s.1 || s.2.1⟩

/-- This time replacement strictly improves reuse. No subset of the old
context both covers the new context and suffices for this target. -/
theorem beyond_deletion (mode : Grouping) :
    prune cube mode splitZ [ax,ay] [eitherBit] [eitherBit] = true ∧
    ¬ ∃ q : Formula Bits, q ⊆ [ax,ay] ∧
      entails cube (holds [eitherBit]) (holds q) = true ∧
      entails cube (holds q) (treeWP (erase splitZ) (holds [eitherBit])) = true := by
  constructor
  · cases mode <;> decide
  · rintro ⟨q,sub,fresh,safe⟩
    have hx := (entails_exact _ _ _).mp fresh (false,true,false) (by decide)
    have hy := (entails_exact _ _ _).mp fresh (true,false,false) (by decide)
    have empty : holds q (false,false,false) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      have hm := sub ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact False.elim (Bool.false_ne_true (List.all_eq_true.mp hx ax ha))
      · exact False.elim (Bool.false_ne_true (List.all_eq_true.mp hy ay ha))
    exact Bool.false_ne_true ((entails_exact _ _ _).mp safe _ empty)

/-- The two interpretations of grouping do not always yield equivalent summaries.
The target z is independent of the guard x. With x, y and z in a single
incoming block that block is kept, while separating them permits dropping y. -/
theorem grouping_matters :
    prune cube .minimum assumeX [ax,ay,az] [az] [ax,az] = false ∧
    prune cube .connected assumeX [ax,ay,az] [az] [ax,az] = true := by
  decide

/-- With one target block the guard touches the entire target. The replacement
is empty, so the raw candidate accepts even an unsafe valuation. -/
theorem minimum_failure :
    let p := [ay,az]
    let q := [same,az]
    let bad : Bits := (true,false,true)
    entails cube (holds p) (treeWP (erase assumeX) (holds q)) = true ∧
    candidate cube .minimum assumeX p q = [] ∧
    holds (candidate cube .minimum assumeX p q) bad = true ∧
    treeWP (erase assumeX) (holds q) bad = false ∧
    prune cube .minimum assumeX p q [az] = false := by
  exact ⟨by decide, rfl, by decide, by decide, by decide⟩

/-- A safe deletion summary need not imply the approximation. The raw
candidate is safe and covers the old context, so fallback is not responsible.
A fresh context requiring only z can use the deletion but fails the WP check. -/
theorem deletion_can_win (mode : Grouping) :
    let old := [ax,az]
    let deleted := [az]
    let exact := treeWP (erase assumeX) (holds [az])
    let learned := holds (candidate cube mode assumeX old [az])
    deleted ⊆ old ∧
    entails cube (holds old) (holds deleted) = true ∧
    entails cube (holds deleted) exact = true ∧
    entails cube (holds old) learned = true ∧
    entails cube learned exact = true ∧
    entails cube (holds deleted) learned = false ∧
    prune cube mode assumeX old [az] deleted = false := by
  refine ⟨fun a ha => List.mem_cons_of_mem _ ha, ?_⟩
  cases mode <;> decide

end Papers.tracerx_fase_2024
