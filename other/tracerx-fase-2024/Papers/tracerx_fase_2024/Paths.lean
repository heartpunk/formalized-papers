module

/- Arpita Dutta, Rasool Maghareh, Joxan Jaffar, Sangharatna Godboley and Xiao Liang Yu,
TracerX: Pruning Dynamic Symbolic Execution with Deletion and Weakest Precondition
Interpolation (Competition Contribution), FASE 2024, pp. 320–325, §1.
https://doi.org/10.1007/978-3-031-57259-3_19
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Independent formalization, counterexamples and repairs. Original Lean code MIT OR Apache-2.0.
-/

public import Std

@[expose] public section
namespace Papers.tracerx_fase_2024

/-- A path contains exactly the two instruction forms on p. 322.
An assignment acts on the store. A disabled assumption blocks that path. -/
inductive Stmt (S : Type)
  | assign (update : S → S)
  | assume (test : S → Bool)

/-- Finite execution trees. Branch guards are explicit assumption edges.
Forking explores both children, including infeasible branches. -/
inductive Tree (S : Type)
  | leaf
  | step (op : Stmt S) (rest : Tree S)
  | fork (left right : Tree S)

variable {S : Type}

/-- Forward execution of a path. -/
def run : List (Stmt S) → S → Option S
  | [], s => some s
  | .assign f :: p, s => run p (f s)
  | .assume b :: p, s => if b s then run p s else none

/-- One backward step, with implication for blocked paths. -/
def pre (op : Stmt S) (q : S → Bool) (s : S) : Bool :=
  match op with
  | .assign f => q (f s)
  | .assume b => !b s || q s

/-- Backward pass from a target at the end of a path. -/
def pathWP (p : List (Stmt S)) (q : S → Bool) : S → Bool :=
  p.foldr pre q

theorem path_exact (p : List (Stmt S)) (q : S → Bool) (s : S) :
    pathWP p q s = true ↔ ∀ t, run p s = some t → q t = true := by
  induction p generalizing s with
  | nil => simp [pathWP, run]
  | cons op p ih =>
    cases op with
    | assign f => exact ih (f s)
    | assume b =>
      cases h : b s <;> simp [pathWP, pre, run, h] <;> exact ih s

/-- Generate the entire root-to-leaf list from the tree itself. -/
def paths : Tree S → List (List (Stmt S))
  | .leaf => [[]]
  | .step op subtree => (paths subtree).map (op :: ·)
  | .fork l r => paths l ++ paths r

/-- Section 1.1 tree interpolation, specialized here to exact path preconditions. -/
def treeWP (t : Tree S) (q : S → Bool) (s : S) : Bool :=
  (paths t).all fun p => pathWP p q s

/-- Independent forward semantics, collecting every feasible leaf in order. -/
def outcomes : Tree S → S → List S
  | .leaf, s => [s]
  | .step (.assign f) t, s => outcomes t (f s)
  | .step (.assume b) t, s => if b s then outcomes t s else []
  | .fork l r, s => outcomes l s ++ outcomes r s

theorem paths_complete (t : Tree S) (s z : S) :
    z ∈ outcomes t s ↔ ∃ p ∈ paths t, run p s = some z := by
  induction t generalizing s with
  | leaf => simp [outcomes, paths, run, eq_comm]
  | step op t ih =>
    have e : (∃ p ∈ paths (.step op t), run p s = some z) ↔
        ∃ p ∈ paths t, run (op :: p) s = some z := by
      constructor
      · rintro ⟨p,hp,hz⟩
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact ⟨q,hq,hz⟩
      · rintro ⟨p,hp,hz⟩
        exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩, hz⟩
    rw [e]
    cases op with
    | assign f => exact ih (f s)
    | assume b => cases h : b s <;> simp [outcomes, run, h, ih]
  | fork l r il ir => simp [outcomes, paths, il, ir, or_and_right, exists_or]

theorem tree_exact (t : Tree S) (q : S → Bool) (s : S) :
    treeWP t q s = true ↔ ∀ z ∈ outcomes t s, q z = true := by
  simp only [treeWP, List.all_eq_true, path_exact, paths_complete]
  constructor
  · rintro h z ⟨p,hp,hz⟩
    exact h p hp z hz
  · exact fun h p hp z hz => h z ⟨p,hp,hz⟩

/-- Every sufficient predicate implies this computed precondition.
No claim about computational complexity follows from this implication. -/
theorem most_general (t : Tree S) (q c : S → Bool) :
    (∀ s, c s = true → ∀ z ∈ outcomes t s, q z = true) ↔
    (∀ s, c s = true → treeWP t q s = true) := by
  simp only [tree_exact]

/-- Encode a binary conditional with complementary guards. -/
def branch (b : S → Bool) (l r : Tree S) : Tree S :=
  .fork (.step (.assume b) l) (.step (.assume (fun s => !b s)) r)

theorem outcomes_branch (b : S → Bool) (l r : Tree S) (s : S) :
    outcomes (branch b l r) s = if b s then outcomes l s else outcomes r s := by
  cases h : b s <;> simp [branch, outcomes, h]

/-- The satisfaction witness for the liberal WP must itself reach a leaf. -/
theorem feasible_target (p : List (Stmt S)) (q : S → Bool)
    (h : ∃ s t, pathWP p q s = true ∧ run p s = some t) :
    ∃ t, q t = true := by
  obtain ⟨s,t,hp,hr⟩ := h
  exact ⟨t, (path_exact p q s).mp hp t hr⟩

/-- A blocked path has true liberal WP even for an impossible target. -/
theorem blocked_target :
    let p : List (Stmt Bool) := [.assume (fun _ => false)]
    let q : Bool → Bool := fun _ => false
    (∀ s, pathWP p q s = true ∧ run p s = none) ∧ ¬ ∃ t, q t = true := by
  exact ⟨fun _ => ⟨rfl,rfl⟩, fun ⟨_,h⟩ => Bool.false_ne_true h⟩

end Papers.tracerx_fase_2024
