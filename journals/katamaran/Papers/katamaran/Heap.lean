module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Monads

public section

namespace Papers.katamaran

/-!
§4, Figs. 14–15. The chunk type can be a dependent sum of names with their
argument tuples. In both interpreters we retain multiplicity and remove exactly
one occurrence at a time. Each alternative keeps the order of the other cells.
-/

variable {C A : Type} {w u : World}

/-- Shallow chunks and their symbolic counterparts. -/
abbrev Cells (C : Type) (w : World) := List (Sym C w)

/-- Instantiate every chunk. -/
@[expose] def realize (i : Val w) (cs : Cells C w) : List C := cs.map (Term.eval i.val)

/-- Move the heap to a future world. -/
@[expose] def move (a : Arrow w u) (cs : Cells C w) : Cells C u :=
  cs.map (fun c => persist c a)

/-- A compatible extension preserves the instantiated heap. -/
theorem realize_move {i : Val w} (a : Arrow w u) (j : Val u) (h : a.pull j = i)
    (cs : Cells C w) : realize j (move a cs) = realize i cs := by
  simp [move, realize, List.map_map, Function.comp_def, eval_persist a j h]

/-- Enumerate indices, represented by the chosen cell and the ordered remainder. -/
@[expose] def picks {D : Type 1} : List D → List (D × List D)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map (fun p => (p.1, x :: p.2))

/-- Characterization of all the indexed choices, including duplicate cells. -/
theorem mem_picks {D : Type 1} (h : List D) (c : D) (r : List D) :
    (c, r) ∈ picks h ↔ ∃ l t, h = l ++ c :: t ∧ r = l ++ t := by
  induction h generalizing r with
  | nil => simp [picks]
  | cons x xs ih =>
    constructor
    · intro hp
      rcases List.mem_cons.mp hp with h | h
      · cases h
        exact ⟨[], _, rfl, rfl⟩
      · obtain ⟨⟨y, ys⟩, hys, e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨l, t, a, b⟩ := (ih ys).mp hys
        exact ⟨x :: l, t, by simp [a], by simp [b]⟩
    · rintro ⟨_ | ⟨z, l⟩, t, h, rfl⟩
      · cases h
        exact List.mem_cons_self
      · obtain ⟨rfl, h'⟩ := List.cons.inj h
        exact List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨_, (ih _).mpr ⟨l, t, h', rfl⟩, rfl⟩)

/-- Fig. 15 consume interpreted by angelic choice of an index followed by equality. -/
@[expose] def takeChunk (c : C) (h : List C) (k : List C → Prop) : Prop :=
  ∃ l x t, h = l ++ x :: t ∧ c = x ∧ k (l ++ t)

/-- Consume a separating conjunction left to right. -/
@[expose] def consume : List C → List C → (List C → Prop) → Prop
  | [], h, k => k h
  | c :: cs, h, k => takeChunk c h fun r => consume cs r k

/-- Producing chunks is iterated cons. -/
@[expose] def produce (cs h : List C) : List C := cs ++ h

/-- A successful consume leaves a frame, with multiplicity accounted for. -/
theorem consume_frame {cs h : List C} {k : List C → Prop} (a : consume cs h k) :
    ∃ r, h.Perm (produce cs r) ∧ k r := by
  induction cs generalizing h with
  | nil => exact ⟨h, .refl _, a⟩
  | cons c cs ih =>
    obtain ⟨l, x, t, rfl, rfl, hr⟩ := a
    obtain ⟨r, perm, hk⟩ := ih hr
    exact ⟨r, (List.perm_middle).trans (perm.cons _), hk⟩

/-- Search does not invalidate a strengthening of the continuation. -/
theorem consume_mono (cs h : List C) {k l : List C → Prop}
    (f : ∀ r, k r → l r) (a : consume cs h k) : consume cs h l := by
  induction cs generalizing h with
  | nil => exact f h a
  | cons c cs ih =>
    obtain ⟨xs, x, ys, hx, hcx, hk⟩ := a
    exact ⟨xs, x, ys, hx, hcx, ih _ hk⟩

/-- Finite angelic choice. The empty heap has no successful alternative. -/
@[expose] def alternatives {D : Type 1} {G : Type} (f : D → Tree G) : List D → Tree G
  | [] => .bot
  | x :: xs => .disj (f x) (alternatives f xs)

/-- Satisfaction extracts a successful alternative and its index witness. -/
theorem sat_alternatives {D : Type 1} {G : Type} (f : D → Tree G) (xs : List D) (g : G) :
    (alternatives f xs).sat g ↔ ∃ x ∈ xs, (f x).sat g := by
  induction xs with
  | nil => simp [alternatives, Tree.sat]
  | cons x xs ih => simp [alternatives, Tree.sat, ih]

/-- Symbolic version of Fig. 15. Equality tests use the solver rather than host
decidable equality. Unification affects every remaining argument. -/
@[expose] def searchS (solve : Solver) {w : World} :
    Cells C w → Cells C w → S (Cells C) w
  | [], h => fun k => k (Arrow.id w) h
  | c :: cs, h => fun k =>
    alternatives (fun p =>
      guard solve .angelic w [.eq c p.1] fun a _ =>
        searchS solve (move a cs) (move a p.2) (fun b => k (a.then b))) (picks h)
termination_by cs _ => cs.length
decreasing_by simp [move]

/-- Refinement for the symbolic heap heuristic. -/
theorem refine_search {solve : Solver} (ok : Pointwise.Spec solve)
    {w : World} (i : Val w) (cs h : Cells C w) (k : Box (Post (Cells C)) w) (l : List C → Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ r, satisfies j (k a r) (l (realize j r))) :
    satisfies i (searchS solve cs h k) (consume (realize i cs) (realize i h) l) := by
  cases cs with
  | nil =>
    rw [searchS]
    exact post _ i rfl h
  | cons c cs =>
    rw [searchS]
    intro hs
    obtain ⟨⟨x, r⟩, hp, hx⟩ := (sat_alternatives _ _ _).mp hs
    obtain ⟨xs, ys, hh, hr⟩ := (mem_picks _ _ _).mp hp
    have aux : c.eval i.val = x.eval i.val ∧ consume (realize i cs) (realize i r) l := by
      refine refine_assert ok i [.eq c x] _ ((holds_one _ _)) ?_ hx
      intro u a j hj
      rw [← realize_move a j hj cs, ← realize_move a j hj r]
      exact refine_search ok j (move a cs) (move a r) (fun b => k (a.then b)) l
        (fun b i' hi' => post _ _ (a.compat b hj hi'))
    rw [hh]
    refine ⟨realize i xs, x.eval i.val, realize i ys, by simp [realize], aux.1, ?_⟩
    simpa only [hr, realize, List.map_append] using aux.2
termination_by cs.length
decreasing_by simp [move]


/-- Fast path for an empty footprint. Exposing this equation by computation lets
the pure fragment reduce without unfolding a well-founded recursion. -/
@[expose] def consumeS (solve : Solver) (cs h : Cells C w) : S (Cells C) w :=
  match cs with
  | [] => fun k => k (Arrow.id w) h
  | c :: rest => searchS solve (c :: rest) h

/-- The fast path computes the same symbolic proposition as the uniform search. -/
theorem consumeS_eq (solve : Solver) (cs h : Cells C w) :
    consumeS solve cs h = searchS solve cs h := by
  cases cs with
  | nil => rw [consumeS, searchS]
  | cons => rfl

/-- Heap consumption refinement including the fast path. -/
theorem refine_consume {solve : Solver} (ok : Pointwise.Spec solve)
    (i : Val w) (cs h : Cells C w) (k : Box (Post (Cells C)) w) (l : List C → Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ r, satisfies j (k a r) (l (realize j r))) :
    satisfies i (consumeS solve cs h k) (consume (realize i cs) (realize i h) l) := by
  rw [consumeS_eq]
  exact refine_search ok i cs h k l post

end Papers.katamaran
