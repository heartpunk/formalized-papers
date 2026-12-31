module

/- Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
Branching Bisimulation Learning, CAV 2025, pp. 161–184.
https://doi.org/10.1007/978-3-031-98685-7_8
© The Authors 2025, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


@[expose] public section

namespace Papers.branching_bisimulation_learning

variable {S : Type} {step R : S → S → Prop} {r : S → S → Nat}

/-- Definition 1, keeping the initial region out of path matching. -/
def Path (edge : S → S → Prop) (p : Nat → S) : Prop :=
  ∀ n, edge (p n) (p (n+1))

/-- Successive boundaries of nonempty finite blocks, starting at zero. -/
def Cuts (c : Nat → Nat) : Prop := c 0 = 0 ∧ ∀ n, c n < c (n+1)

/-- Definition 4 uses every pair of positions in corresponding blocks. -/
def Matches (rel : S → S → Prop) (p q : Nat → S) : Prop :=
  ∃ a b, Cuts a ∧ Cuts b ∧ ∀ n i j, a n ≤ i → i < a (n+1) →
    b n ≤ j → j < b (n+1) → rel (p i) (q j)

/-- Definition 4. Equivalence gives the opposite direction by swapping starts. -/
def Bisim (edge rel : S → S → Prop) (label : S → S → Prop) : Prop :=
  Equivalence rel ∧ (∀ s t, rel s t → label s t) ∧
    ∀ p, Path edge p → ∀ t, rel (p 0) t →
      ∃ q, q 0 = t ∧ Path edge q ∧ Matches rel p q

/-- A constructive version of a single application of equations 1–3. -/
inductive Move (edge rel : S → S → Prop) (rank : S → S → Nat) (s u t : S) where
  | both (v : S) (ht : edge t v) (hu : rel u v)
  | left (hs : rel s u) (lt : rank u u < rank s s)
  | right (v : S) (ht : edge t v) (htv : rel t v) (lt : rank u v < rank u t)

/-- Selector for local moves, with no information about paths. -/
abbrev Select (edge rel : S → S → Prop) (rank : S → S → Nat) :=
  (s u t : S) → rel s t → edge s u → Move edge rel rank s u t

/-- A prefix of the matching path, ending at the *start* of the next block. -/
structure Block (edge rel : S → S → Prop) (p : Nat → S) (n : Nat) (t : S) where
  /-- Next left boundary. -/
  next : Nat
  /-- Left progress. -/
  later : n < next
  /-- Number of right steps. -/
  len : Nat
  /-- Right progress. -/
  pos : 0 < len
  /-- Right trace including the endpoint. -/
  out : Nat → S
  /-- Right initial state. -/
  start : out 0 = t
  /-- Every step before the endpoint is legal. -/
  steps : ∀ i, i < len → edge (out i) (out (i+1))
  /-- Every pair in this block is related. -/
  cross : ∀ i j, n ≤ i → i < next → j < len → rel (p i) (out j)
  /-- Starting relation for the next block. -/
  finish : rel (p next) (out len)

variable (e : Equivalence R) (pick : Select step R r) {p : Nat → S} (hp : Path step p)

include e pick hp in
/-- Skip left steps by diagonal descent. When the left index is stationary,
right steps strictly lower the second component of the lexicographic measure. -/
def block (n : Nat) (t : S) (h : R (p n) t) : Block step R p n t :=
  match pick _ _ _ h (hp n) with
  | .both v ht hu =>
    ⟨n+1, Nat.lt_succ_self _, 1, Nat.zero_lt_succ _, fun j => if j = 0 then t else v,
      rfl, by intro i hi; have : i = 0 := by omega
              subst i; exact ht,
      by intro i j hi hi' hj
         have : i = n := by omega
         have : j = 0 := by omega
         subst i j; exact h, hu⟩
  | .left hs lt =>
    let b := block (n+1) t (e.trans (e.symm hs) h)
    ⟨b.next, Nat.lt_trans (Nat.lt_succ_self n) b.later, b.len, b.pos, b.out,
      b.start, b.steps, by
        intro i j hi hi' hj
        by_cases eq : i = n
        · subst i
          exact e.trans hs (b.cross _ j (Nat.le_refl _) b.later hj)
        exact b.cross i j (by omega) hi' hj, b.finish⟩
  | .right v ht htv lt =>
    let b := block n v (e.trans h htv)
    ⟨b.next, b.later, b.len+1, Nat.zero_lt_succ _, fun j =>
      match j with | 0 => t | k+1 => b.out k,
      rfl, by
        intro i hi
        cases i with
        | zero => change step t (b.out 0); rw [b.start]; exact ht
        | succ k => exact b.steps k (by omega),
      by
        intro i j hi hi' hj
        cases j with
        | zero =>
          have hr := b.cross i 0 hi hi' b.pos
          rw [b.start] at hr
          exact e.trans hr (e.symm htv)
        | succ k => exact b.cross i k hi hi' (by omega), b.finish⟩
termination_by (r (p n) (p n), r (p (n+1)) t)

/-- Every position occurs in a block, without a boundedness assumption on lengths. -/
theorem covered {c : Nat → Nat} (hc : Cuts c) (i : Nat) :
    ∃ n, c n ≤ i ∧ i < c (n+1) := by
  induction i with
  | zero => exact ⟨0, Nat.le_of_eq hc.1, by have := hc.2 0; rw [hc.1] at this; exact this⟩
  | succ i ih =>
    obtain ⟨n, h, h'⟩ := ih
    by_cases hlt : i+1 < c (n+1)
    · exact ⟨n, by omega, hlt⟩
    exact ⟨n+1, by omega, by have := hc.2 (n+1); omega⟩
/-- Locate the unique current block using its successor boundary. -/
def locate (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let n := locate c i
    if i+1 < c (n+1) then n else n+1

/-- Overlapping endpoints give the same output by the link condition. -/
theorem flatten {c : Nat → Nat} (hc : Cuts c) (out : Nat → Nat → S)
    (link : ∀ n, out n (c (n+1) - c n) = out (n+1) 0) :
    ∃ q : Nat → S, ∀ n i, c n ≤ i → i ≤ c (n+1) → q i = out n (i - c n) := by
  have bounds (i : Nat) : c (locate c i) ≤ i ∧ i < c (locate c i + 1) := by
    induction i with
    | zero => rw [locate]; exact ⟨Nat.le_of_eq hc.1, Nat.lt_of_le_of_lt (Nat.zero_le _) (hc.2 0)⟩
    | succ i ih =>
      rw [locate]
      by_cases hit : i+1 < c (locate c i + 1)
      · rw [ite_eq_left hit]; exact ⟨Nat.le_succ_of_le ih.1, hit⟩
      rw [ite_eq_right hit]
      exact ⟨Nat.le_of_not_lt hit, Nat.lt_of_le_of_lt ih.2 (hc.2 _)⟩
  have mono {i j} (h : i < j) : c (i+1) ≤ c j := by
    change i+1 ≤ j at h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hc.2 j))
  refine ⟨fun i => out (locate c i) (i - c (locate c i)), ?_⟩
  intro n i hlo hhi
  dsimp
  have := bounds i
  rcases Nat.lt_trichotomy (locate c i) n with lt | eq | gt
  · exact False.elim (Nat.not_le_of_lt this.2 (Nat.le_trans (mono lt) hlo))
  · rw [eq]
  have le := mono gt
  have eq : locate c i = n + 1 := by
    apply Nat.le_antisymm _ gt
    exact Nat.le_of_not_lt fun h =>
      Nat.not_le_of_lt (hc.2 (n+1)) (Nat.le_trans (mono h) (Nat.le_trans this.1 hhi))
  rw [eq, Nat.le_antisymm hhi (Nat.le_trans le this.1), Nat.sub_self, link]

/-- Assemble matching blocks into an infinite path with two explicit cuts. -/
theorem assemble (a : Nat → Nat) (t : Nat → S)
    (b : ∀ n, Block step R p (a n) (t n)) (ha : a 0 = 0)
    (hn : ∀ n, a (n+1) = (b n).next)
    (ht : ∀ n, t (n+1) = (b n).out (b n).len) :
    ∃ q, q 0 = t 0 ∧ Path step q ∧ Matches R p q := by
  let c : Nat → Nat := Nat.rec 0 fun n acc => acc + (b n).len
  have cs (n) : c (n+1) = c n + (b n).len := rfl
  have hc : Cuts c := ⟨rfl, fun n => by rw [cs]; exact Nat.lt_add_of_pos_right (b n).pos⟩
  have hcuts : Cuts a := ⟨ha, fun n => by rw [hn]; exact (b n).later⟩
  obtain ⟨q, hq⟩ := flatten hc (fun n => (b n).out) (by
    intro n
    rw [cs, Nat.add_sub_cancel_left, (b (n+1)).start, ht])
  refine ⟨q, ?_, ?_, a, c, hcuts, hc, ?_⟩
  · rw [hq 0 0 (Nat.le_refl _) (Nat.zero_le _), Nat.zero_sub, (b 0).start]
  · intro i
    obtain ⟨n, hlo, hhi⟩ := covered hc i
    rw [hq n i hlo (Nat.le_of_lt hhi), hq n (i+1) (by omega) hhi,
        show i+1 - c n = i - c n + 1 by omega]
    apply (b n).steps
    rw [cs] at hhi
    omega
  · intro n i j hi hi' hj hj'
    rw [hq n j hj (Nat.le_of_lt hj')]
    rw [hn] at hi'
    rw [cs] at hj'
    exact (b n).cross _ _ hi hi' (by omega)

/-- Constructive Theorem 2 given a selector for the three local alternatives. -/
theorem selected {obs : S → S → Prop} (equiv : Equivalence R)
    (labels : ∀ s t, R s t → obs s t) (moves : Select step R r) : Bisim step R obs := by
  refine ⟨equiv, labels, ?_⟩
  intro path valid t h
  let Cursor := {z : Nat × S // R (path z.1) z.2}
  let build := fun z : Cursor => block equiv moves valid z.val.1 z.val.2 z.property
  let advance := fun z : Cursor =>
    (⟨((build z).next, (build z).out (build z).len), (build z).finish⟩ : Cursor)
  let series : Nat → Cursor := Nat.rec ⟨(0,t), h⟩ fun _ => advance
  exact assemble (fun n => (series n).val.1) (fun n => (series n).val.2)
    (fun n => build (series n)) rfl (fun _ => rfl) (fun _ => rfl)
end Papers.branching_bisimulation_learning
