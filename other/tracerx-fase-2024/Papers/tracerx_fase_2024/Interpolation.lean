module

/- Arpita Dutta, Rasool Maghareh, Joxan Jaffar, Sangharatna Godboley and Xiao Liang Yu,
TracerX: Pruning Dynamic Symbolic Execution with Deletion and Weakest Precondition
Interpolation (Competition Contribution), FASE 2024, pp. 320–325, §1.
https://doi.org/10.1007/978-3-031-57259-3_19
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Independent formalization, counterexamples and repairs. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.tracerx_fase_2024.Paths

@[expose] public section
namespace Papers.tracerx_fase_2024

/-- A conjunct with the variable names read by its expression.
The semantic checker below does not trust these syntactic annotations. -/
structure Atom (S : Type) where
  /-- Variable identifiers, with repetitions permitted. -/
  vars : List Nat
  /-- Executable meaning of the expression. -/
  test : S → Bool

/-- A finite conjunction. -/
abbrev Formula (S : Type) := List (Atom S)

variable {S : Type}

/-- Conjunction with the empty list interpreted as true. -/
def holds (p : Formula S) (s : S) := p.all fun a => a.test s

/-- Syntactic support of a conjunction. -/
def vars (p : Formula S) := p.flatMap Atom.vars

/-- Overlap of variable sets. -/
def overlaps (xs ys : List Nat) := xs.any (ys.contains ·)

/-- Merge exactly those existing blocks touched by the new atom. -/
def insertBlock (a : Atom S) (bs : List (Formula S)) : List (Formula S) :=
  let hit := fun b => overlaps a.vars (vars b)
  (a :: (bs.filter hit).flatten) :: bs.filter (fun b => !hit b)

/-- Two readings of the grouping instruction preceding Eq. (1). -/
inductive Grouping
  | minimum
  | connected

/-- One block minimizes the count on nonempty inputs. The component reading
instead merges conjuncts transitively along shared names. -/
def blocks (mode : Grouping) (p : Formula S) : List (Formula S) :=
  match mode with
  | .minimum => if p.isEmpty then [] else [p]
  | .connected => p.foldr insertBlock []

theorem insert_members (a u : Atom S) (bs : List (Formula S)) :
    u ∈ (insertBlock a bs).flatten ↔ u = a ∨ u ∈ bs.flatten := by
  simp only [insertBlock, List.flatten_cons, List.mem_append, List.mem_cons,
    List.mem_flatten, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ((h | ⟨b,⟨hb,_⟩,hu⟩) | ⟨b,⟨hb,_⟩,hu⟩)
    · exact .inl h
    · exact .inr ⟨b,hb,hu⟩
    · exact .inr ⟨b,hb,hu⟩
  · rintro (h | ⟨b,hb,hu⟩)
    · exact .inl (.inl h)
    · cases e : overlaps a.vars (vars b)
      · exact .inr ⟨b,⟨hb,e⟩,hu⟩
      · exact .inl (.inr ⟨b,⟨hb,e⟩,hu⟩)

theorem blocks_members (mode : Grouping) (p : Formula S) (u : Atom S) :
    u ∈ (blocks mode p).flatten ↔ u ∈ p := by
  cases mode with
  | minimum => cases p <;> simp [blocks]
  | connected =>
    simp only [blocks]
    induction p with
    | nil => simp
    | cons a rest ih => simp only [List.foldr_cons, insert_members, ih, List.mem_cons]

/-- Blocks may not mention a common variable. -/
def Apart (b c : Formula S) : Prop := ∀ v ∈ vars b, v ∉ vars c

theorem different_blocks {bs : List (Formula S)} (h : bs.Pairwise Apart)
    {b c : Formula S} (hb : b ∈ bs) (hc : c ∈ bs) (ne : b ≠ c) : Apart b c := by
  induction bs with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hb with rfl | hbr
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact False.elim (ne rfl)
      · exact head c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact fun v hv hw => head b hbr v hw hv
      · exact ih tail hbr hc

theorem insert_disjoint (a : Atom S) (bs : List (Formula S)) (h : bs.Pairwise Apart) :
    (insertBlock a bs).Pairwise Apart := by
  refine List.pairwise_cons.mpr ⟨?_, h.filter _⟩
  intro c hc v hv hw
  obtain ⟨hc,miss⟩ := List.mem_filter.mp hc
  have no : overlaps a.vars (vars c) = false := Bool.not_eq_true' _ |>.mp miss
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hv
  rcases List.mem_cons.mp hu with rfl | hu
  · have yes : overlaps u.vars (vars c) = true :=
      List.any_eq_true.mpr ⟨v,mem, by simpa using hw⟩
    simp [no] at yes
  · obtain ⟨b,hb,ub⟩ := List.mem_flatten.mp hu
    obtain ⟨hb,hit⟩ := List.mem_filter.mp hb
    have ne : b ≠ c := by
      intro e
      subst b
      simp [no] at hit
    exact different_blocks h hb hc ne v (List.mem_flatMap.mpr ⟨u,ub,mem⟩) hw

theorem blocks_disjoint (mode : Grouping) (p : Formula S) :
    (blocks mode p).Pairwise Apart := by
  cases mode with
  | minimum => cases p <;> simp [blocks]
  | connected =>
    simp only [blocks]
    induction p with
    | nil => exact .nil
    | cons a rest ih => exact insert_disjoint a _ ih

/-- P. 322, three actions. Test target independence first. Replace the
guard-independent group collectively by the guard-independent post blocks.
If that group is absent there is nothing to replace. -/
def replace (mode : Grouping) (ctx : Formula S) (guard : Atom S) (post : Formula S) :
    Formula S :=
  let incoming := blocks mode ctx
  let keep := incoming.filter (fun b => overlaps (vars b) guard.vars)
  let change := incoming.any fun b =>
    !(overlaps (vars b) guard.vars) && overlaps (vars b) (vars post)
  let independent := (blocks mode post).filter fun b => !(overlaps (vars b) guard.vars)
  keep.flatten ++ (if change then independent.flatten else [])

/-- Enumerated state space for the independent finite-state implementation.
The enumeration must cover every value of S. -/
structure Space (S : Type) where
  /-- States checked during strongest postcondition and implication queries. -/
  states : List S
  /-- No state can be left out. -/
  complete : ∀ s, s ∈ states

/-- Instructions retaining the variable information needed by Eq. (1). -/
inductive Instruction (S : Type)
  | assign (write : Nat) (reads : List Nat) (update : S → S)
  | assume (guard : Atom S)

/-- Annotated tree before erasing variable metadata. -/
inductive Program (S : Type)
  | leaf
  | step (op : Instruction S) (tail : Program S)
  | fork (left right : Program S)

/-- Forget metadata, keeping all paths and actual state changes. -/
def erase : Program S → Tree S
  | .leaf => .leaf
  | .step (.assign _ _ f) t => .step (.assign f) (erase t)
  | .step (.assume b) t => .step (.assume b.test) (erase t)
  | .fork l r => .fork (erase l) (erase r)

/-- Pull all target conjuncts through an assignment. -/
def substitute (x : Nat) (reads : List Nat) (f : S → S) (q : Formula S) : Formula S :=
  q.map fun a =>
    ⟨if a.vars.contains x then (a.vars.filter (· != x)) ++ reads else a.vars, a.test ∘ f⟩

theorem substitute_exact (x : Nat) (reads : List Nat) (f : S → S) (q : Formula S) (s : S) :
    holds (substitute x reads f q) s = holds q (f s) := by
  simp [holds, substitute, List.all_map, Function.comp_def]

variable [DecidableEq S]

/-- Exact assignment image as a single atom with conservative support.
This is an explicit representation choice for the incoming context. -/
def image (d : Space S) (ctx : Formula S) (x : Nat) (reads : List Nat) (f : S → S) :
    Atom S :=
  ⟨x :: (reads ++ vars ctx), fun t => d.states.any (fun s => holds ctx s && f s == t)⟩

theorem image_exact (d : Space S) (ctx : Formula S) (x : Nat) (reads : List Nat)
    (f : S → S) (t : S) :
    (image d ctx x reads f).test t = true ↔ ∃ s, holds ctx s = true ∧ f s = t := by
  simp [image, List.any_eq_true, d.complete]

/-- Traverse with forward contexts, then pull each individual leaf summary
back to the root. Fork concatenation keeps both families of path summaries. -/
def learn (d : Space S) (mode : Grouping) (post : Formula S) :
    Program S → Formula S → List (Formula S)
  | .leaf, _ => [post]
  | .step (.assign x reads f) t, ctx =>
    (learn d mode post t [image d ctx x reads f]).map (substitute x reads f)
  | .step (.assume b) t, ctx =>
    (learn d mode post t (ctx ++ [b])).map (replace mode ctx b)
  | .fork l r, ctx => learn d mode post l ctx ++ learn d mode post r ctx

theorem one_per_path (d : Space S) (mode : Grouping) (post : Formula S)
    (t : Program S) (ctx : Formula S) :
    (learn d mode post t ctx).length = (paths (erase t)).length := by
  induction t generalizing ctx with
  | leaf => rfl
  | step op _ ih => cases op <;> simp [learn, erase, paths, ih]
  | fork _ _ il ir => simp [learn, erase, paths, il, ir]

/-- Conjoin every path summary. -/
def candidate (d : Space S) (mode : Grouping) (t : Program S) (ctx post : Formula S) :=
  (learn d mode post t ctx).flatten

/-- Exhaustive implication on a finite state space. -/
def entails (d : Space S) (p q : S → Bool) := d.states.all fun s => !p s || q s

omit [DecidableEq S] in
theorem entails_exact (d : Space S) (p q : S → Bool) :
    entails d p q = true ↔ ∀ s, p s = true → q s = true := by
  simp only [entails, List.all_eq_true, d.complete, true_implies]
  constructor
  · intro h s hs
    simpa [hs] using h s
  · intro h s
    cases e : p s <;> simp [h, e]

/-- Independent repair. Test incoming coverage and subtree safety.
On failure use the original context if safe, otherwise report failure. -/
def checked (d : Space S) (mode : Grouping) (t : Program S) (ctx post : Formula S) :
    Option (Formula S) :=
  let q := candidate d mode t ctx post
  let safe := treeWP (erase t) (holds post)
  if entails d (holds ctx) (holds q) && entails d (holds q) safe then some q
  else if entails d (holds ctx) safe then some ctx else none

theorem checked_sound (d : Space S) (mode : Grouping) (t : Program S)
    (ctx post q : Formula S) (h : checked d mode t ctx post = some q) :
    (∀ s, holds ctx s = true → holds q s = true) ∧
    ∀ s, holds q s = true → ∀ z ∈ outcomes (erase t) s, holds post z = true := by
  unfold checked at h
  dsimp only at h
  split at h
  · rename_i test
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp test
    cases h
    exact ⟨(entails_exact _ _ _).mp a, (most_general _ _ _).mpr ((entails_exact _ _ _).mp b)⟩
  · split at h
    · rename_i test
      cases h
      exact ⟨fun _ h => h, (most_general _ _ _).mpr ((entails_exact _ _ _).mp test)⟩
    · contradiction

theorem checked_complete (d : Space S) (mode : Grouping) (t : Program S)
    (ctx post : Formula S) :
    (∃ q, checked d mode t ctx post = some q) ↔
    ∀ s, holds ctx s = true → ∀ z ∈ outcomes (erase t) s, holds post z = true := by
  constructor
  · rintro ⟨q,h⟩ s hs
    obtain ⟨a,b⟩ := checked_sound d mode t ctx post q h
    exact b s (a s hs)
  · intro h
    have test := (entails_exact d _ _).mpr ((most_general _ _ _).mp h)
    unfold checked
    dsimp only
    split
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

/-- Test a new context at the same program point against the learned summary. -/
def prune (d : Space S) (mode : Grouping) (t : Program S) (ctx post fresh : Formula S) :=
  match checked d mode t ctx post with
  | some q => entails d (holds fresh) (holds q)
  | none => false

theorem prune_safe (d : Space S) (mode : Grouping) (t : Program S)
    (ctx post fresh : Formula S) (h : prune d mode t ctx post fresh = true) :
    ∀ s, holds fresh s = true → ∀ z ∈ outcomes (erase t) s, holds post z = true := by
  unfold prune at h
  split at h
  · rename_i q hq
    intro s hs
    exact (checked_sound d mode t ctx post q hq).2 s ((entails_exact _ _ _).mp h s hs)
  · contradiction

end Papers.tracerx_fase_2024
