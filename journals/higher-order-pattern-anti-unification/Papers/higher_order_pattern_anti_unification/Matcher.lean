module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 2, Lemma 4.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent Lean implementation. This file addresses matching correctness,
not the paper's cost bound for classification of a store.
-/

public import Papers.higher_order_pattern_anti_unification.Syntax

public section

namespace Papers.higher_order_pattern_anti_unification

/-- In left-to-right depth-first order, retaining repeated free occurrences. -/
@[expose] def Term.freeOccurrences : Term → List Symbol
  | .bound _ | .const _ => []
  | .free v => [v]
  | .lam _ b => b.freeOccurrences
  | .app f x => f.freeOccurrences ++ x.freeOccurrences

/-- One simultaneous renaming of free symbols. Bound indices are untouched;
in particular, this substitution cannot introduce capture. -/
@[expose] def Term.renameFree (f : Symbol → Symbol) : Term → Term
  | .bound i => .bound i
  | .const c => .const c
  | .free v => .free (f v)
  | .lam a b => .lam a (b.renameFree f)
  | .app h x => .app (h.renameFree f) (x.renameFree f)

theorem freeOccurrences_rename (f : Symbol → Symbol) (t : Term) :
    (t.renameFree f).freeOccurrences = t.freeOccurrences.map f := by
  induction t <;> simp [Term.renameFree, Term.freeOccurrences, *]

theorem renameFree_agrees (f g : Symbol → Symbol) (t : Term)
    (h : ∀ v ∈ t.freeOccurrences, f v = g v) :
    t.renameFree f = t.renameFree g := by
  induction t with
  | bound _ | const _ => rfl
  | free v =>
    simpa [Term.renameFree] using congrArg Term.free
      (h v (by simp [Term.freeOccurrences]))
  | lam a b ih =>
    simp only [Term.renameFree]
    rw [ih h]
  | app a b iha ihb =>
    simp only [Term.renameFree]
    rw [iha (fun v hv => h v (List.mem_append_left _ hv)),
        ihb (fun v hv => h v (List.mem_append_right _ hv))]

/-- Parallel terms are retained as pairs, not matched independently. -/
abbrev Problem := List (Term × Term)

/-- The source column, preserving the ordering of the term pairs. -/
@[expose] def Problem.left (p : Problem) : List Term := p.map Prod.fst
/-- The target column, preserving the ordering of the term pairs. -/
@[expose] def Problem.right (p : Problem) : List Term := p.map Prod.snd

/-- Concatenate free-symbol occurrences in term-list order, retaining repetitions. -/
@[expose] def occurrences (ts : List Term) : List Symbol := ts.flatMap Term.freeOccurrences

/-- A finite map: symbols outside the finite domain retain their identities. -/
abbrev Permutation := List (Symbol × Symbol)

/-- Look up the first binding for a symbol, returning the symbol unchanged if absent. -/
@[expose] def Permutation.apply (π : Permutation) (x : Symbol) : Symbol :=
  (π.find? fun q => decide (q.1 = x)).map Prod.snd |>.getD x

/-- Definition 2: a type-preserving bijection from D to R, fixing everything
outside D, that matches every term pair simultaneously. List order in the
finite domain and range is not semantically significant. -/
structure PermutingMatcher (D R : List Symbol) (P : Problem)
    (f : Symbol → Symbol) : Prop where
  mapsInto : ∀ x ∈ D, f x ∈ R
  onto : ∀ y ∈ R, ∃ x ∈ D, f x = y
  injectiveOn : ∀ x ∈ D, ∀ y ∈ D, f x = f y → x = y
  preservesType : ∀ x, (f x).ty = x.ty
  fixesOutside : ∀ x, x ∉ D → f x = x
  termMatches : P.left.map (Term.renameFree f) = P.right

/-- Definition 2 uniqueness, as equality of maps. The paper's occurrence
hypothesis excludes unused variables, whose permutations are unconstrained. -/
theorem matcher_unique (D R : List Symbol) (P : Problem) (f g : Symbol → Symbol)
    (present : ∀ x ∈ D, x ∈ occurrences P.left)
    (hf : PermutingMatcher D R P f) (hg : PermutingMatcher D R P g) :
    f = g := by
  funext x
  by_cases hx : x ∈ D
  · have e : P.left.map (Term.renameFree f) = P.left.map (Term.renameFree g) :=
      hf.termMatches.trans hg.termMatches.symm
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp (present x hx)
    have et := List.map_inj_left.mp e t ht
    have eo := congrArg Term.freeOccurrences et
    rw [freeOccurrences_rename, freeOccurrences_rename] at eo
    exact List.map_inj_left.mp eo x hxt
  · exact (hf.fixesOutside x hx).trans (hg.fixesOutside x hx).symm

/-- First occurrences of selected free symbols, across the entire term list.
This is the ordering used in Lemma 4; unselected free symbols stay rigid. -/
@[expose] def selectedOrder (D : List Symbol) (ts : List Term) : List Symbol :=
  ((occurrences ts).filter fun x => decide (x ∈ D)).eraseDups

/-- Align all free occurrences first, then retain equations on D. Unlike
independently closing selected variables on each side, this also handles
a selected range symbol occurring rigidly in the source term. -/
@[expose] def candidate (D : List Symbol) (P : Problem) : Permutation :=
  ((occurrences P.left).zip (occurrences P.right)).filter fun q => decide (q.1 ∈ D)

/-- The checks on a candidate map are finite and constructive. -/
@[expose] def valid (D R : List Symbol) (P : Problem) (π : Permutation) : Prop :=
  (∀ x ∈ D, π.apply x ∈ R) ∧
  (∀ y ∈ R, ∃ x ∈ D, π.apply x = y) ∧
  (∀ x ∈ D, ∀ y ∈ D, π.apply x = π.apply y → x = y) ∧
  (∀ q ∈ π, q.1.ty = q.2.ty) ∧
  (∀ q ∈ π, q.1 ∈ D) ∧
  P.left.map (Term.renameFree π.apply) = P.right

instance (D R : List Symbol) (P : Problem) (π : Permutation) : Decidable (valid D R P π) :=
  inferInstanceAs (Decidable
    ((∀ x ∈ D, π.apply x ∈ R) ∧
    (∀ y ∈ R, ∃ x ∈ D, π.apply x = y) ∧
    (∀ x ∈ D, ∀ y ∈ D, π.apply x = π.apply y → x = y) ∧
    (∀ q ∈ π, q.1.ty = q.2.ty) ∧
    (∀ q ∈ π, q.1 ∈ D) ∧
    P.left.map (Term.renameFree π.apply) = P.right))

/-- Construct a candidate from aligned occurrences and return it only
if all simultaneous matching checks pass. -/
@[expose] def matcher (D R : List Symbol) (P : Problem) : Option Permutation :=
  let π := candidate D P
  if valid D R P π then some π else none

private theorem apply_selected {π : Permutation} {x : Symbol} {q : Symbol × Symbol}
    (h : π.find? (fun q => decide (q.1 = x)) = some q) :
    q ∈ π ∧ q.1 = x ∧ π.apply x = q.2 := by
  refine ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p :=
    fun (r : Symbol × Symbol) => decide (r.1 = x)) h), ?_⟩
  simp [Permutation.apply, h]

theorem valid_sound (D R : List Symbol) (P : Problem) (π : Permutation)
    (h : valid D R P π) : PermutingMatcher D R P π.apply := by
  obtain ⟨hmap, honto, hinj, hty, hdom, heq⟩ := h
  refine ⟨hmap, honto, hinj, ?_, ?_, heq⟩
  · intro x
    cases e : π.find? (fun q => decide (q.1 = x)) with
    | none => simp [Permutation.apply, e]
    | some q =>
      obtain ⟨hq, hqx, happ⟩ := apply_selected e
      rw [happ, ← hqx]
      exact (hty q hq).symm
  · intro x hx
    cases e : π.find? (fun q => decide (q.1 = x)) with
    | none => simp [Permutation.apply, e]
    | some q =>
      obtain ⟨hq, hqx, _⟩ := apply_selected e
      exact False.elim (hx (hqx ▸ hdom q hq))

/-- Every returned candidate satisfies the actual simultaneous matching
specification. A completeness proof for the first-occurrence construction
is separate from this check and is not assumed here. -/
theorem matcher_sound (D R : List Symbol) (P : Problem) (π : Permutation)
    (h : matcher D R P = some π) : PermutingMatcher D R P π.apply := by
  simp only [matcher] at h
  split at h
  · rename_i hp
    cases h
    exact valid_sound D R P _ hp
  · contradiction


private theorem occurrences_rename (f : Symbol → Symbol) (ts : List Term) :
    occurrences (ts.map (Term.renameFree f)) = (occurrences ts).map f := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold occurrences at ih
    simp [occurrences, freeOccurrences_rename, ih]

private theorem zip_map_self (f : Symbol → Symbol) (xs : List Symbol) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.zip_cons_cons, ih]

private theorem candidate_eq (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (h : PermutingMatcher D R P f) :
    candidate D P =
      ((occurrences P.left).map fun x => (x, f x)).filter (fun q => decide (q.1 ∈ D)) := by
  have e := congrArg occurrences h.termMatches
  rw [occurrences_rename] at e
  unfold candidate
  rw [← e, zip_map_self]

private theorem candidate_pair (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (h : PermutingMatcher D R P f) {q : Symbol × Symbol}
    (hq : q ∈ candidate D P) :
    q.1 ∈ D ∧ q.2 = f q.1 := by
  rw [candidate_eq D R P f h] at hq
  obtain ⟨hm, hd⟩ := List.mem_filter.mp hq
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
  cases hx
  exact ⟨of_decide_eq_true hd, rfl⟩

private theorem candidate_contains (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (h : PermutingMatcher D R P f) {x : Symbol}
    (hd : x ∈ D) (ho : x ∈ occurrences P.left) :
    (x, f x) ∈ candidate D P := by
  rw [candidate_eq D R P f h]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, ho, rfl⟩, decide_eq_true hd⟩

private theorem candidate_apply (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (h : PermutingMatcher D R P f)
    (present : ∀ x ∈ D, x ∈ occurrences P.left) (x : Symbol) :
    (candidate D P).apply x = f x := by
  cases e : (candidate D P).find? (fun q => decide (q.1 = x)) with
  | none =>
    by_cases hd : x ∈ D
    · have hmem := candidate_contains D R P f h hd (present x hd)
      have hfalse := List.find?_eq_none.mp e (x, f x) hmem
      exact False.elim (hfalse (by simp))
    · simp [Permutation.apply, e, h.fixesOutside x hd]
  | some q =>
    obtain ⟨hq, heq, happ⟩ := apply_selected e
    rw [happ, (candidate_pair D R P f h hq).2, heq]

/-- Completeness on the domain of Definition 2. Existence of a permutation
entails the actual algorithm returns one; no candidate function is supplied
as an extra input to the algorithm. -/
theorem matcher_complete (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (present : ∀ x ∈ D, x ∈ occurrences P.left)
    (h : PermutingMatcher D R P f) :
    ∃ π, matcher D R P = some π ∧ π.apply = f := by
  have heq : (candidate D P).apply = f := funext (candidate_apply D R P f h present)
  have hv : valid D R P (candidate D P) := by
    unfold valid
    rw [heq]
    refine ⟨h.mapsInto, h.onto, h.injectiveOn, ?_, ?_, h.termMatches⟩
    · intro q hq
      rw [(candidate_pair D R P f h hq).2, h.preservesType]
    · intro q hq
      exact (candidate_pair D R P f h hq).1
  exact ⟨candidate D P, by simp [matcher, hv], heq⟩

end Papers.higher_order_pattern_anti_unification
