module

/- Jaffar, Maghareh, Godboley and Ha, TracerX: Dynamic Symbolic Execution
with Interpolation, arXiv:2012.00556v1, §§4–5. Independent mathematical
formalization. Original Lean code MIT OR Apache-2.0. -/

public import Papers.tracerx_fase_2020.Main

@[expose] public section
namespace Papers.tracerx_fase_2020.Report

section Frame
variable {V D : Type}

/-- Pointwise entailment on stores. -/
def Implies {S : Type} (a b : S → Prop) : Prop := ∀ s, a s → b s

/-- Changing coordinates outside the support preserves satisfaction. -/
def LocalTo (p : (V → D) → Prop) (xs : List V) : Prop :=
  ∀ s t, (∀ v ∈ xs, s v = t v) → p s → p t

/-- Existential projection onto the listed coordinates. -/
def project (p : (V → D) → Prop) (xs : List V) (s : V → D) : Prop :=
  ∃ t, (∀ v ∈ xs, s v = t v) ∧ p t

/-- Definition 5.1. Use the indicated projection of each factor, and record
the disjoint supports needed for the valuation extension in the proof. -/
def Star (a b : (V → D) → Prop) (xs ys : List V) : Prop :=
  LocalTo a xs ∧ LocalTo b ys ∧ (∀ v ∈ xs, v ∉ ys) ∧
  ∀ s, (a s ∧ b s) ↔ (project a xs s ∧ project b ys s)

theorem star_of_local {a b : (V → D) → Prop} {xs ys : List V}
    (ha : LocalTo a xs) (hb : LocalTo b ys) (dis : ∀ v ∈ xs, v ∉ ys) :
    Star a b xs ys := by
  refine ⟨ha, hb, dis, fun s => ⟨fun ⟨p,q⟩ =>
    ⟨⟨s, fun _ _ => rfl, p⟩, ⟨s, fun _ _ => rfl, q⟩⟩, ?_⟩⟩
  rintro ⟨⟨t,h,p⟩,⟨u,k,q⟩⟩
  exact ⟨ha t s (fun v hv => (h v hv).symm) p, hb u s (fun v hv => (k v hv).symm) q⟩

/-- Corollaries 5.2 (reverse) and 5.3 share this counterexample.
The constant false frame has empty support. -/
theorem empty_frame :
    let a : (Bool → Bool) → Prop := fun _ => False
    let b : (Bool → Bool) → Prop := fun _ => True
    Star a b [] [] ∧ Star a a [] [] ∧
    Implies (fun s => a s ∧ b s) (fun s => a s ∧ a s) ∧
    Implies (fun s => a s ∧ b s) a ∧ ¬ Implies b a := by
  dsimp only
  refine ⟨star_of_local ?_ ?_ ?_, star_of_local ?_ ?_ ?_, ?_, ?_, ?_⟩
  all_goals simp [LocalTo, Implies]

variable [DecidableEq V] {a b c : (V → D) → Prop} {xs ys zs : List V}

/-- Corollary 5.3 with the missing satisfiability hypothesis. -/
theorem cancel_frame (ab : Star a b xs ys) (ac : Star a c xs zs)
    (sat : ∃ t, a t) (h : Implies (fun s => a s ∧ b s) c) : Implies b c := by
  obtain ⟨t, ht⟩ := sat
  intro s hs
  let u := fun v => if v ∈ xs then t v else s v
  have ha : a u := ab.1 t u (fun v hv => by simp [u, hv]) ht
  have hb : b u := ab.2.1 s u (fun v hv => by
    have hn : v ∉ xs := fun e => ab.2.2.1 v e hv
    simp [u, hn]) hs
  apply ac.2.1 u s _ (h u ⟨ha,hb⟩)
  intro v hv
  have hn : v ∉ xs := fun e => ac.2.2.1 v e hv
  simp [u, hn]

/-- Corollary 5.2, repaired. -/
theorem frame (ab : Star a b xs ys) (ac : Star a c xs zs) (sat : ∃ t, a t) :
    Implies b c ↔ Implies (fun s => a s ∧ b s) (fun s => a s ∧ c s) :=
  ⟨fun h s p => ⟨p.1, h s p.2⟩,
    fun h => cancel_frame ab ac sat (fun s p => (h s p).2)⟩
end Frame

variable {A S : Type}

/-- A conjunction of atoms. The entailment query corresponds to a solver call. -/
def holds (eval : A → S → Prop) (formula : List A) (s : S) : Prop :=
  ∀ a ∈ formula, eval a s

@[simp] theorem holds_append (eval : A → S → Prop) (p q : List A) (s : S) :
    holds eval (p ++ q) s ↔ holds eval p s ∧ holds eval q s := by
  simp [holds, or_imp, forall_and]

/-- Operations supplied by the constraint language. -/
structure Logic (A : Type) where
  /-- Free variable indices of a conjunct. -/
  vars : A → List Nat
  /-- Decide entailment of conjunct lists. -/
  entails : List A → List A → Bool

/-- Scan in source order. Removing one occurrence does not remove duplicates. -/
def coreLoop (L : Logic A) (post kept : List A) : List A → List A
  | [] => kept
  | a :: rest =>
    if L.entails (kept ++ rest) post then coreLoop L post kept rest
    else coreLoop L post (kept ++ [a]) rest

/-- Greedy deletion starting with no retained conjuncts. -/
def core (L : Logic A) (p q : List A) : List A := coreLoop L q [] p

/-- Semantic specification for the solver interface. -/
def Exact (L : Logic A) (eval : A → S → Prop) : Prop :=
  ∀ p q, L.entails p q = true ↔ Implies (holds eval p) (holds eval q)

theorem coreLoop_correct {L : Logic A} {eval : A → S → Prop} (ok : Exact L eval)
    (post kept todo : List A)
    (h : Implies (holds eval (kept ++ todo)) (holds eval post)) :
    Implies (holds eval (kept ++ todo)) (holds eval (coreLoop L post kept todo)) ∧
    Implies (holds eval (coreLoop L post kept todo)) (holds eval post) := by
  induction todo generalizing kept with
  | nil => simpa [coreLoop, Implies] using h
  | cons a rest ih =>
    rw [coreLoop]
    split
    · rename_i test
      obtain ⟨weaken, sound⟩ := ih kept ((ok _ _).mp test)
      refine ⟨fun s hs => weaken s ?_, sound⟩
      obtain ⟨x,y⟩ := (holds_append _ _ _ _).mp hs
      exact (holds_append _ _ _ _).mpr ⟨x, fun b hb => y b (List.mem_cons_of_mem _ hb)⟩
    · simpa only [List.append_assoc, List.singleton_append] using
        ih (kept ++ [a]) (by simpa only [List.append_assoc, List.singleton_append] using h)

/-- Compute the connected component of the seed variables. One round
crosses one atom, so every simple path uses at most p.length atoms.
Repartition after closure to avoid retaining stale far occurrences. -/
def separate (L : Logic A) (p : List A) (seed : List Nat) : List A × List A :=
  let touches := fun (vs : List Nat) (a : A) => (L.vars a).any (vs.contains ·)
  let step := fun (vs : List Nat) =>
    (p.filter (touches vs)).foldl (fun acc a =>
      (L.vars a).foldl (fun xs v => if xs.contains v then xs else v :: xs) acc) vs
  let reached := (List.range p.length).foldl (fun vs _ => step vs) seed
  p.partition (touches reached)

/-- Figure 7. The guard participates in core deletion. -/
def abduce (L : Logic A) (p e post : List A) : List A :=
  let near := (separate L (core L (p ++ e) post) (e.flatMap L.vars)).1
  let parts := separate L post ((near ++ e).flatMap L.vars)
  if L.entails [] parts.1 then parts.2 else near ++ parts.2

/-- Independent repair. Check both obligations needed for pruning, falling
back to the context if either fails. -/
def checked (L : Logic A) (p e post : List A) : List A :=
  let q := abduce L p e post
  if L.entails p q && L.entails (q ++ e) post then q else p

theorem checked_sound {L : Logic A} {eval : A → S → Prop} (ok : Exact L eval)
    (p e post : List A) (h : Implies (holds eval (p ++ e)) (holds eval post)) :
    Implies (holds eval p) (holds eval (checked L p e post)) ∧
    Implies (holds eval (checked L p e post ++ e)) (holds eval post) := by
  unfold checked
  dsimp only
  split
  · rename_i test
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp test
    exact ⟨(ok _ _).mp u, (ok _ _).mp v⟩
  · exact ⟨fun _ hp => hp, h⟩

namespace Counterexample

/-- Boolean fragment testing x, y and equality. -/
inductive Atom where | x | y | eq deriving DecidableEq, Repr

/-- Satisfaction in a two-coordinate Boolean store. -/
def eval : Atom → Bool × Bool → Prop
  | .x, s => s.1 = true
  | .y, s => s.2 = true
  | .eq, s => s.1 = s.2

/-- Executable satisfaction for the same atom language. -/
def test : Atom → Bool × Bool → Bool
  | .x, s => s.1
  | .y, s => s.2
  | .eq, s => s.1 == s.2

/-- Exhaustive solver using the FASE example’s Boolean enumeration. -/
def logic : Logic Atom where
  vars
    | .x => [0]
    | .y => [1]
    | .eq => [0,1]
  entails p q := allPaths.all fun s =>
    !(p.all fun a => test a s) || (q.all fun a => test a s)

theorem exact_query : Exact logic eval := by
  have matchesTest (a : Atom) (s : Bool × Bool) : test a s = true ↔ eval a s := by
    cases a <;> simp [test, eval]
  intro p q
  simp only [logic, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', matchesTest]
  constructor
  · intro h s hp
    have u := h s (all_paths_complete s.1 s.2)
    exact u.resolve_left (by simpa [holds, matchesTest] using hp)
  · intro h s _
    by_cases hp : holds eval p s
    · exact .inr (h s hp)
    · left
      simpa [holds, matchesTest] using hp


open Atom
/-- Both inputs are jointly satisfiable. The near post links both
components of the core, so the discarded component matters. -/
theorem theorem54_fails :
    Implies (holds eval [y,x]) (holds eval [eq]) ∧
    holds eval [y,x] (true,true) ∧ abduce logic [y] [x] [eq] = [x] ∧
    ¬ Implies (holds eval (abduce logic [y] [x] [eq] ++ [x])) (holds eval [eq]) ∧
    checked logic [y] [x] [eq] = [y] := by
  refine ⟨(exact_query _ _).mp (by decide), by simp [holds, eval], by decide, ?_, by decide⟩
  rw [show abduce logic [y] [x] [eq] = [x] by decide]
  intro h
  have bad := h (true,false) (by simp [holds, eval])
  simp [holds, eval] at bad

end Counterexample
end Papers.tracerx_fase_2020.Report
