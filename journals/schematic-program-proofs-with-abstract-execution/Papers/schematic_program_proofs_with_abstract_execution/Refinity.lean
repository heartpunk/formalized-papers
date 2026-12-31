module

/- Original, AI-assisted Lean analysis of two mathematical goals in the Refinity
examples distributed by the KeY project (key-2.7-AE.jar, examples.zip).
See the package README for exact versions, locations and scope. No KeY source
or proof script is included. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Control

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution.Refinity

open Slide Refactoring

variable {L V E R T A : Type}

/-- Select a branch in the store left by a possibly throwing guard. -/
def guarded (g : Test L V E) (yes no : Action L V E) : Action L V E := fun s =>
  match (g s).1 with
  | .error e => (some e, (g s).2)
  | .ok b => (if b then yes else no) (g s).2

/-- A full observation of a terminating method. Falling through returns null.
An explicit return can also be null. An exception has its own register. -/
def triple (v : Option (Sum (Option R) T) × A) : Option R × Option T × A :=
  match v.1 with
  | none => (none, none, v.2)
  | some (.inl r) => (r, none, v.2)
  | some (.inr e) => (none, some e, v.2)

/-- Equal observations entail the archived existential goal for every
interpretation of its two fresh predicates. No decidable equality is needed. -/
theorem fullGoal {u v : Option (Sum (Option R) T) × A} (e : u = v) :
    obligation (some (triple u)) (some (triple v)) Eq :=
  fun _ _ hp hq => ⟨_, _, test hp, test hq, congrArg triple e⟩

/-- Section 5.1.3, p. 33. The Slide restrictions on each frame relative
to the relevant set apply only when the other fragment exits abruptly.
Upon early exit only the relevant substore need
agree. If both fragments complete normally the chosen continuation receives
exactly the same whole store, even if it reads outside the relevant set. -/
theorem prefixResult {g : Test L V E} {p : Action L V E} {a b c d r : Region L}
    (hg : Effects (Refactoring.discard g) a b)
    (reads : ∀ s t, Agree b s t → (g s).1 = (g t).1)
    (hp : Effects p c d) (ac : Apart a c) (ad : Apart a d) (cb : Apart c b)
    (s : Store L V)
    (left : (Refactoring.discard g s).1 ≠ none → (p s).1 = none ∧ Apart c r)
    (right : (p s).1 ≠ none → (Refactoring.discard g s).1 = none ∧ Apart a r)
    (yes no : Action L V E) :
    result r (guarded g (seq p yes) (seq p no) s) =
      result r (seq p (guarded g yes no) s) := by
  have hgp := reads _ _ (frameAgree hp cb s)
  have hpg : (p (g s).2).1 = (p s).1 := (hp.2 _ _ (frameAgree hg ad s)).1
  have perm := swap hg hp ac ad cb r s left right
  cases he : (g s).1 with
  | error ex =>
    have hn := (left (by simp [Refactoring.discard, he])).1
    simpa only [guarded, seq, Refactoring.discard, he, hn, hgp] using perm
  | ok v =>
    cases ep : (p s).1 with
    | some ex =>
      cases v <;> simpa only [guarded, seq, Refactoring.discard, he, hpg, ep, Bool.false_eq_true,
        ↓reduceIte] using perm
    | none =>
      have both : (g (p s).2).2 = (p (g s).2).2 := commute hg hp ac ad cb s
      cases v <;> simp only [guarded, seq, he, hgp, hpg, ep, both, Bool.false_eq_true, ↓reduceIte]

/-- ExtractPrefixCorrect. The archived input restricts both frames
unconditionally. The postcondition includes either branch's result. -/
theorem prefixGoal {g : Test L V (Sum (Option R) T)} {p : Action L V (Sum (Option R) T)}
    {a b c d r : Region L}
    (hg : Effects (Refactoring.discard g) a b)
    (reads : ∀ s t, Agree b s t → (g s).1 = (g t).1)
    (hp : Effects p c d) (ac : Apart a c) (ad : Apart a d) (cb : Apart c b)
    (ar : Apart a r) (cr : Apart c r) (s : Store L V)
    (mutex : (Refactoring.discard g s).1 ≠ none → (p s).1 = none)
    (yes no : Action L V (Sum (Option R) T)) :
    obligation (some (triple (result r (guarded g (seq p yes) (seq p no) s))))
      (some (triple (result r (seq p (guarded g yes no) s)))) Eq :=
  fullGoal (prefixResult hg reads hp ac ad cb s (fun h => ⟨mutex h, cr⟩) (by
    intro abrupt
    refine ⟨?_, ar⟩
    cases e : (Refactoring.discard g s).1 with
    | none => rfl
    | some ex => exact (abrupt (mutex (by simp [e]))).elim) yes no)

/-- A guard throws before an invisible write on the left. On the right
the write takes place. Their method results agree even though the final
stores differ. This case cannot meet the all-locations variant. -/
theorem hiddenWrite :
    let g : Test Bool Bool (Sum (Option Unit) Unit) := fun s => (.error (.inr ()), s)
    let p : Action Bool Bool (Sum (Option Unit) Unit) :=
      fun s => (none, applyPatch (write false true) s)
    let idle : Action Bool Bool (Sum (Option Unit) Unit) := fun s => (none, s)
    let s := fun _ : Bool => false
    let left := guarded g (seq p idle) (seq p idle) s
    let right := seq p (guarded g idle idle) s
    left.2 false ≠ right.2 false ∧
    obligation (some (triple (result id left))) (some (triple (result id right))) Eq := by
  intros g p idle s left right
  have guardE : Effects (Refactoring.discard g) (fun _ => false) (fun _ => false) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, fun _ h => (Bool.false_ne_true h).elim⟩⟩
  have prefixE : Effects p (!·) (fun _ => false) := by
    constructor
    · rintro _ (_ | _) h
      · cases h
      · rfl
    · refine fun _ _ _ => ⟨rfl, ?_⟩
      rintro (_ | _) h
      · rfl
      · cases h
  refine ⟨Bool.false_ne_true, prefixGoal guardE (fun _ _ _ => rfl) prefixE
    (fun _ h => (Bool.false_ne_true h).elim) (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ ?_ s (fun _ => rfl) idle idle⟩
  · intro _ h
    cases h
  · rintro (_ | _) h
    · rfl
    · cases h

variable [DecidableEq L]

/-- The normal middle fragment computes a required write and values for
its shared frame from its accessible input. The local destination is supplied
by its caller, so the calculation cannot distinguish local variable names. -/
def install (frame reads : Region L)
    (q : Store {l // reads l = true} V → V × Store L V)
    (dst : L) (s : Store L V) : Store L V :=
  let out := q (value reads s)
  applyPatch (write dst out.1) (anon s frame out.2)

/-- The method initializes a fresh local, writes it in the middle fragment,
returns the local and assigns the returned value to the caller variable. -/
def call (frame reads : Region L)
    (q : Store {l // reads l = true} V → V × Store L V)
    (dst tmp : L) (defaultValue : V) (s : Store L V) : Store L V :=
  let t := install frame reads q tmp (applyPatch (write tmp defaultValue) s)
  applyPatch (write dst (t tmp)) t

/-- Disjointness from the footprint suffices even when the shared frame is nonempty. -/
theorem callerView {frame reads : Region L}
    (q : Store {l // reads l = true} V → V × Store L V)
    (dst tmp : L) (defaultValue : V) (s : Store L V) (fresh : reads tmp = false)
    (l : L) (ne : l ≠ tmp) :
    install frame reads q dst s l = call frame reads q dst tmp defaultValue s l := by
  have same : value reads (applyPatch (write tmp defaultValue) s) = value reads s := by
    apply agree_iff.mp
    intro i hi
    have diff : i ≠ tmp := by
      rintro rfl
      exact Bool.false_ne_true (fresh.symm.trans hi)
    simp [applyPatch, write, diff]
  unfold call install
  rw [same]
  simp [applyPatch, write, anon, ne]

/-- Execute the common prefix, the normal middle fragment and the suffix.
The prefix may return or throw before the extraction point. -/
def surrounding (p suffix : Action L V E) (body : Store L V → Store L V) : Action L V E :=
  seq p (suffix ∘ body)

/-- CorrectSpecified. The suffix can read the variable receiving the result.
It cannot read the temporary. The observation excludes the temporary as well. -/
theorem extractGoal (p suffix : Action L V (Sum (Option R) T))
    {frame reads a b r : Region L} (q : Store {l // reads l = true} V → V × Store L V)
    (dst tmp : L) (defaultValue : V) (s : Store L V) (fresh : reads tmp = false)
    (hr : Effects suffix a b) (hidden : b tmp = false) (localOnly : r tmp = false) :
    let left := surrounding p suffix (install frame reads q dst)
    let right := surrounding p suffix (call frame reads q dst tmp defaultValue)
    obligation (some (triple (result r (left s)))) (some (triple (result r (right s)))) Eq := by
  apply fullGoal
  simp only [surrounding, seq]
  cases e : (p s).1 with
  | some ex => rfl
  | none =>
    let u := install frame reads q dst (p s).2
    let v := call frame reads q dst tmp defaultValue (p s).2
    have view : ∀ l, l ≠ tmp → u l = v l := callerView q dst tmp defaultValue _ fresh
    have agreement : Agree b u v := by
      intro l hl
      exact view l (fun eq => Bool.false_ne_true (hidden.symm.trans (eq ▸ hl)))
    have out := hr.2 _ _ agreement
    refine Prod.ext out.1 (agree_iff.mp ?_)
    intro l hl
    change (suffix u).2 l = (suffix v).2 l
    cases h : a l with
    | true => exact out.2 l h
    | false =>
      rw [hr.1 u l h, hr.1 v l h]
      exact view l (fun eq => Bool.false_ne_true (localOnly.symm.trans (eq ▸ hl)))

end Papers.schematic_program_proofs_with_abstract_execution.Refinity
