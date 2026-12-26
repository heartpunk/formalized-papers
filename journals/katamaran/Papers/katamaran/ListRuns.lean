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
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Traversals

/-! # Concrete executions of the Table 1 bodies
Lift the successful call graphs to the small-step machine, with the exact
sequence of ghost steps and continuation frames of each expression.
-/

public section

namespace Papers.katamaran.AppendVC

open LinkedLists MachineRun

variable {U V : Type} {stop : State lang Unit Memory U V}
  {h t : Memory} {p q r : Link} {i : Int}

/-- Enter a let, step its external call, then bind the resulting value. -/
private theorem external {G B : Type} (f : Name) (v : result f) (m : Memory)
    {e : Term G (arg f)} {b : Exp lang (G × result f) B} {s : G}
    {k : Stack lang U V G B} (ext : program.body f = none)
    (step : program.foreign f (e.eval s) ((), h) v ((), m))
    (tail : Runs (program := program) (.run b (s, v) ((), m) (.drop k)) stop) :
    Runs (program := program) (.run (.letE (.call f e) b) s ((), h) k) stop :=
  before (.letE ..) (before (.foreign _ _ _ _ _ _ _ ext step) (before (.bind ..) tail))

private theorem read {a : Ptr} (e : Foreign.run h (.snd a) = some (q, h)) :
    program.foreign Name.snd a ((), h) q ((), h) :=
  (Foreign.read_iff ..).mp ((Foreign.success ..).mpr e)

theorem length_runs (l : Length h p i) (k : Stack lang U V Link Int)
    (rest : Runs (program := program) (.done i p ((), h) k) stop) :
    Runs (program := program) (.run lengthBody p ((), h) k) stop := by
  induction l generalizing k with
  | nil =>
    refine before (.right _ _ _ _ _ _ () rfl) ?_
    refine external .closeNil () h rfl rfl ?_
    refine external .openNil () h rfl rfl ?_
    refine before (.ret ..) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))
  | @cons a n j next _ ih =>
    refine before (.left _ _ _ _ _ _ a rfl) ?_
    refine external .openCons () h rfl rfl ?_
    refine external .snd n h rfl (read next) ?_
    refine before (.letE ..) ?_
    refine before (.call (P := program) Name.length _ _ _ _ lengthBody rfl) ?_
    apply ih
    refine before (.restore ..) ?_
    refine before (.bind ..) ?_
    refine external .closeCons () h rfl rfl ?_
    refine before (.ret ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))

theorem copy_runs (l : Copy h p t r) (k : Stack lang U V Link Link)
    (rest : Runs (program := program) (.done r p ((), t) k) stop) :
    Runs (program := program) (.run copyBody p ((), h) k) stop := by
  induction l generalizing k with
  | nil =>
    refine before (.right _ _ _ _ _ _ () rfl) ?_
    refine external .closeNil () h rfl rfl ?_
    refine external .openNil () h rfl rfl ?_
    refine external .openNil () h rfl rfl ?_
    refine before (.ret ..) ?_
    refine before (.drop ..) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))
  | @cons a b x n z m t head next _ alloc ih =>
    have f : LinkedLists.fst h a = some x := by
      cases e : LinkedLists.fst h a <;> simp_all only [Foreign.run, Option.map,
        reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_true]
    have mk : Mkcons m x z b t := by
      change some (Foreign.free m, m.put (Foreign.free m) (x, z)) = some (b, t) at alloc
      cases alloc
      exact Foreign.allocates m (x, z)
    refine before (.left _ _ _ _ _ _ a rfl) ?_
    refine external .openCons () h rfl rfl ?_
    refine external .fst x h rfl ⟨f, rfl⟩ ?_
    refine external .snd n h rfl (read next) ?_
    refine before (.letE ..) ?_
    refine before (.call (P := program) Name.copy _ _ _ _ copyBody rfl) ?_
    apply ih
    refine before (.restore ..) ?_
    refine before (.bind ..) ?_
    refine external .mkcons b t rfl mk ?_
    refine external .closeCons () t rfl rfl ?_
    refine external .closeCons () t rfl rfl ?_
    refine before (.ret ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))

theorem reverseLoop_runs (l : ReverseLoop h p q t r) (k : Stack lang U V (Link × Link) Link)
    (rest : Runs (program := program) (.done r (p, q) ((), t) k) stop) :
    Runs (program := program) (.run reverseLoopBody (p, q) ((), h) k) stop := by
  induction l generalizing k with
  | nil m q =>
    refine before (.right _ _ _ _ _ _ () rfl) ?_
    refine external .closeNil () m rfl rfl ?_
    refine before (.ret ..) ?_
    exact before (.drop ..) (before (.drop ..) rest)
  | @cons h m t a n q r next write _ ih =>
    have step := (Foreign.write_iff h m a q).mp ((Foreign.success ..).mpr write)
    refine before (.left _ _ _ _ _ _ a rfl) ?_
    refine external .openCons () h rfl rfl ?_
    refine external .snd n h rfl (read next) ?_
    refine external .setsnd () m rfl step ?_
    refine external .closeCons () m rfl rfl ?_
    refine before (.call (P := program) Name.reverseloop _ _ _ _ reverseLoopBody rfl) ?_
    apply ih
    refine before (.restore ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))

theorem reverse_runs (l : Reverse h p t r) (k : Stack lang U V Link Link)
    (rest : Runs (program := program) (.done r p ((), t) k) stop) :
    Runs (program := program) (.run reverseBody p ((), h) k) stop := by
  refine external .openNil () h rfl rfl ?_
  refine before (.call (P := program) Name.reverseloop _ _ _ _ reverseLoopBody rfl) ?_
  apply reverseLoop_runs l
  exact before (.restore ..) (before (.drop ..) rest)

/-- A complete machine call, hiding only the number of steps. -/
abbrev Returned (f : Name) (x : arg f) (m t : Memory) (v : result f) :=
  Runs (program := program) (.run (.call (L := lang) f (.lit x)) () ((), m) .halt)
    (.done v () ((), t) .halt)

variable {xs ys : List Int} {frame : List Chunk}

/-- Framed postconditions for arbitrary returning calls use the generated VCs. -/
theorem length_return (a : owns h [] (.list p xs :: frame))
    (run : Returned .length p h t i) : i = xs.length ∧ owns t [] (.list p xs :: frame) := by
  obtain ⟨_, steps⟩ := run
  obtain ⟨_, post, out⟩ := spatial_return Pointwise.defer_ok verified foreign_valid
    (g := ((), h)) Name.length (p, xs) frame (holds_nil _) a steps
  exact ⟨(holds_one _ _).mp post, out⟩

theorem copy_return (a : owns h [] (.list p xs :: frame))
    (run : Returned .copy p h t r) : owns t [] (.list p xs :: .list r xs :: frame) := by
  obtain ⟨_, steps⟩ := run
  obtain ⟨_, _, out⟩ := spatial_return Pointwise.defer_ok verified foreign_valid
    (g := ((), h)) Name.copy (p, xs) frame (holds_nil _) a steps
  exact out

theorem reverseLoop_return (a : owns h [] (.list p xs :: .list q ys :: frame))
    (run : Returned .reverseloop (p, q) h t r) :
    owns t [] (.list r (xs.reverse ++ ys) :: frame) := by
  obtain ⟨_, steps⟩ := run
  obtain ⟨zs, post, out⟩ := spatial_return Pointwise.defer_ok verified foreign_valid
    (g := ((), h)) Name.reverseloop ((p, q), xs, ys) frame (holds_nil _) a steps
  have e : zs = xs.reverse ++ ys := (holds_one _ _).mp post
  subst zs
  exact out

theorem reverse_return (a : owns h [] (.list p xs :: frame))
    (run : Returned .reverse p h t r) : owns t [] (.list r xs.reverse :: frame) := by
  obtain ⟨_, steps⟩ := run
  obtain ⟨zs, post, out⟩ := spatial_return Pointwise.defer_ok verified foreign_valid
    (g := ((), h)) Name.reverse (p, xs) frame (holds_nil _) a steps
  have e : zs = xs.reverse := (holds_one _ _).mp post
  subst zs
  exact out

/-- Construct terminating calls from ownership, including arbitrary untouched chunks. -/
theorem length_total (a : owns h [] (.list p xs :: frame)) :
    ∃ v : Int, Returned .length p h h v ∧ v = xs.length ∧ owns h [] (.list p xs :: frame) := by
  obtain ⟨ps, l, _⟩ := id a
  have run : Returned .length p h h xs.length := by
    refine before (.call (P := program) Name.length _ _ _ _ lengthBody rfl) ?_
    apply length_runs (length_contract (p := p) (xs := xs) (ps := ps) (h := h) l)
    exact before (.restore ..) ⟨_, .refl _⟩
  exact ⟨_, run, length_return a run⟩

theorem copy_total (a : owns h [] (.list p xs :: frame)) :
    ∃ t r, Returned .copy p h t r ∧ owns t [] (.list p xs :: .list r xs :: frame) := by
  obtain ⟨ps, l, _⟩ := id a
  obtain ⟨m, z, _, call, _⟩ := copy_contract (h := h) (p := p) (xs := xs) (ps := ps) l
  have run : Returned .copy p h m z := by
    refine before (.call (P := program) Name.copy _ _ _ _ copyBody rfl) ?_
    apply copy_runs call
    exact before (.restore ..) ⟨_, .refl _⟩
  exact ⟨_, _, run, copy_return a run⟩

theorem reverseLoop_total (a : owns h [] (.list p xs :: .list q ys :: frame)) :
    ∃ t r, Returned .reverseloop (p, q) h t r ∧
      owns t [] (.list r (xs.reverse ++ ys) :: frame) := by
  obtain ⟨ps, left, _, qs, right, sep, _⟩ := id a
  have dis : Apart ps qs := fun b hb e => sep b e (List.mem_append_left _ hb)
  obtain ⟨m, z, call, _⟩ := loop_contract (h := h) (p := p) (q := q) (xs := xs) (ys := ys)
    left right dis
  have run : Returned .reverseloop (p, q) h m z := by
    refine before (.call (P := program) Name.reverseloop _ _ _ _ reverseLoopBody rfl) ?_
    apply reverseLoop_runs call
    exact before (.restore ..) ⟨_, .refl _⟩
  exact ⟨_, _, run, reverseLoop_return a run⟩

theorem reverse_total (a : owns h [] (.list p xs :: frame)) :
    ∃ t r, Returned .reverse p h t r ∧ owns t [] (.list r xs.reverse :: frame) := by
  obtain ⟨ps, l, _⟩ := id a
  obtain ⟨m, z, call, _⟩ := reverse_contract (h := h) (p := p) (xs := xs) (ps := ps) l
  have run : Returned .reverse p h m z := by
    refine before (.call (P := program) Name.reverse _ _ _ _ reverseBody rfl) ?_
    apply reverse_runs call
    exact before (.restore ..) ⟨_, .refl _⟩
  exact ⟨_, _, run, reverse_return a run⟩

end Papers.katamaran.AppendVC
