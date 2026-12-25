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

public import Papers.katamaran.ListVC
public import Papers.katamaran.Spatial

public section

namespace Papers.katamaran.AppendVC

open LinkedLists

/-- One chunk owns the precise addresses of its concrete realization. -/
@[expose] def piece (h : Memory) : Chunk → List Ptr → Prop
  | .pair p x n, ps => PairAt h p x n ∧ ps = [p]
  | .list n xs, ps => ListAt h n xs ps

/-- Separate each successive footprint from all addresses already reserved. -/
@[expose] def owns (h : Memory) (used : List Ptr) : List Chunk → Prop
  | [] => True
  | c :: cs => ∃ ps, piece h c ps ∧ Apart ps used ∧ owns h (ps ++ used) cs

variable {h h' : Memory} {u v : List Ptr} {cs ds : List Chunk}

theorem restrict (a : owns h u cs) (sub : ∀ p ∈ v, p ∈ u) : owns h v cs := by
  induction cs generalizing u v with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨ps, hp, sep, rest⟩ := a
    refine ⟨ps, hp, fun p m n => sep p m (sub p n), ih rest ?_⟩
    simp only [List.mem_append]
    exact fun p => Or.imp_right (sub p)

theorem exchange (p : cs.Perm ds) (a : owns h u cs) : owns h u ds := by
  induction p generalizing u with
  | nil => exact a
  | cons c _ ih =>
    obtain ⟨ps, hp, sep, rest⟩ := a
    exact ⟨ps, hp, sep, ih rest⟩
  | swap x y l =>
    obtain ⟨ps, hp, sep, qs, hq, dis, rest⟩ := a
    refine ⟨qs, hq, fun i m n => dis i m (List.mem_append_right _ n), ps, hp, ?_,
      restrict rest ?_⟩
    · intro i m n
      exact (List.mem_append.mp n).elim
        (fun k => dis i k (List.mem_append_left _ m)) (sep i m)
    · simp only [List.mem_append]
      exact fun _ k => or_left_comm.mp k
  | trans _ _ ih jh => exact jh (ih a)

theorem discard (extra : List Chunk) (a : owns h u (extra ++ cs)) : owns h u cs := by
  induction extra generalizing u with
  | nil => exact a
  | cons _ _ ih =>
    obtain ⟨_, _, _, rest⟩ := a
    exact restrict (ih rest) fun _ => List.mem_append_right _

/-- Finite memory interpretation of a heap, starting with no reserved addresses. -/
@[expose] def model : Model lang Unit Memory :=
  ⟨fun g => owns g.2 [], fun _ => trivial, fun p a => exchange p a, by
    intro g l extra r a
    apply discard extra
    have e : (l ++ extra).Perm (extra ++ l) := List.perm_append_comm
    rw [← List.append_assoc]
    exact exchange (e.append_right r) a⟩

theorem update (a : owns h u cs) {p : Ptr} (m : p ∈ u) (w : Outside h h' [p]) :
    owns h' u cs := by
  induction cs generalizing u with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨ps, hp, sep, rest⟩ := a
    have dis : Apart ps [p] := fun i hi k =>
      sep i hi ((List.mem_singleton.mp k).symm ▸ m)
    refine ⟨ps, ?_, sep, ih rest (List.mem_append_right _ m)⟩
    cases c with
    | list => exact ListAt.frame hp dis w
    | pair =>
      obtain ⟨cell, rfl⟩ := hp
      exact ⟨(w _ (dis _ List.mem_cons_self)).trans cell, rfl⟩

/-- Fresh allocation extends the reserved addresses of any frame whose
chunks already exist. No cell in that frame can occupy a hole. -/
theorem allocate_frame (a : owns h u cs) {p : Ptr} (hole : h.get p = none) (c : Cell) :
    owns (h.put p c) (p :: u) cs := by
  induction cs generalizing u with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨ps, hp, sep, rest⟩ := a
    have dis : p ∉ ps := by
      cases d with
      | pair =>
        obtain ⟨cell, rfl⟩ := hp
        intro m
        have e := List.mem_singleton.mp m
        subst p
        cases hole.symm.trans cell
      | list => exact fun mem => occupied hp _ mem hole
    refine ⟨ps, ?_, ?_, restrict (ih rest) ?_⟩
    · cases d with
      | pair =>
        obtain ⟨cell, rfl⟩ := hp
        exact ⟨(put_frame h p c _ (by simpa [Ne, eq_comm] using dis)).trans cell, rfl⟩
      | list =>
        exact ListAt.frame (qs := [p]) hp (fun i hi e =>
          dis ((List.mem_singleton.mp e) ▸ hi)) (put_frame h p c)
    · intro i hi m
      rcases List.mem_cons.mp m with rfl | hu
      · exact dis hi
      · exact sep i hi hu
    · simp only [List.mem_append, List.mem_cons]
      intro i
      exact fun m => m.elim (fun a => .inr (.inl a))
        (fun a => a.elim .inl (fun b => .inr (.inr b)))

/-- All six Table 1 functions have executable bodies. -/
@[expose] def bodies : ∀ f : Name, Option (Exp lang (arg f) (result f))
  | .length => some lengthBody
  | .copy => some copyBody
  | .reverse => some reverseBody
  | .reverseloop => some reverseLoopBody
  | .append => some appendBody
  | .appendloop => some loopBody
  | _ => none

/-- Ghost calls are identity steps, reads and writes use the actual finite memory. -/
@[expose] def operations : ForeignOp lang Unit Memory
  | .openNil, _, g, _, t => t = g
  | .fst, p, g, v, t => LinkedLists.fst g.2 p = some v ∧ t = g
  | .mkcons, a, g, v, t => Mkcons g.2 a.1 a.2 v t.2
  | .length, _, _, _, _ | .copy, _, _, _, _ | .reverse, _, _, _, _
  | .reverseloop, _, _, _, _ => False
  | .snd, p, g, v, t => LinkedLists.snd g.2 p = some v ∧ t = g
  | .setsnd, a, g, _, t => setsnd g.2 a.1 a.2 = some t.2
  | .openCons, _, g, _, t | .closeCons, _, g, _, t | .closeNil, _, g, _, t => t = g
  | .append, _, _, _, _ | .appendloop, _, _, _, _ => False

/-- The Table 1 bodies linked with their primitive and ghost steps. -/
@[expose] def program : Program lang Unit Memory := (bodies, operations)

theorem verified : Verified program Pointwise.defer := by
  intro f e b
  cases f <;> simp [Program.body, program, bodies] at b
  · subst e; exact append_symbolic
  · subst e; exact loop_symbolic
  · subst e; exact length_symbolic
  · subst e; exact copy_symbolic
  · subst e; exact reverse_symbolic
  · subst e; exact reverseLoop_symbolic

theorem foreign_valid : ForeignValid program model := by
  intro f ext i r g v t _ a step
  cases f
  · contradiction
  · contradiction
  case length | copy | reverse | reverseloop => contradiction
  case openNil =>
    change t = g at step
    subst t
    exact ⟨(), holds_nil _, [], ListAt.nil, by simp [Apart], a⟩
  case fst =>
    rcases i with ⟨p, x, n⟩
    change LinkedLists.fst g.2 p = some v ∧ t = g at step
    obtain ⟨read, rfl⟩ := step
    obtain ⟨_, ⟨cell, rfl⟩, sep, rest⟩ := a
    have eq := Option.some.inj (read.symm.trans (fst_contract cell).1)
    subst v
    exact ⟨(), (holds_one _ _).mpr rfl, _, ⟨cell, rfl⟩, sep, rest⟩
  case mkcons =>
    rcases i with ⟨x, n⟩
    rcases t with ⟨⟨⟩, t⟩
    change Mkcons g.2 x n v t at step
    obtain ⟨hole, rfl⟩ := step
    exact ⟨(), holds_nil _, [v], ⟨put_pair .., rfl⟩, by simp [Apart],
      allocate_frame (u := []) a hole (x, n)⟩
  case snd =>
    rcases i with ⟨p, x, n⟩
    change LinkedLists.snd g.2 p = some v ∧ t = g at step
    obtain ⟨read, rfl⟩ := step
    obtain ⟨_, ⟨cell, rfl⟩, sep, rest⟩ := a
    have eq := Option.some.inj (read.symm.trans (snd_contract cell).1)
    subst v
    exact ⟨(), (holds_one _ _).mpr rfl, _, ⟨cell, rfl⟩, sep, rest⟩
  case setsnd =>
    rcases i with ⟨⟨p, n⟩, x, old⟩
    obtain ⟨_, ⟨cell, rfl⟩, sep, rest⟩ := a
    change setsnd g.2 p n = some t.2 at step
    obtain ⟨m, write, hp, w⟩ := setsnd_contract (h := g.2) (p := p) (x := x) ⟨old, cell⟩ n
    have eq := Option.some.inj (write.symm.trans step)
    subst m
    exact ⟨(), holds_nil _, _, ⟨hp, rfl⟩, sep, update rest List.mem_cons_self w⟩
  case openCons =>
    rcases i with ⟨p, xs⟩
    change t = g at step
    subst t
    obtain ⟨ps, hl, _, rest⟩ := a
    obtain ⟨x, ys, n, qs, rfl, rfl, head, fresh, tail⟩ :=
      open_cons (h := g.2) (p := p) (xs := xs) (ps := ps) hl
    refine ⟨(x, ys, n), (holds_one _ _).mpr rfl, [p], ⟨head, rfl⟩, by simp [Apart],
      qs, tail, ?_, restrict rest ?_⟩
    · simpa [Apart] using (show ∀ i ∈ qs, i ≠ p from fun i m e => fresh (e ▸ m))
    · simp only [List.append_nil, List.mem_append, List.not_mem_nil, or_false, List.mem_cons]
      exact fun _ k => k.symm
  case closeCons =>
    rcases i with ⟨p, x, ys, n⟩
    change t = g at step
    subst t
    obtain ⟨_, ⟨head, rfl⟩, _, qs, tail, sep, rest⟩ := a
    have fresh : p ∉ qs := fun m => sep p m List.mem_cons_self
    refine ⟨(), holds_nil _, p :: qs, close_cons head fresh tail, by simp [Apart],
      restrict rest ?_⟩
    simp only [List.append_nil, List.mem_append, List.not_mem_nil, or_false, List.mem_cons,
      Term.eval]
    exact fun _ k => k.symm
  case closeNil =>
    rcases i with ⟨z, xs⟩
    change t = g at step
    subst t
    obtain ⟨ps, hl, _, rest⟩ := a
    obtain ⟨rfl, rfl, rfl⟩ := close_nil (h := g.2) (z := z) (xs := xs) (ps := ps) hl
    exact ⟨(), (holds_one _ _).mpr rfl, rest⟩

/-- The negative test uses realizable inputs. -/
theorem broken_input :
    ∃ m : Memory, owns m [] [.list (.inl 0) [1], .list (.inr ()) []] := by
  let h : Memory := ⟨fun _ => none, 0, fun _ _ => rfl⟩
  exact ⟨h.put 0 (1, .inr ()), [0], ListAt.cons (put_pair ..) (by simp) .nil,
    by simp [Apart], [], ListAt.nil, by simp [Apart], trivial⟩

/-- A finite return from the actual recursive program preserves the frame. -/
theorem append_return {p q z : Link} {xs ys : List Int} {r : List Chunk} {n : Nat}
    (a : owns h [] (.list p xs :: .list q ys :: r))
    (run : Steps program n (.run (.call (L := lang) Name.append (.lit (p, q))) () ((), h) .halt)
      (.done z () ((), h') .halt)) : owns h' [] (.list z (xs ++ ys) :: r) := by
  obtain ⟨_, _, ho⟩ := spatial_return Pointwise.defer_ok verified foreign_valid
    (g := ((), h)) Name.append ((p, q), xs, ys) r (holds_nil _) a run
  exact ho

open MachineRun

/-- Every hand-written execution can run on the machine with any caller. -/
theorem loop_runs {p : Ptr} {q : Link} (a : AppendLoop q h p h')
    {U V : Type} (k : Stack lang U V (Ptr × Link) Unit)
    {endState : State lang Unit Memory U V}
    (rest : Runs (program := program) (.done () (p, q) ((), h') k) endState) :
    Runs (program := program) (.run loopBody (p, q) ((), h) k) endState := by
  induction a generalizing k with
  | @last out p read write =>
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.openCons _ _ _ _ _ () rfl rfl) ?_
    refine before (.bind ..) ?_
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.snd _ _ _ _ _ (Sum.inr ()) rfl ⟨read, rfl⟩) ?_
    refine before (.bind ..) ?_
    refine before (.letE ..) ?_
    refine before (.right _ _ _ _ _ _ () rfl) ?_
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.closeNil _ _ _ _ _ () rfl rfl) ?_
    refine before (.bind ..) ?_
    refine before (.foreign (P := program) Name.setsnd _ _ _ ((), out) _ () rfl write) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.bind ..) ?_
    refine before (.foreign (P := program) Name.closeCons _ _ _ _ _ () rfl rfl) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))
  | next read _ ih =>
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.openCons _ _ _ _ _ () rfl rfl) ?_
    refine before (.bind ..) ?_
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.snd _ _ _ _ _ (Sum.inl _) rfl ⟨read, rfl⟩) ?_
    refine before (.bind ..) ?_
    refine before (.letE ..) ?_
    refine before (.left _ _ _ _ _ _ _ rfl) ?_
    refine before (.call (P := program) Name.appendloop _ _ _ _ loopBody rfl) ?_
    apply ih
    refine before (.restore ..) ?_
    refine before (.drop ..) ?_
    refine before (.bind ..) ?_
    refine before (.foreign (P := program) Name.closeCons _ _ _ _ _ () rfl rfl) ?_
    exact before (.drop ..) (before (.drop ..) (before (.drop ..) rest))

theorem append_runs {p q z : Link} (a : Append q h p h' z) :
    Runs (program := program) (.run (.call (L := lang) Name.append (.lit (p, q))) () ((), h) .halt)
      (.done z () ((), h') .halt) := by
  refine before (.call (P := program) Name.append _ _ _ _ appendBody rfl) ?_
  cases a with
  | empty =>
    refine before (.right _ _ _ _ _ _ () rfl) ?_
    refine before (.letE ..) ?_
    refine before (.foreign (P := program) Name.closeNil _ _ _ _ _ () rfl rfl) ?_
    refine before (.bind ..) ?_
    refine before (.ret ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.restore ..) ?_
    exact ⟨_, .refl _⟩
  | nonempty a =>
    refine before (.left _ _ _ _ _ _ _ rfl) ?_
    refine before (.letE ..) ?_
    refine before (.call (P := program) Name.appendloop _ _ _ _ loopBody rfl) ?_
    apply loop_runs a
    refine before (.restore ..) ?_
    refine before (.bind ..) ?_
    refine before (.ret ..) ?_
    refine before (.drop ..) ?_
    refine before (.drop ..) ?_
    refine before (.restore ..) ?_
    exact ⟨_, .refl _⟩

/-- The spatial VC applies to every pair of separated input lists, including nil.
Existence comes from the finite-heap construction, correctness from the generator. -/
theorem append_total {p q : Link} {xs ys : List Int} {ps qs : List Ptr}
    (a : ListAt h p xs ps) (b : ListAt h q ys qs) (sep : Apart ps qs) :
    ∃ t z rs, Runs (program := program)
      (.run (.call (L := lang) Name.append (.lit (p, q))) () ((), h) .halt)
      (.done z () ((), t) .halt) ∧ ListAt t z (xs ++ ys) rs := by
  obtain ⟨t, z, op⟩ := append_exists a b sep
  obtain ⟨n, st⟩ := append_runs op
  have own : owns h [] [.list p xs, .list q ys] := by
    refine ⟨ps, a, by simp [Apart], qs, b, ?_, trivial⟩
    rw [List.append_nil]
    exact fun i m k => sep i k m
  obtain ⟨rs, ok, _⟩ := append_return own st
  exact ⟨t, z, rs, ⟨n, st⟩, ok⟩

/-- Classify all pointer inputs to the two real foreign operations of Fig. 18.
The primitive layer records invalid pointers as none. Exactly the other case
has successful machine transitions (v3 test/LinkedList.v:287–300). -/
theorem pointer_cases (m : Memory) (p : Ptr) (q : Link) :
    (m.get p = none ∧ LinkedLists.snd m p = none ∧ setsnd m p q = none ∧
      (∀ v t, ¬program.foreign Name.snd p ((), m) v t) ∧
      (∀ v t, ¬program.foreign Name.setsnd (p, q) ((), m) v t)) ∨
    ∃ x n, PairAt m p x n ∧ program.foreign Name.snd p ((), m) n ((), m) ∧
      program.foreign Name.setsnd (p, q) ((), m) () ((), m.put p (x, q)) := by
  cases e : m.get p with
  | none =>
    left
    simp [Program.foreign, program, operations, LinkedLists.snd, setsnd, e]
  | some cell =>
    obtain ⟨x, n⟩ := cell
    right
    refine ⟨x, n, e, ⟨(snd_contract e).1, rfl⟩, ?_⟩
    change setsnd m p q = some (m.put p (x, q))
    simp [setsnd, e]

end Papers.katamaran.AppendVC
