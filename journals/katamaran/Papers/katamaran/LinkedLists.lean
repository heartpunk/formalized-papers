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

public import Papers.katamaran.Heap

public section

namespace Papers.katamaran.LinkedLists

/-!
§4.1 and §6.2, Figs. 16–18. A finite memory maps integer addresses to pairs.
An owned footprint lists the addresses of the cells in traversal order. Separating
conjunction requires disjoint footprints. The allocation and update contracts allow
an arbitrary frame. The append relations inspect memory only, never the logical lists.
-/

/-- The pointer type of §4.1. -/
abbrev Ptr := Int

/-- A nullable link. The right injection is the null pointer. -/
abbrev Link := Ptr ⊕ Unit

/-- One integer and the next link. -/
abbrev Cell := Int × Link

/-- Finite partial map. A natural bound on the absolute values of keys is
equivalent to finite support for integer addresses. -/
structure Memory where
  /-- Read the contents of an allocated pointer. -/
  get : Ptr → Option Cell
  /-- All allocated keys lie within a bounded integer interval. -/
  finite : ∃ n : Nat, ∀ p : Ptr, n ≤ p.natAbs → get p = none

/-- Overwrite one entry, preserving finite support. -/
@[expose] def Memory.put (h : Memory) (p : Ptr) (c : Cell) : Memory where
  get r := if r = p then some c else h.get r
  finite := by
    obtain ⟨n, hn⟩ := h.finite
    refine ⟨n + p.natAbs + 1, fun r hr => ?_⟩
    have ne : r ≠ p := by intro eq; subst r; omega
    rw [ite_eq_right ne]
    exact hn r (by omega)

/-- Pair points-to. Its footprint is the singleton containing p. -/
@[expose] def PairAt (h : Memory) (p : Ptr) (x : Int) (q : Link) : Prop :=
  h.get p = some (x, q)

/-- Changes are confined to the listed keys. -/
@[expose] def Outside (h h' : Memory) (ps : List Ptr) : Prop :=
  ∀ r, r ∉ ps → h'.get r = h.get r

/-- The two fragments have no address in common. -/
@[expose] def Apart (ps qs : List Ptr) : Prop :=
  ∀ r, r ∈ ps → r ∉ qs

variable {h h' : Memory} {p : Ptr} {x : Int} {q : Link}
  {ps qs : List Ptr} {xs ys : List Int}

/-- Updating one cell preserves every other cell. -/
theorem put_frame (h : Memory) (p : Ptr) (v : Cell) : Outside h (h.put p v) [p] := by
  intro r hr
  simp [Memory.put, show r ≠ p by simpa using hr]

/-- The updated pair is readable. -/
theorem put_pair (h : Memory) (p : Ptr) (x : Int) (q : Link) :
    PairAt (h.put p (x, q)) p x q := by
  simp [PairAt, Memory.put]

/-- Fig. 16, mkcons. The allocator may choose any free address. -/
@[expose] def Mkcons (h : Memory) (x : Int) (q : Link) (p : Ptr) (h' : Memory) : Prop :=
  h.get p = none ∧ h' = h.put p (x, q)

/-- Finiteness supplies a fresh address for every allocation. -/
theorem mkcons_exists (h : Memory) (x : Int) (q : Link) : ∃ p h', Mkcons h x q p h' := by
  obtain ⟨n, hn⟩ := h.finite
  exact ⟨n, _, hn n (by simp), rfl⟩

/-- Fig. 16, allocation from the empty footprint preserves the entire old heap. -/
theorem mkcons_contract (run : Mkcons h x q p h') :
    PairAt h' p x q ∧ ∀ r c, h.get r = some c → h'.get r = some c := by
  obtain ⟨free, rfl⟩ := run
  refine ⟨put_pair .., fun r c hr => ?_⟩
  have ne : r ≠ p := by intro eq; subst r; rw [free] at hr; contradiction
  exact (put_frame h p _ r (by simpa using ne)).trans hr

/-- Fig. 16, read the first component without consuming the cell. -/
@[expose] def fst (h : Memory) (p : Ptr) : Option Int := (h.get p).map Prod.fst

/-- Fig. 16, read the link without consuming the cell. -/
@[expose] def snd (h : Memory) (p : Ptr) : Option Link := (h.get p).map Prod.snd

/-- Fig. 16, overwrite the first component. Unallocated reads fail. -/
@[expose] def setfst (h : Memory) (p : Ptr) (x : Int) : Option Memory :=
  (h.get p).map fun v => h.put p (x, v.2)

/-- Fig. 16, overwrite the link. Unallocated reads fail. -/
@[expose] def setsnd (h : Memory) (p : Ptr) (q : Link) : Option Memory :=
  (h.get p).map fun v => h.put p (v.1, q)

/-- Fig. 16, fst returns the old integer and leaves both components in place. -/
theorem fst_contract (a : PairAt h p x q) : fst h p = some x ∧ PairAt h p x q :=
  ⟨by unfold fst; rw [show h.get p = some (x, q) from a]; rfl, a⟩

/-- Fig. 16, snd returns the old link and leaves both components in place. -/
theorem snd_contract (a : PairAt h p x q) : snd h p = some q ∧ PairAt h p x q :=
  ⟨by unfold snd; rw [show h.get p = some (x, q) from a]; rfl, a⟩

/-- Fig. 16, setfst only needs an existential old integer. -/
theorem setfst_contract (a : ∃ y, PairAt h p y q) (x : Int) :
    ∃ h', setfst h p x = some h' ∧ PairAt h' p x q ∧ Outside h h' [p] := by
  obtain ⟨y, hy⟩ := a
  refine ⟨h.put p (x, q), ?_, put_pair .., put_frame _ _ _⟩
  unfold setfst
  rw [show h.get p = some (y, q) from hy]
  rfl

/-- Fig. 16, setsnd only needs an existential old link. -/
theorem setsnd_contract (a : ∃ t, PairAt h p x t) (q : Link) :
    ∃ h', setsnd h p q = some h' ∧ PairAt h' p x q ∧ Outside h h' [p] := by
  obtain ⟨t, ht⟩ := a
  refine ⟨h.put p (x, q), ?_, put_pair .., put_frame _ _ _⟩
  unfold setsnd
  rw [show h.get p = some (x, t) from ht]
  rfl

/-- Recursive list points-to with an exact footprint. The head and tail have
disjoint ownership even when the surrounding memory contains cycles. -/
inductive ListAt (h : Memory) : Link → List Int → List Ptr → Prop where
  | nil : ListAt h (.inr ()) [] []
  | cons {p : Ptr} {x : Int} {n : Link} {xs : List Int} {ps : List Ptr}
      (head : PairAt h p x n) (fresh : p ∉ ps) (tail : ListAt h n xs ps) :
      ListAt h (.inl p) (x :: xs) (p :: ps)

/-- Fig. 17, open_nil takes no spatial resource. -/
theorem open_nil (h : Memory) : ListAt h (.inr ()) [] [] := .nil

/-- Fig. 17, close_nil discharges the empty list chunk. -/
theorem close_nil {z : Unit} (a : ListAt h (.inr z) xs ps) :
    z = () ∧ xs = [] ∧ ps = [] := by
  cases a
  exact ⟨rfl, rfl, rfl⟩

/-- Fig. 17, open_cons. Matching [] is impossible. The witness n is the
previously hidden link shared by the exposed pair and the remaining list. -/
theorem open_cons (a : ListAt h (.inl p) xs ps) :
    ∃ y ys n rs, xs = y :: ys ∧ ps = p :: rs ∧ PairAt h p y n ∧
      p ∉ rs ∧ ListAt h n ys rs := by
  cases a with
  | cons head fresh tail => exact ⟨_, _, _, _, rfl, rfl, head, fresh, tail⟩

/-- Fig. 17, close_cons folds two separated chunks into one. -/
theorem close_cons {n : Link} (a : PairAt h p x n) (fresh : p ∉ ps)
    (tail : ListAt h n xs ps) : ListAt h (.inl p) (x :: xs) (p :: ps) :=
  .cons a fresh tail

theorem occupied (l : ListAt h q xs ps) (a : Ptr) (mem : a ∈ ps) :
    h.get a ≠ none := by
  induction l with
  | nil => cases mem
  | cons head _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [show _ = some _ from head]; simp
    · exact ih rest

/-- Frame rule for a whole list, by induction over the spatial predicate. -/
theorem ListAt.frame (a : ListAt h q xs ps) (sep : Apart ps qs) (w : Outside h h' qs) :
    ListAt h' q xs ps := by
  induction a with
  | nil => exact .nil
  | @cons p x n xs ps head fresh _ ih =>
    have same := w p (sep p List.mem_cons_self)
    exact .cons (same.trans head) fresh (ih fun r hr => sep r (List.mem_cons_of_mem _ hr))

/-- Fig. 18, appendloop. Ghost operations leave the concrete memory unchanged.
A non-null tail gives a recursive call, and a null tail performs a single write. -/
inductive AppendLoop (q : Link) : Memory → Ptr → Memory → Prop where
  | last {h h' : Memory} {p : Ptr} (read : snd h p = some (.inr ()))
      (update : setsnd h p q = some h') : AppendLoop q h p h'
  | next {h h' : Memory} {p n : Ptr} (read : snd h p = some (.inl n))
      (call : AppendLoop q h n h') : AppendLoop q h p h'

/-- Fig. 18, append. Return the second head if the first list is empty, and
otherwise return the unchanged first head after the recursive helper. -/
inductive Append (q : Link) : Memory → Link → Memory → Link → Prop where
  | empty (h : Memory) : Append q h (.inr ()) h q
  | nonempty {h h' : Memory} {p : Ptr} (call : AppendLoop q h p h') :
      Append q h (.inl p) h' (.inl p)

/-- The helper is deterministic on any heap where it returns. -/
theorem AppendLoop.unique {t : Memory} (f : AppendLoop q h p h') (g : AppendLoop q h p t) :
    h' = t := by
  induction f with
  | last read update =>
    cases g with
    | last _ update' => exact Option.some.inj (update.symm.trans update')
    | next read' _ => cases read.symm.trans read'
  | next read _ ih =>
    cases g with
    | last read' _ => cases read.symm.trans read'
    | next read' call =>
      cases read.symm.trans read'
      exact ih call

/-- Fig. 18, appendloop on two separated lists. The postcondition's integer
pointer p is injected into Link as in the precondition. Both the combined footprint
and the preservation of all addresses outside the first footprint are explicit. -/
theorem appendloop_exists (a : ListAt h (.inl p) xs ps) (b : ListAt h q ys qs)
    (sep : Apart ps qs) :
    ∃ t, AppendLoop q h p t ∧ ListAt t (.inl p) (xs ++ ys) (ps ++ qs) ∧
      Outside h t ps := by
  induction xs generalizing p ps with
  | nil => cases a
  | cons x xs ih =>
    obtain ⟨y, zs, n, rs, eq, rfl, head, fresh, tail⟩ := open_cons a
    cases eq
    have read := (snd_contract head).1
    have right : p ∉ qs := sep p List.mem_cons_self
    cases n with
    | inl next =>
      have rest : Apart rs qs := fun r hr => sep r (List.mem_cons_of_mem p hr)
      obtain ⟨t, call, chain, frame⟩ := ih tail rest
      refine ⟨t, .next read call, close_cons ((frame p fresh).trans head) ?_ chain, ?_⟩
      · simp [fresh, right]
      · exact fun r hr => frame r (fun e => hr (List.mem_cons_of_mem p e))
    | inr z =>
      obtain ⟨rfl, rfl, rfl⟩ := close_nil tail
      obtain ⟨t, update, first, frame⟩ := setsnd_contract ⟨_, head⟩ q
      have disj : Apart qs [p] := by
        intro r hr hp
        have eq : r = p := by simpa using hp
        exact right (eq ▸ hr)
      exact ⟨t, .last read update, close_cons first right (b.frame disj frame), frame⟩

/-- Fig. 18, correctness for every returning appendloop execution. -/
theorem appendloop_contract (a : ListAt h (.inl p) xs ps) (b : ListAt h q ys qs)
    (sep : Apart ps qs) (run : AppendLoop q h p h') :
    ListAt h' (.inl p) (xs ++ ys) (ps ++ qs) ∧ Outside h h' ps := by
  obtain ⟨_, call, post⟩ := appendloop_exists a b sep
  exact call.unique run ▸ post

/-- The two disjoint list predicates ensure that append can execute. -/
theorem append_exists {r : Link} (a : ListAt h r xs ps) (b : ListAt h q ys qs)
    (sep : Apart ps qs) : ∃ t z, Append q h r t z := by
  cases r with
  | inl p =>
    obtain ⟨t, call, _⟩ := appendloop_exists a b sep
    exact ⟨t, _, .nonempty call⟩
  | inr z => exact ⟨_, _, .empty h⟩

/-- Fig. 18, correctness for every execution of append, including two empty lists. -/
theorem append_contract {r z : Link} (a : ListAt h r xs ps) (b : ListAt h q ys qs)
    (sep : Apart ps qs) (run : Append q h r h' z) :
    ListAt h' z (xs ++ ys) (ps ++ qs) ∧ Outside h h' ps := by
  cases run with
  | empty =>
    obtain ⟨_, rfl, rfl⟩ := close_nil a
    exact ⟨b, fun _ _ => rfl⟩
  | nonempty call => exact appendloop_contract a b sep call

/-- The two spatial predicate names in §4.1. In the VC generator they remain opaque. -/
inductive Chunk where
  | pair (p : Ptr) (x : Int) (q : Link)
  | list (q : Link) (xs : List Int)

/-- §4.1, omitting open_cons leaves no matching pair for the foreign call snd,
even with arbitrary witnesses for both existential variables. -/
theorem missing_open_cons (p : Ptr) (q : Link) (xs ys : List Int) (k : List Chunk → Prop) :
    ¬ ∃ x n, takeChunk (.pair p x n) [.list (.inl p) xs, .list q ys] k := by
  rintro ⟨x, n, l, _, t, eq, rfl, _⟩
  have member : Chunk.pair p x n ∈ [Chunk.list (.inl p) xs, Chunk.list q ys] := by
    rw [eq]
    simp
  simp at member

/-- The ghost lemma exposes the correct cell. The snd precondition consumes
one pair, preserving the two disjoint list chunks. -/
theorem after_open_cons (p : Ptr) (x : Int) (n q : Link) (xs ys : List Int) :
    takeChunk (.pair p x n) [.pair p x n, .list n xs, .list q ys]
      (fun r => r = [Chunk.list n xs, .list q ys]) :=
  ⟨[], _, _, rfl, rfl, rfl⟩

/-- The missing-lemma failure persists under symbolic execution for every solver
satisfying the pointwise specification. The witnesses for snd and both argument
lists can be arbitrary symbolic terms in the current world. -/
theorem missing_open_cons_symbolic {solve : Solver} (ok : Pointwise.Spec solve)
    {w : World} (i : Val w) (wanted heap : Cells Chunk w) (k : Box (Post (Cells Chunk)) w)
    (p : Ptr) (x : Int) (n q : Link) (xs ys : List Int)
    (target : realize i wanted = [.pair p x n])
    (state : realize i heap = [.list (.inl p) xs, .list q ys]) :
    ¬ (consumeS solve wanted heap k).sat i.val := by
  intro sat
  have result := refine_consume ok i wanted heap k (fun _ => True)
    (fun _ _ _ _ _ => trivial) sat
  rw [target, state, consume] at result
  exact missing_open_cons p q xs ys (fun _ => True) ⟨x, n, result⟩

end Papers.katamaran.LinkedLists
