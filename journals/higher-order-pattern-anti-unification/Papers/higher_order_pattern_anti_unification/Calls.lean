module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Sol and Mer.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Typed class calls using first-occurrence coordinates. -/
public import Papers.higher_order_pattern_anti_unification.Partition

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Codomain after all arguments of a neutral base-typed application. -/
@[expose] def lastBase : Ty → String
  | .base b => b
  | .arr _ a => lastBase a

theorem lastBase_fold (as : List Ty) (b : String) :
    lastBase (as.foldr Ty.arr (.base b)) = b := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

/-- Access occurrence types by first occurrence number. Defaults will
never be used for supported positions of a well-scoped row. -/
@[expose] def typeAt (ts : Array (Option Ty)) (i : Nat) : Ty :=
  (ts[i]?.getD none).getD (.base "")

theorem typeAt_first (q : Hole) (i : Nat) (hi : i ∈ q.support) :
    typeAt q.signature.types.toArray (first q.support i) = q.ctx[i]?.getD (.base "") := by
  have lt := List.findIdx_lt_length_of_exists (p := fun j => decide (j = i))
    ⟨i,hi,decide_eq_true rfl⟩
  have eq := original_first q.support i hi
  unfold original first at eq
  rw [List.getElem?_eq_getElem lt] at eq
  simp only [Option.getD_some] at eq
  simp only [typeAt, Hole.signature, List.getElem?_toArray, List.getElem?_map, first,
    List.getElem?_eq_getElem lt, eq, Option.map_some, Option.getD_some]

/-- The canonical left head determines the base type of the disagreement.
A bound head is itself an occurrence, hence has a cached type. -/
@[expose] def resultBase (ts : Array (Option Ty)) : Term → String
  | .bound i => lastBase (typeAt ts i)
  | .const v | .free v => lastBase v.ty
  | _ => ""

theorem resultBase_spec (q : Hole) (b : String) (hn : LongNormal q.ctx q.left (.base b)) :
    resultBase q.signature.types.toArray q.signature.left.head = b := by
  have base {Γ : Context} {t : Term} (n : LongNormal Γ t (.base b)) : Neutral Γ t (.base b) := by
    cases n with
    | base h => exact h
  have h := base hn
  obtain ⟨t, args, e, ha,_⟩ := h.spine
  have head : q.left.head = t := by rw [e, Term.head_apps, ha.head_eq]
  change resultBase _ (q.left.renameBound (first q.support)).head = _
  rw [Term.renameBound_head,head]
  have atom : ∀ (u : Term) (d : Ty), HeadAtom q.ctx u d → q.left.head = u →
      resultBase q.signature.types.toArray (u.renameBound (first q.support)) = lastBase d := by
    intro u d hd eq
    cases hd with
    | free _ | const _ => rfl
    | bound i a look =>
      have mem : i ∈ q.support := List.mem_append_left _ (q.left.head_bound_mem i eq)
      rw [Term.renameBound, resultBase, typeAt_first _ _ mem, look]
      rfl
  rw [atom t _ ha head, lastBase_fold]

/-- One shared class template. Arguments are in the representative's
narrowed order. Each stores the occurrence offset and parameter type. -/
structure Template where
  /-- Unique representative row, used as a fresh integer identifier. -/
  id : Nat
  /-- Result of the fully applied head. -/
  result : String
  /-- First occurrence and type for every retained binder. -/
  params : List (Nat × Ty)
  deriving Repr

/-- Use a single scratch array for all class representatives. -/
@[expose] def create (id : Nat) (q : Hole) (k : Signature) (args : List Nat) (a : Array Nat) :
    Template × Array Nat :=
  let ranks := (positions a 0 q.indices.1).1
  let ts := k.types.toArray
  let ps := args.map fun i =>
    let j := ranks[i]?.getD 0
    (j, typeAt ts j)
  (⟨id, resultBase ts k.left.head, ps⟩, ranks)

/-- Reference type assignment for the live parameters in one context. -/
@[expose] def specs (q : Hole) (is : List Nat) :=
  is.map fun i => (first q.support i, q.ctx[i]?.getD (.base ""))

theorem create_spec (id : Nat) (q : Hole) (b : String) (args : List Nat) (a : Array Nat)
    (hn : LongNormal q.ctx q.left (.base b)) (live : ∀ i ∈ args, i ∈ q.support)
    (fits : ∀ i ∈ q.support, i < a.size) :
    create id q q.signature args a =
      (⟨id,b,specs q args⟩, (positions a 0 q.support).1) := by
  have e : q.indices.1 = q.support := q.indices_spec.1
  simp only [create, e, resultBase_spec q b hn, Prod.mk.injEq, Template.mk.injEq,
    and_true, true_and, specs]
  apply List.map_congr_left
  intro i hi
  have m := live _ hi
  rw [positions_lookup _ _ _ _ m (fits _ m), Nat.zero_add]
  exact congrArg (Prod.mk _) (typeAt_first _ _ m)

/-- Materialize a fresh symbol only at the syntax-tree boundary. -/
@[expose] def Template.symbol (c : Template) (limit : Nat) : Symbol :=
  ⟨freshName (limit+1+c.id), c.params.foldr (fun p a => .arr p.2 a) (.base c.result)⟩

theorem Template.fresh (c : Template) (xs : List Symbol) :
    c.symbol (maxNameBytes xs) ∉ xs := by
  intro h
  have le := nameBytes_le_max xs _ h
  simp only [symbol, freshName_size] at le
  omega

theorem Template.id_eq (x y : Template) (limit : Nat)
    (h : x.symbol limit = y.symbol limit) : x.id = y.id := by
  have eq := congrArg (fun v => v.name.utf8ByteSize) h
  simp only [symbol, freshName_size] at eq
  omega

/-- Read member positions by array lookup and eta-expand at each
parameter's actual type, including higher-order arguments. -/
@[expose] def actuals (refs : Array Nat) (ps : List (Nat × Ty)) :=
  ps.map fun p => etaExpand p.2 (.bound (refs[p.1]?.getD 0))

/-- Expand one class call against a member's local occurrence stream. -/
@[expose] def Template.call (c : Template) (limit : Nat) (r : Hole) :=
  (Term.free (c.symbol limit)).apps (actuals r.indices.1.toArray c.params)

theorem actuals_spec (q r : Hole) (is : List Nat) :
    actuals r.indices.1.toArray (specs q is) =
      is.map fun i => etaExpand (q.ctx[i]?.getD (.base "")) (.bound (q.align r i)) := by
  have e : r.indices.1 = r.support := r.indices_spec.1
  simp only [actuals, e, specs, List.map_map, List.getElem?_toArray,
    Function.comp_def, Hole.align, original]

theorem align_nodup (q r : Hole) (is : List Nat) (h : q.signature = r.signature)
    (nd : is.Nodup) (live : ∀ i ∈ is, i ∈ q.support) :
    (is.map (q.align r)).Nodup := by
  induction is with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have rest : ∀ j ∈ is, j ∈ q.support := fun j hj => live j (List.mem_cons_of_mem _ hj)
    refine List.nodup_cons.mpr ⟨?_, ih tail rest⟩
    intro hi
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
    have e := (align_correct q r h).1.inj j (rest j hj) i (live i List.mem_cons_self) eq
    exact ne (e ▸ hj)

theorem align_typed (q r : Hole) (h : q.signature = r.signature) (i : Nat)
    (hi : i ∈ q.support) (scope : q.scoped) :
    r.ctx[q.align r i]? = some (q.ctx[i]?.getD (.base "")) := by
  rw [List.getElem?_eq_getElem (scope i hi)]
  exact (align_correct q r h).1.typed _ hi _ (List.getElem?_eq_getElem (scope i hi))

theorem actuals_shape (q r : Hole) (is : List Nat) (h : q.signature = r.signature)
    (scope : q.scoped) (live : ∀ i ∈ is, i ∈ q.support) :
    BoundArguments r.ctx (is.map (q.align r)) (actuals r.indices.1.toArray (specs q is)) := by
  rw [actuals_spec]
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    exact .cons (align_typed q r h i (live _ List.mem_cons_self) scope)
      (etaExpand_correct _ _) (ih (fun j hj => live j (List.mem_cons_of_mem _ hj)))

theorem actuals_normal (q r : Hole) (is : List Nat) (h : q.signature = r.signature)
    (scope : q.scoped) (live : ∀ i ∈ is, i ∈ q.support) (b : String) (t : Term)
    (hn : Neutral r.ctx t ((specs q is).foldr (fun p a => Ty.arr p.2 a) (.base b))) :
    Neutral r.ctx (t.apps (actuals r.indices.1.toArray (specs q is))) (.base b) := by
  rw [actuals_spec]
  induction is generalizing t with
  | nil => exact hn
  | cons i is ih =>
    have arg := etaExpand_neutral_pattern r.ctx _ _
      (.bound (align_typed q r h i (live _ List.mem_cons_self) scope)) (.bound _ _)
    exact ih (fun j hj => live j (List.mem_cons_of_mem _ hj)) _ (.app hn arg.1)

theorem call_pattern (q r : Hole) (id limit : Nat) (b : String) (is : List Nat)
    (h : q.signature = r.signature) (scope : q.scoped) (nd : is.Nodup)
    (live : ∀ i ∈ is, i ∈ q.support) :
    Pattern r.ctx (Template.call ⟨id,b,specs q is⟩ limit r) (.base b) :=
  ⟨.base (actuals_normal q r is h scope live b _ (.free _ _)),
    .free (align_nodup q r is h nd live) (actuals_shape q r is h scope live)⟩

/-- Install the same template reference at every member row. -/
@[expose] def attach (c : Template) : List Nat → Array (Option Template) → Array (Option Template)
  | [], a => a
  | i :: is, a => attach c is (a.modify i (fun _ => some c))

/-- Read the actual representative's coordinates and narrowed arguments. -/
@[expose] def fetch (qs : Array Hole) (ks : Array Signature) (args : Buckets)
    (i : Nat) (scratch : Array Nat) : Option (Template × Array Nat) := do
  let q ← qs[i]?
  let k ← ks[i]?
  let is ← args[i]?
  return create i q k is scratch

/-- Build one typed template per class and link every member to it.
The position table is reused between classes. -/
@[expose] def assign (qs : Array Hole) (ks : Array Signature) (args : Buckets) :
    List (List Nat) → Array Nat → Array (Option Template) → Option (Array (Option Template))
  | [], _, out => some out
  | [] :: _, _, _ => none
  | (i :: is) :: gs, scratch, out => do
    let (c,next) ← fetch qs ks args i scratch
    assign qs ks args gs next (attach c (i :: is) out)

/-- Determine the largest live index via the linear occurrence traversal. -/
@[expose] def measureWidth : List Hole → Nat
  | [] => 0
  | q :: qs => max (Sparse.extent q.indices.1).1 (measureWidth qs)

/-- Allocate one template slot per frame hole. -/
@[expose] def Batch.templates (b : Batch) :=
  assign b.holes.toArray b.keys.toArray b.arguments b.groups.1
    (Array.replicate (measureWidth b.holes) 0) (Array.replicate b.holes.length none)

/-- Decode the compact links to concrete typed calls in frame order. -/
@[expose] def expand (limit : Nat) : List Hole → List (Option Template) → Option (List Term)
  | [], [] => some []
  | q :: qs, some c :: cs => do
    let calls ← expand limit qs cs
    return c.call limit q :: calls
  | _, _ => none

/-- The compact output retains only the frame, the ordered input references
and one template link per row. It discards all temporary keys and arrays. -/
structure Solution where
  /-- Rigid context around the disagreement sites. -/
  frame : Frame
  /-- Member-local inputs in frame order. -/
  rows : List Hole
  /-- Every class shares a template. -/
  slots : Array (Option Template)

/-- Execute the algorithm through construction of the shared output. -/
@[expose] def solve (t s : Term) : Option Solution := do
  let b := batch t s
  let slots ← b.templates
  return ⟨b.frame,b.holes,slots⟩

/-- Decode the compact representation. Fresh string materialization
and η expansion occur at this boundary. -/
@[expose] def Solution.decode (v : Solution) (limit : Nat) : Option Term := do
  let calls ← expand limit v.rows v.slots.toList
  let (p,[]) ← v.frame.plug calls | none
  return p

/-- Syntax-tree consumer. Choose fresh names outside both inputs. -/
@[expose] def materialize (t s : Term) : Option Term := do
  let v ← solve t s
  v.decode (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences))

end Papers.higher_order_pattern_anti_unification.Compact
