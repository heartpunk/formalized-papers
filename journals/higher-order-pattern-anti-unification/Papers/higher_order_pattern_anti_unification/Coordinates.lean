module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemmas 4 and 6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Joint first-occurrence keys for pairs of terms in binder coordinates. -/
public import Papers.higher_order_pattern_anti_unification.Narrow

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Source-order sequence of external references, including duplicates. -/
@[expose] def Hole.support (q : Hole) := q.left.boundSupport ++ q.right.boundSupport

/-- Each external position has a type in its own context. -/
@[expose] def Hole.scoped (q : Hole) : Prop := ∀ i ∈ q.support, i < q.ctx.length

/-- Partial, typed and injective renaming of the external indices.
Free names remain fixed. Local variables use ordinary lifting. -/
@[expose] def Corresponds (q r : Hole) (ρ : BinderMap) : Prop :=
  PartialBinderMap q.ctx r.ctx q.support ρ ∧
  q.left.renameBound ρ = r.left ∧ q.right.renameBound ρ = r.right

/-- The first position in the occurrence stream, rather than the number
of distinct earlier binders. Gaps are harmless in an equality key. -/
@[expose] def first (xs : List Nat) (i : Nat) : Nat :=
  xs.findIdx (fun j => decide (j = i))

/-- Read the original index at an occurrence position. -/
@[expose] def original (xs : List Nat) (n : Nat) := xs[n]?.getD 0

theorem original_first (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    original xs (first xs i) = i := by
  have lt := List.findIdx_lt_length_of_exists (p := fun j => decide (j = i))
    ⟨i,h,decide_eq_true rfl⟩
  rw [original, first, List.getElem?_eq_getElem lt]
  exact of_decide_eq_true (List.findIdx_getElem (w := lt))

theorem first_map (xs : List Nat) (ρ : BinderMap)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, ρ i = ρ j → i = j) (i : Nat) (hi : i ∈ xs) :
    first (xs.map ρ) (ρ i) = first xs i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    simp only [first, List.map_cons, List.findIdx_cons]
    by_cases h : x = i
    · simp [h]
    · have ne : ρ x ≠ ρ i := fun e => h (inj x List.mem_cons_self i hi e)
      have eq := ih (fun u hu v hv => inj u (List.mem_cons_of_mem _ hu) v
        (List.mem_cons_of_mem _ hv)) ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
      unfold first at eq
      simp [h, ne, eq]

/-- Typed key of a pair. Repetition of types follows actual occurrences,
so unused ambient context entries cannot affect equivalence. -/
structure Signature where
  /-- Left term with external indices replaced by occurrence positions. -/
  left : Term
  /-- Right term with the same renaming, shared across both sides. -/
  right : Term
  /-- Type of each external occurrence. None cannot occur on scoped input. -/
  types : List (Option Ty)
  deriving DecidableEq, Repr

/-- Reference signature. Its list searches only specify the indexed pass. -/
@[expose] def Hole.signature (q : Hole) : Signature :=
  ⟨q.left.renameBound (first q.support), q.right.renameBound (first q.support),
    q.support.map (fun i => q.ctx[i]?)⟩

theorem Corresponds.support {q r : Hole} {ρ : BinderMap} (h : Corresponds q r ρ) :
    r.support = q.support.map ρ := by
  simp only [Hole.support, ← h.2.1, ← h.2.2, Term.boundSupport_rename, List.map_append]

theorem Corresponds.signature {q r : Hole} {ρ : BinderMap} (h : Corresponds q r ρ)
    (hq : q.scoped) : q.signature = r.signature := by
  have agree (i : Nat) (hi : i ∈ q.support) :
      first q.support i = first r.support (ρ i) := by
    rw [h.support]
    exact (first_map q.support ρ h.1.inj i hi).symm
  unfold Hole.signature
  rw [← h.2.1, ← h.2.2, Term.renameBound_comp, Term.renameBound_comp]
  congr 1
  · exact Term.renameBound_agree_support _ _ _ (fun i hi => agree i (List.mem_append_left _ hi))
  · exact Term.renameBound_agree_support _ _ _ (fun i hi => agree i (List.mem_append_right _ hi))
  · rw [h.support, List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.getElem?_eq_getElem (hq i hi)]
    exact (h.1.typed i hi _ (List.getElem?_eq_getElem (hq i hi))).symm

/-- Match an external source binder through its first occurrence to the
target coordinate at exactly that position. -/
@[expose] def Hole.align (q r : Hole) : BinderMap := original r.support ∘ first q.support

theorem Hole.restore (q : Hole) :
    q.signature.left.renameBound (original q.support) = q.left ∧
    q.signature.right.renameBound (original q.support) = q.right := by
  simp only [signature, Term.renameBound_comp]
  constructor
  · exact (Term.renameBound_agree_support _ _ id (fun i hi =>
      original_first _ _ (List.mem_append_left _ hi))).trans (Term.renameBound_id _)
  · exact (Term.renameBound_agree_support _ _ id (fun i hi =>
      original_first _ _ (List.mem_append_right _ hi))).trans (Term.renameBound_id _)

theorem align_terms (q r : Hole) (h : q.signature = r.signature) :
    q.left.renameBound (q.align r) = r.left ∧ q.right.renameBound (q.align r) = r.right := by
  have eq := r.restore
  rw [← h] at eq
  simpa only [Hole.signature, Term.renameBound_comp, Hole.align] using eq

theorem align_positions (q r : Hole) (h : q.signature = r.signature) :
    q.support.map (q.align r) = r.support := by
  obtain ⟨l,k⟩ := align_terms q r h
  simp only [Hole.support, ← l, ← k, Term.boundSupport_rename, List.map_append]

theorem align_correct (q r : Hole) (h : q.signature = r.signature) :
    Corresponds q r (q.align r) := by
  refine ⟨⟨?_, ?_⟩, align_terms q r h⟩
  · have types := congrArg Signature.types h
    change q.support.map (fun i => q.ctx[i]?) = r.support.map (fun i => r.ctx[i]?) at types
    rw [← align_positions q r h, List.map_map] at types
    intro i hi a ha
    exact (List.map_inj_left.mp types i hi).symm.trans ha
  · have back : q.support.map (r.align q ∘ q.align r) = q.support.map id := by
      rw [← List.map_map, align_positions q r h, align_positions r q h.symm, List.map_id]
    intro i hi j hj e
    exact (List.map_inj_left.mp back i hi).symm.trans
      ((congrArg (r.align q) e).trans (List.map_inj_left.mp back j hj))

/-- Exact equivalence in bound coordinates. The forward direction
constructs a concrete renaming rather than assuming one. -/
theorem signature_iff (q r : Hole) (hq : q.scoped) :
    q.signature = r.signature ↔ ∃ ρ, Corresponds q r ρ :=
  ⟨fun h => ⟨q.align r, align_correct q r h⟩, fun ⟨_,h⟩ => h.signature hq⟩

/-- Equal signatures suffice to reuse an actual terminal call after
applying the computed correspondence. -/
theorem align_output (q r : Hole) (h : q.signature = r.signature) (final : State)
    (hw : final.wellFormed) (hs : final.scoped) (cl : final.storeClashes)
    (sat : final.mergeSaturated) (a : Ty) (p u : Term)
    (l : BoundTree final q.ctx a q.left q.right p)
    (k : BoundTree final r.ctx a r.left r.right u) :
    p.renameBound (q.align r) = u := by
  obtain ⟨hm, he, hf⟩ := align_correct q r h
  exact l.covariance k hw hs cl sat _ hm he hf


/-- Fill from right to left so the earliest index wins. The entire
scratch array is reused without clearing unused positions. -/
@[expose] def positions (a : Array Nat) : Nat → List Nat → Array Nat × Nat
  | _, [] => (a, 0)
  | n, i :: is =>
    let rest := positions a (n+1) is
    (rest.1.modify i (fun _ => n), rest.2+1)

theorem positions_spec (a : Array Nat) (n : Nat) (xs : List Nat) :
    (positions a n xs).1.size = a.size ∧ (positions a n xs).2 = xs.length := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨eq, count⟩ := ih (n+1)
    simp [positions, eq, count]

theorem positions_lookup (a : Array Nat) (n : Nat) (xs : List Nat) (i : Nat)
    (hi : i ∈ xs) (lt : i < a.size) :
    (positions a n xs).1[i]? = some (n + first xs i) := by
  induction xs generalizing n with
  | nil => cases hi
  | cons x xs ih =>
    simp only [positions, Array.getElem?_modify, first, List.findIdx_cons]
    by_cases e : x = i
    · have h : i < (positions a (n+1) xs).1.size := by
        rw [(positions_spec _ _ _).1]
        exact lt
      rw [List.mem_cons] at hi
      rw [Array.getElem?_eq_getElem h]
      simp [e]
    · have eq := ih (n+1) ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
      simp only [first] at eq
      simp [e, eq, Nat.add_assoc, Nat.add_comm 1]

/-- Shift a renaming under k lambdas in a single operation. -/
@[expose] def atDepth (k : Nat) (ρ : BinderMap) : BinderMap :=
  fun i => if i < k then i else ρ (i-k) + k

theorem atDepth_succ (k : Nat) (ρ : BinderMap) :
    atDepth (k+1) ρ = (atDepth k ρ).lift := by
  funext i
  cases i with
  | zero => simp [atDepth, BinderMap.lift]
  | succ i => by_cases h : i < k <;> simp [atDepth, BinderMap.lift, h, Nat.add_assoc]

/-- Single traversal with depth arithmetic at each bound variable. -/
@[expose] def remap (ρ : BinderMap) (k : Nat) : Term → Term × Nat
  | .bound i => (.bound (atDepth k ρ i), 1)
  | .free v => (.free v, 1)
  | .const c => (.const c, 1)
  | .lam a t =>
    let b := remap ρ (k+1) t
    (.lam a b.1, 1+b.2)
  | .app f x =>
    let l := remap ρ k f
    let r := remap ρ k x
    (.app l.1 r.1, 1+l.2+r.2)

theorem remap_spec (ρ : BinderMap) (k : Nat) (t : Term) :
    remap ρ k t = (t.renameBound (atDepth k ρ), t.nodeSize + t.appCount) := by
  induction t generalizing k with
  | lam a t ih =>
    rw [remap, ih, atDepth_succ, Term.renameBound, Term.nodeSize, Term.appCount]
    exact Prod.ext rfl (by simp only; omega)
  | app f x ih jh =>
    rw [remap, ih, jh, Term.renameBound, Term.nodeSize, Term.appCount]
    exact Prod.ext rfl (by simp only; omega)
  | _ => rfl


/-- Array-based access to the current binder type stack. The nearest
binder occupies the last cell. -/
@[expose] def projectTypes (env : Array Ty) : List Nat → List (Option Ty) × Nat
  | [] => ([], 0)
  | i :: is =>
    let tail := projectTypes env is
    let ty := if i < env.size then env[env.size-1-i]? else none
    (ty :: tail.1, tail.2+1)

theorem projectTypes_spec (env : Array Ty) (xs : List Nat) :
    projectTypes env xs = (xs.map (fun i => env.toList.reverse[i]?), xs.length) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [projectTypes, ih, List.map_cons, List.length_cons]
    by_cases h : i < env.size
    · have e : i < env.toList.length := by simpa using h
      rw [ite_eq_left h, List.getElem?_reverse e]
      simp
    · have e : env.toList.reverse.length ≤ i := by simp; omega
      rw [ite_eq_right h, List.getElem?_eq_none e]

/-- Produce the actual joint signature with one reusable position
array, a binder stack and one depth-aware remap pass per term. -/
@[expose] def keyFor (q : Hole) (env : Array Ty) (a : Array Nat) :
    Signature × Array Nat × Nat :=
  let stream := q.indices
  let pos := positions a 0 stream.1
  let rank := fun i : Nat => pos.1[i]?.getD 0
  let l := remap rank 0 q.left
  let r := remap rank 0 q.right
  let tys := projectTypes env stream.1
  (⟨l.1,r.1,tys.1⟩, pos.1, stream.2 + pos.2 + l.2 + r.2 + tys.2)

theorem keyFor_spec (q : Hole) (env : Array Ty) (a : Array Nat)
    (he : env.toList.reverse = q.ctx) (lt : ∀ i ∈ q.support, i < a.size) :
    (keyFor q env a).1 = q.signature ∧
    (keyFor q env a).2.1.size = a.size ∧
    (keyFor q env a).2.2 ≤ 6 * q.size := by
  have stream : q.indices.1 = q.support := q.indices_spec.1
  let rank := fun i : Nat => (positions a 0 q.support).1[i]?.getD 0
  have eq : ∀ i ∈ q.support, atDepth 0 rank i = first q.support i := by
    intro i hi
    simp [atDepth, rank, positions_lookup a 0 q.support i hi (lt i hi)]
  have l := q.left.renameBound_agree_support (atDepth 0 rank) (first q.support)
    (fun i hi => eq i (List.mem_append_left _ hi))
  have r := q.right.renameBound_agree_support (atDepth 0 rank) (first q.support)
    (fun i hi => eq i (List.mem_append_right _ hi))
  obtain ⟨sz, count⟩ := positions_spec a 0 q.support
  have lc := q.left.appCount_lt_size
  have rc := q.right.appCount_lt_size
  have len : q.support.length ≤ q.size := stream ▸ q.indices_length
  have c := q.indices_spec.2
  simp only [keyFor, stream, remap_spec, projectTypes_spec, he]
  refine ⟨?_, sz, ?_⟩
  · exact (congrArg (fun y => Signature.mk _ y (q.support.map (fun i => q.ctx[i]?))) r).trans
      (congrArg (fun x => Signature.mk x _ _) l)
  · unfold Hole.size at *
    omega

/-- Agreement between a frame's context links and the actual path from
its root. This allows random access from one threaded type stack. -/
@[expose] def Paths (Γ : Context) : Frame → Prop
  | .hole q => Γ = q.ctx
  | .atom _ => True
  | .lam a p => Paths (a :: Γ) p
  | .app f x => Paths Γ f ∧ Paths Γ x

theorem visit_paths (n : Nat) (Γ : Context) (t s : Term) :
    Paths Γ (visit n Γ t s).1 := by
  induction n generalizing Γ t s with
  | zero => rfl
  | succ n ih =>
    simp only [visit]
    cases (inspect t []).1 <;> cases (inspect s []).1 <;> simp only [dispatch]
    · exact ih _ _ _
    · rfl
    · rfl
    · split
      · have aux (xs ys : List Term) (f : Frame) (hf : Paths Γ f) :
            Paths Γ (branches (visit n Γ) f xs ys).1 := by
          induction xs generalizing f ys with
          | nil => exact hf
          | cons x xs inner =>
            cases ys with
            | nil => exact hf
            | cons y ys =>
              exact inner ys (.app f (visit n Γ x y).1) ⟨hf, ih Γ x y⟩
        exact aux _ _ _ True.intro
      · rfl

/-- Explicit state threaded through the complete traversal. -/
structure Sweep where
  /-- Binder type stack, restored when returning from an abstraction. -/
  env : Array Ty
  /-- Mutable scratch space for all external references. -/
  ranks : Array Nat
  /-- Signatures consed right to left to recover preorder. -/
  keys : List Signature
  /-- Constructor, stack, and indexed-access visits. -/
  visits : Nat

/-- A single pass over a frame. Both sibling traversals use the same
threaded arrays. The enclosing stack is never indexed by list search. -/
@[expose] def sweep : Frame → Sweep → Sweep
  | .atom _, st => { st with visits := st.visits + 1 }
  | .hole q, st =>
    let r := keyFor q st.env st.ranks
    ⟨st.env, r.2.1, r.1 :: st.keys, st.visits + r.2.2 + 1⟩
  | .lam a p, st =>
    let r := sweep p { st with env := st.env.push a }
    { r with env := r.env.pop, visits := r.visits + 3 }
  | .app f x, st =>
    let r := sweep f (sweep x st)
    { r with visits := r.visits + 1 }

theorem Frame.pending_append (f : Frame) (acc : List Hole) :
    f.pending acc = f.pending [] ++ acc := by
  induction f generalizing acc with
  | atom _ | hole _ => rfl
  | lam _ _ ih => exact ih acc
  | app f x ih jh =>
    rw [Frame.pending, Frame.pending, ih, ih (x.pending []), jh acc, List.append_assoc]

theorem sweep_spec (f : Frame) (st : Sweep) (paths : Paths st.env.toList.reverse f)
    (valid : ∀ q ∈ f.pending [], ∀ i ∈ q.support, i < st.ranks.size) :
    let r := sweep f st
    r.env = st.env ∧ r.ranks.size = st.ranks.size ∧
    r.keys = (f.pending []).map Hole.signature ++ st.keys ∧
    r.visits ≤ st.visits + 3*f.cells + 6*f.residual := by
  induction f generalizing st with
  | atom h =>
    simp only [sweep, Frame.pending, Frame.cells, Frame.residual, List.map_nil, List.nil_append]
    exact ⟨True.intro,True.intro,True.intro,by omega⟩
  | hole q =>
    obtain ⟨eq, sz, cost⟩ := keyFor_spec q st.env st.ranks paths (valid q List.mem_cons_self)
    simp only [sweep, Frame.pending, Frame.cells, Frame.residual, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact ⟨True.intro, sz, congrArg (· :: st.keys) eq, by omega⟩
  | lam a p ih =>
    let mid := { st with env := st.env.push a }
    have h : Paths mid.env.toList.reverse p := by
      simpa [mid, Paths] using paths
    obtain ⟨e, sz, keys, cost⟩ := ih mid h valid
    simp only [sweep, Frame.pending, Frame.cells, Frame.residual]
    change (sweep p mid).env.pop = st.env ∧ _
    rw [e]
    have v : mid.visits = st.visits := rfl
    exact ⟨Array.pop_push, sz, keys, by change (sweep p mid).visits + 3 ≤ _; omega⟩
  | app f x ih jh =>
    rw [Frame.pending, Frame.pending_append] at valid
    obtain ⟨e, sz, keys, cost⟩ := jh st paths.2
      (fun q hq => valid q (List.mem_append_right _ hq))
    have pe : Paths (sweep x st).env.toList.reverse f := by rw [e]; exact paths.1
    obtain ⟨e', sz', keys', cost'⟩ := ih (sweep x st) pe
      (fun q hq i hi => by rw [sz]; exact valid q (List.mem_append_left _ hq) i hi)
    simp only [sweep, Frame.pending, Frame.cells, Frame.residual]
    exact ⟨e'.trans e, sz'.trans sz,
      by rw [keys', keys, Frame.pending_append f (x.pending []),
        List.map_append, List.append_assoc],
      by omega⟩


/-- Compact input to the remaining equality partition and representative
selection steps. Each position in holes, arguments and keys is one row. -/
structure Batch where
  /-- The partially assembled output. -/
  frame : Frame
  /-- Input pair references in output order. -/
  holes : List Hole
  /-- Narrowed binder positions by row. -/
  arguments : Buckets
  /-- Canonical shared-coordinate signatures. -/
  keys : List Signature
  /-- Total counted visits to this point. -/
  visits : Nat

/-- Execute the compact phases through joint key construction, sharing
the initialization pass and a single scratch array across all rows. -/
@[expose] def batch (t s : Term) : Batch :=
  let m := measure t
  let phase := visit m.1 [] t s
  let qs := phase.1.extract []
  let args := narrow m.1 qs.1
  let prep := m.2 + phase.2 + qs.2 + args.2 + qs.1.length
  let r := sweep phase.1 ⟨#[], Array.replicate m.1 0, [], m.1⟩
  ⟨phase.1, qs.1, args.1, r.keys, prep + r.visits⟩

theorem batch_arguments {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (row : Nat) (q : Hole) (h : (batch t s).holes[row]? = some q) :
    (batch t s).arguments[row]? =
      some (restrictTo q.ctx.length (q.left.boundSupport ++ q.right.boundSupport)) :=
  prepare_lookup ht hs row q h

theorem batch_holes (t s : Term) : (batch t s).holes = (compile t s).1.pending [] := by
  simp only [batch, compile, Frame.extract_spec]

theorem batch_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    (batch t s).keys = (batch t s).holes.map Hole.signature ∧
    (batch t s).visits ≤ 56 * (t.nodeSize + s.nodeSize) := by
  let f := (compile t s).1
  let st : Sweep := ⟨#[], Array.replicate (measure t).1 0, [], (measure t).1⟩
  have ok : Paths st.env.toList.reverse f := visit_paths _ _ _ _
  have valid : ∀ q ∈ f.pending [], ∀ i ∈ q.support, i < st.ranks.size := by
    intro q hq i hi
    obtain ⟨le, lt⟩ := prepare_valid ht hs q hq
    rw [q.indices_spec.1] at lt
    have e : st.ranks.size = t.nodeSize := by simp [st, measure_spec]
    rw [e]
    exact Nat.lt_of_lt_of_le (lt i hi) le
  obtain ⟨_, _, keys, cost⟩ := sweep_spec f st ok valid
  have p := prepare_count ht hs
  obtain ⟨c, w, _⟩ := compile_inputs ht hs
  have cells : f.cells ≤ (compile t s).2 :=
    Nat.le_trans (visit_cells _ _ _ _) (Nat.le_add_left _ _)
  have payload : f.residual ≤ t.nodeSize + s.nodeSize := by
    simpa [Frame.pending_size, f] using w
  have stv : st.visits = t.nodeSize := by simp [st, measure_spec]
  rw [batch_holes]
  refine ⟨?_, ?_⟩
  · exact keys.trans (List.append_nil _)
  · change (prepare t s).2.2.2 + (sweep f st).visits ≤ _
    omega

/-- Equality in the actual batch is equivalent to existence of a typed
simultaneous renaming on the live support. -/
theorem batch_iff {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (i j : Nat) (q r : Hole)
    (hi : (batch t s).holes[i]? = some q) (hj : (batch t s).holes[j]? = some r) :
    (batch t s).keys[i]? = (batch t s).keys[j]? ↔ ∃ ρ, Corresponds q r ρ := by
  have valid : q.scoped := by
    have h := List.mem_of_getElem? hi
    rw [batch_holes] at h
    have bound := (prepare_valid ht hs q h).2
    rw [q.indices_spec.1] at bound
    exact bound
  rw [(batch_spec ht hs).1, List.getElem?_map, List.getElem?_map, hi, hj]
  simpa using signature_iff q r valid

end Papers.higher_order_pattern_anti_unification.Compact
