module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §6, second phase (Lemma 3).
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Index-based implementation of original-order argument narrowing. -/
public import Papers.higher_order_pattern_anti_unification.Compact

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Proof specification for removal of local binders. -/
@[expose] def lower (k : Nat) (xs : List Nat) : List Nat :=
  xs.filterMap (fun i => if i < k then none else some (i-k))

theorem lower_step (k : Nat) (xs : List Nat) :
    lower k (exitBinder xs) = lower (k+1) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | zero => simpa [lower, exitBinder] using ih
    | succ i =>
      unfold lower at *
      simp [exitBinder, List.filterMap_cons, ih]

/-- Preorder pass with explicit local depth. The result is a list of
external de Bruijn references followed by the supplied suffix. -/
@[expose] def collect (k : Nat) : Term → List Nat → List Nat × Nat
  | .bound i, acc => (if i < k then acc else (i-k) :: acc, 1)
  | .const _, acc | .free _, acc => (acc, 1)
  | .lam _ t, acc =>
    let r := collect (k+1) t acc
    (r.1, r.2+1)
  | .app f x, acc =>
    let a := collect k x acc
    let b := collect k f a.1
    (b.1, 1 + a.2 + b.2)

theorem collect_spec (k : Nat) (t : Term) (acc : List Nat) :
    collect k t acc = (lower k t.boundSupport ++ acc, t.nodeSize + t.appCount) := by
  induction t generalizing k acc with
  | bound i =>
    by_cases h : i < k <;> simp [collect, lower, Term.boundSupport, h, Term.nodeSize, Term.appCount]
  | lam a t ih =>
    rw [collect, ih, Term.boundSupport, lower_step, Term.nodeSize, Term.appCount]
    exact Prod.ext rfl (by simp only; omega)
  | app f x ih jh =>
    rw [collect, jh, ih, Term.boundSupport, Term.nodeSize, Term.appCount]
    exact Prod.ext (by simp [lower, List.append_assoc]) (by simp only; omega)
  | _ => rfl

/-- Joint external references in left-before-right order. -/
@[expose] def Hole.indices (q : Hole) : List Nat × Nat :=
  let r := collect 0 q.right []
  let l := collect 0 q.left r.1
  (l.1, l.2 + r.2)

theorem Hole.indices_spec (q : Hole) :
    q.indices.1 = q.left.boundSupport ++ q.right.boundSupport ∧ q.indices.2 ≤ 2*q.size := by
  have h (xs : List Nat) : lower 0 xs = xs := by
    simp [lower]
  simp only [indices, collect_spec, h, List.append_nil, size]
  have := q.left.appCount_lt_size
  have := q.right.appCount_lt_size
  exact ⟨True.intro, by omega⟩

theorem support_length (t : Term) : t.boundSupport.length ≤ t.nodeSize := by
  induction t with
  | bound _ => exact Nat.le_refl _
  | const _ | free _ => exact Nat.zero_le _
  | app f x ih jh =>
    rw [Term.nodeSize, Term.boundSupport, List.length_append]
    exact Nat.add_le_add ih jh
  | lam a t ih =>
    have h := List.length_filterMap_le
      (f := fun i : Nat => if i < 1 then none else some (i-1)) (l := t.boundSupport)
    change (lower 1 t.boundSupport).length ≤ _ at h
    rw [← lower_step 0] at h
    have eq (xs : List Nat) : lower 0 xs = xs := by
      simp [lower]
    rw [eq] at h
    rw [Term.nodeSize, Term.boundSupport]
    omega

theorem Hole.indices_length (q : Hole) : q.indices.1.length ≤ q.size := by
  rw [q.indices_spec.1, List.length_append]
  exact Nat.add_le_add (support_length _) (support_length _)

/-- Buckets are indexed by de Bruijn position in the first pass, and
by equation number in the second. -/
abbrev Buckets := Array (List Nat)

/-- Record one row number at each observed position. -/
@[expose] def place (row : Nat) : List Nat → Buckets → Buckets × Nat
  | [], a => (a, 0)
  | i :: is, a =>
    let r := place row is (a.modify i (row :: ·))
    (r.1, r.2 + 1)

theorem place_spec (row : Nat) (is : List Nat) (a : Buckets) :
    (place row is a).1.size = a.size ∧ (place row is a).2 = is.length := by
  induction is generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨e, c⟩ := ih (a.modify i (row :: ·))
    simp [place, e, c]

theorem place_mem (row : Nat) (is : List Nat) (a : Buckets) (j : Nat)
    (h : j < a.size) (v : Nat) :
    v ∈ ((place row is a).1[j]?).getD [] ↔
      (v = row ∧ j ∈ is) ∨ v ∈ (a[j]?).getD [] := by
  induction is generalizing a with
  | nil => simp [place]
  | cons i is ih =>
    simp only [place, ih (a.modify i (row :: ·)) (by simpa using h)]
    rw [Array.getElem?_modify]
    by_cases e : i = j
    · subst i
      rw [Array.getElem?_eq_getElem h]
      simp [or_left_comm]
      by_cases e : v = row <;> simp [e]
    · simp [e, Ne.symm e]

/-- Fill the position index once for all equations. Count all row
headers, term inspections and insertion attempts. -/
@[expose] def scatter : List Hole → Nat → Buckets → Buckets × Nat
  | [], _, a => (a, 0)
  | q :: qs, row, a =>
    let is := q.indices
    let r := place row is.1 a
    let s := scatter qs (row+1) r.1
    (s.1, 1 + is.2 + r.2 + s.2)

theorem scatter_spec (qs : List Hole) (row : Nat) (a : Buckets) :
    (scatter qs row a).1.size = a.size ∧
    (scatter qs row a).2 ≤ qs.length + 3 * (qs.map Hole.size).sum := by
  induction qs generalizing row a with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨e, c⟩ := ih (row+1) (place row q.indices.1 a).1
    obtain ⟨u, v⟩ := place_spec row q.indices.1 a
    have := q.indices_spec.2
    have := q.indices_length
    simp only [scatter, List.length_cons, List.map_cons, List.sum_cons]
    exact ⟨e.trans u, by omega⟩

theorem scatter_mem (qs : List Hole) (row : Nat) (a : Buckets) (j : Nat)
    (h : j < a.size) (v : Nat) :
    v ∈ ((scatter qs row a).1[j]?).getD [] ↔
      (∃ q, (q,v) ∈ qs.zipIdx row ∧ j ∈ q.indices.1) ∨ v ∈ (a[j]?).getD [] := by
  induction qs generalizing row a with
  | nil => simp [scatter]
  | cons q qs ih =>
    have b := (place_spec row q.indices.1 a).1
    rw [scatter]
    simp only [ih _ _ (b.symm ▸ h), place_mem row _ a j h, List.zipIdx_cons, List.mem_cons,
      Prod.mk.injEq]
    simp only [or_and_right, exists_or, and_assoc, exists_eq_left, or_left_comm, or_assoc]


theorem modify_mass (xs : List (List Nat)) (i row : Nat) :
    ((xs.modify i (row :: ·)).map List.length).sum ≤ (xs.map List.length).sum + 1 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.modify_cons, ↓reduceIte, List.map_cons, List.length_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.modify_cons, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        List.map_cons, List.sum_cons]
      have := ih i
      omega

/-- Total number of entries stored across all buckets. -/
def mass (a : Buckets) := (a.toList.map List.length).sum

theorem modified_lookup (xs : List (List Nat)) (i j row : Nat) :
    (xs.modify i (row :: ·))[j]? = if i = j then xs[j]?.map (row :: ·) else xs[j]? := by
  induction xs generalizing i j with
  | nil => cases i <;> split <;> rfl
  | cons x xs ih =>
    cases i <;> cases j <;> simp only [List.modify_cons, Nat.succ_ne_zero, Nat.zero_ne_add_one,
      Nat.succ_sub_one, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.map_some, Nat.succ.injEq, ih]

theorem place_mass (row : Nat) (is : List Nat) (a : Buckets) :
    mass (place row is a).1 ≤ mass a + is.length := by
  induction is generalizing a with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have h : mass (a.modify i (row :: ·)) ≤ mass a + 1 := by
      have e : (a.modify i (row :: ·)).toList = a.toList.modify i (row :: ·) := by
        apply List.ext_getElem?
        intro j
        rw [Array.getElem?_toList, Array.getElem?_modify, modified_lookup,
          Array.getElem?_toList]
      rw [mass, e]
      exact modify_mass _ _ _
    simp only [place, List.length_cons]
    exact Nat.le_trans (ih _) (by omega)

theorem scatter_mass (qs : List Hole) (row : Nat) (a : Buckets) :
    mass (scatter qs row a).1 ≤ mass a + (qs.map Hole.size).sum := by
  induction qs generalizing row a with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have := place_mass row q.indices.1 a
    have := q.indices_length
    simp only [scatter, List.map_cons, List.sum_cons]
    exact Nat.le_trans (ih _ _) (by omega)

/-- Append only the first occurrence of the current binder for this row.
Each binder is handled in a single batch. -/
@[expose] def record (i : Nat) (out : List Nat) : List Nat :=
  if out.head? = some i then out else i :: out

theorem record_idem (i : Nat) (out : List Nat) :
    record i (record i out) = record i out := by
  unfold record
  split <;> simp_all

/-- Dispatch a bucket of equation IDs, using one indexed update per ID. -/
@[expose] def publish (i : Nat) : List Nat → Buckets → Buckets × Nat
  | [], out => (out, 0)
  | j :: js, out =>
    let r := publish i js (out.modify j (record i))
    (r.1, r.2+1)

theorem publish_count (i : Nat) (js : List Nat) (a : Buckets) :
    (publish i js a).2 = js.length := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simp [publish, ih]

theorem publish_lookup (i : Nat) (js : List Nat) (a : Buckets) (v : Nat) :
    (publish i js a).1[v]? = if v ∈ js then a[v]?.map (record i) else a[v]? := by
  induction js generalizing a with
  | nil => simp [publish]
  | cons j js ih =>
    simp only [publish, ih, Array.getElem?_modify, List.mem_cons]
    by_cases e : j = v
    · subst j
      cases a[v]? <;> by_cases h : v ∈ js <;> simp [h, record_idem]
    · simp [e, Ne.symm e]

/-- Sweep the index from low to high, so cons restores outermost-first
binder order. No row ever scans unused binder positions. -/
@[expose] def gather (a : Buckets) (rows : Nat) : Nat → Buckets × Nat
  | 0 => (Array.replicate rows [], rows)
  | n+1 =>
    let s := gather a rows n
    let r := publish n ((a[n]?).getD []) s.1
    (r.1, s.2 + 1 + r.2)

/-- Predicate of interest for a single row in the transposed index. -/
def selection (a : Buckets) (row : Nat) (n : Nat) : List Nat :=
  ((List.range n).filter (fun i => decide (row ∈ (a[i]?).getD []))).reverse

theorem gather_lookup (a : Buckets) (rows row n : Nat) (hr : row < rows) :
    (gather a rows n).1[row]? = some (selection a row n) := by
  induction n with
  | zero => simp [gather, hr, selection]
  | succ n ih =>
    have ne : (selection a row n).head? ≠ some n := by
      intro e
      have mem := List.mem_of_head? e
      simp [selection] at mem
    change (publish n ((a[n]?).getD []) (gather a rows n).1).1[row]? = _
    rw [publish_lookup, ih]
    by_cases h : row ∈ (a[n]?).getD []
    · rw [ite_eq_left h, Option.map_some, record, ite_eq_right ne]
      simp [selection, List.range_succ, h]
    · simp [selection, List.range_succ, h]


theorem gather_count (a : Buckets) (rows n : Nat) :
    (gather a rows n).2 = rows + n + ((a.toList.take n).map List.length).sum := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    simp only [gather, ih, publish_count, List.take_add_one, List.map_append,
      List.sum_append, Array.getElem?_toList]
    cases a[n]? <;> simp <;> omega

/-- Scatter the observed occurrences by index and sweep each position once,
emitting a distinct, descending list per equation. Count both allocated
arrays, reads of bucket headers, per-occurrence updates, row headers,
and term constructor visits. -/
@[expose] def narrow (width : Nat) (qs : List Hole) : Buckets × Nat :=
  let r := scatter qs 0 (Array.replicate width [])
  let s := gather r.1 qs.length width
  (s.1, width + r.2 + s.2)

theorem narrow_count (width : Nat) (qs : List Hole) :
    (narrow width qs).2 ≤ 2 * width + 2 * qs.length + 4 * (qs.map Hole.size).sum := by
  let a : Buckets := Array.replicate width []
  obtain ⟨sz, le⟩ := scatter_spec qs 0 a
  have b := scatter_mass qs 0 a
  have emp : mass a = 0 := by simp [a, mass]
  have len : (scatter qs 0 a).1.toList.length = width := by simp [sz, a]
  have h := gather_count (scatter qs 0 a).1 qs.length width
  rw [List.take_of_length_le (Nat.le_of_eq len)] at h
  change width + (scatter qs 0 a).2 + (gather (scatter qs 0 a).1 qs.length width).2 ≤ _
  unfold mass at b emp
  omega

/-- Mathematical reference for one row. This filter is never evaluated by narrow. -/
@[expose] def restrictTo (width : Nat) (is : List Nat) : List Nat :=
  ((List.range width).filter (fun i => decide (i ∈ is))).reverse

theorem narrow_lookup (width : Nat) (qs : List Hole) (row : Nat) (q : Hole)
    (h : qs[row]? = some q) :
    (narrow width qs).1[row]? = some (restrictTo width q.indices.1) := by
  let a : Buckets := Array.replicate width []
  have hr := (List.getElem?_eq_some_iff.mp h).1
  change (gather (scatter qs 0 a).1 qs.length width).1[row]? = _
  rw [gather_lookup _ _ _ _ hr]
  unfold selection restrictTo
  congr 2
  apply List.filter_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  have ha : i < a.size := by simpa [a] using hi'
  have z : a[i]? = some [] := by simp [a, hi']
  simp only [scatter_mem qs 0 a i ha, List.mk_mem_zipIdx_iff_getElem?, h, z]
  simp


/-- All external positions in the stored contexts fit the shared index. -/
def Fits (b : Nat) : Frame → Prop
  | .hole q => q.ctx.length ≤ b
  | .atom _ => True
  | .lam _ p => Fits b p
  | .app f x => Fits b f ∧ Fits b x

theorem Fits.pending {b : Nat} {f : Frame} (fit : Fits b f) (acc : List Hole)
    (h : ∀ q ∈ acc, q.ctx.length ≤ b) : ∀ q ∈ f.pending acc, q.ctx.length ≤ b := by
  induction f generalizing acc with
  | hole q =>
    intro r hr
    rcases List.mem_cons.mp hr with e | hm
    · exact e.symm ▸ fit
    · exact h r hm
  | atom _ => exact h
  | lam _ _ ih => exact ih fit acc h
  | app f x ih jh => exact ih fit.1 _ (jh fit.2 acc h)

theorem visit_fits (b n : Nat) (Γ : Context) (t s : Term) (h : Γ.length + n ≤ b) :
    Fits b (visit n Γ t s).1 := by
  induction n generalizing Γ t s with
  | zero => exact h
  | succ n ih =>
    simp only [visit]
    cases (inspect t []).1 <;> cases (inspect s []).1 <;> simp only [dispatch]
    · apply ih; simp; omega
    · exact (show Γ.length ≤ b by omega)
    · exact (show Γ.length ≤ b by omega)
    · split
      · have aux (xs ys : List Term) (f : Frame) (hf : Fits b f) :
            Fits b (branches (visit n Γ) f xs ys).1 := by
          induction xs generalizing f ys with
          | nil => exact hf
          | cons x xs inner =>
            cases ys with
            | nil => exact hf
            | cons y ys =>
              exact inner ys (.app f (visit n Γ x y).1) ⟨hf, ih Γ x y (by omega)⟩
        exact aux _ _ _ True.intro
      · exact (show Γ.length ≤ b by omega)


/-- Size of the skeleton itself, counting each unresolved pair as a pointer. -/
@[expose] def Frame.cells : Frame → Nat
  | .hole _ | .atom _ => 1
  | .app f x => f.cells + x.cells + 1
  | .lam _ p => p.cells + 1

/-- Extract pending equations while counting each visited frame cell. -/
@[expose] def Frame.extract : Frame → List Hole → List Hole × Nat
  | .hole q, acc => (q :: acc, 1)
  | .atom _, acc => (acc, 1)
  | .lam _ p, acc =>
    let r := p.extract acc
    (r.1, r.2 + 1)
  | .app f x, acc =>
    let a := x.extract acc
    let b := f.extract a.1
    (b.1, b.2 + a.2 + 1)

theorem Frame.extract_spec (f : Frame) (acc : List Hole) :
    f.extract acc = (f.pending acc, f.cells) := by
  induction f generalizing acc with
  | lam a t ih => rw [extract, ih]; rfl
  | app f x ih jh => rw [extract, jh, ih]; rfl
  | _ => rfl

theorem visit_cells (n : Nat) (Γ : Context) (t s : Term) :
    (visit n Γ t s).1.cells ≤ (visit n Γ t s).2 := by
  induction n generalizing Γ t s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [visit]
    cases (inspect t []).1 <;> cases (inspect s []).1 <;> simp only [dispatch]
    · rw [Frame.cells]
      exact Nat.le_trans (Nat.succ_le_succ (ih _ _ _)) (Nat.le_add_left _ _)
    · exact Nat.le_add_left _ _
    · exact Nat.le_add_left _ _
    · split
      · have aux (xs ys : List Term) (f : Frame) :
            (branches (visit n Γ) f xs ys).1.cells ≤
              (branches (visit n Γ) f xs ys).2 + f.cells := by
          induction xs generalizing f ys with
          | nil => exact Nat.le_add_left _ _
          | cons x xs inner =>
            cases ys with
            | nil => exact Nat.le_add_left _ _
            | cons y ys =>
              have bound := inner ys (.app f (visit n Γ x y).1)
              rw [Frame.cells] at bound
              have := ih Γ x y
              simp only [branches]
              omega
        apply Nat.le_trans _ (Nat.le_add_left _ _)
        exact aux _ _ (.atom _)
      · exact Nat.le_add_left _ _

/-- Executed first phase and indexed Sol narrowing. Return the skeleton,
pending pairs and every narrowed binder vector together. -/
@[expose] def prepare (t s : Term) : Frame × List Hole × Buckets × Nat :=
  let m := measure t
  let phase := visit m.1 [] t s
  let qs := phase.1.extract []
  let r := narrow m.1 qs.1
  (phase.1, qs.1, r.1, m.2 + phase.2 + qs.2 + r.2 + qs.1.length)

theorem prepare_eq (t s : Term) :
    let r := compile t s
    let qs := r.1.pending []
    prepare t s =
      (r.1, qs, (narrow t.nodeSize qs).1,
       r.2 + r.1.cells + (narrow t.nodeSize qs).2 + qs.length) := by
  simp only [prepare, compile, measure_spec, Frame.extract_spec]


theorem restrictTo_mem (width : Nat) (xs : List Nat) (i : Nat) :
    i ∈ restrictTo width xs ↔ i < width ∧ i ∈ xs := by
  simp [restrictTo]

theorem restrictTo_stable (n m : Nat) (xs : List Nat) (lt : ∀ i ∈ xs, i < n) (le : n ≤ m) :
    restrictTo m xs = restrictTo n xs := by
  induction le with
  | refl => rfl
  | @step m le ih =>
    have h : m ∉ xs := fun e => Nat.not_lt_of_ge le (lt m e)
    unfold restrictTo at ih ⊢
    rw [List.range_succ]
    simpa [h] using ih

theorem binder_vector (vs : List Symbol) (nd : vs.Nodup) :
    vs.map (binderIndex vs) = (List.range vs.length).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, binderIndex_forward vs nd, List.getElem_reverse,
      List.getElem_range, List.length_range]

/-- On the bound-coordinate view of an open AUP, selecting by descending
position reconstructs exactly Sol's ordered argument vector. -/
theorem restrictTo_sol (q : AUP) (qw : q.wellFormed) (Y : Symbol) :
    restrictTo q.args.length q.inputSupport = (solChild q Y).args.map (binderIndex q.args) := by
  unfold restrictTo
  rw [← List.filter_reverse, ← binder_vector q.args qw.2.1, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v hv
  simp only [Function.comp_apply, decide_eq_decide, q.inputSupport_named qw]
  constructor
  · rintro ⟨w, hw, h, e⟩
    have eq := binderIndex_injective q.args hw hv e
    subst w
    exact List.mem_append.mp h
  · exact fun h => ⟨v, hv, List.mem_append.mpr h, rfl⟩

theorem holes_length (qs : List Hole) : qs.length ≤ (qs.map Hole.size).sum := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have h := q.left.nodeSize_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons, Hole.size]
    omega

theorem prepare_count {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    (prepare t s).2.2.2 ≤ 25 * (t.nodeSize + s.nodeSize) := by
  obtain ⟨cost, size, _⟩ := compile_inputs ht hs
  have cells : (compile t s).1.cells ≤ (compile t s).2 :=
    Nat.le_trans (visit_cells _ _ _ _) (Nat.le_add_left _ _)
  have h := holes_length ((compile t s).1.pending [])
  have b := narrow_count t.nodeSize ((compile t s).1.pending [])
  rw [prepare_eq]
  dsimp only
  omega

theorem prepare_valid {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (q : Hole) (h : q ∈ (compile t s).1.pending []) :
    q.ctx.length ≤ t.nodeSize ∧ ∀ i ∈ q.indices.1, i < q.ctx.length := by
  obtain ⟨_, _, _, final, _, _, _, hw, _, _, _, _, rep⟩ := compile_inputs ht hs
  obtain ⟨pairs, sol, pending, _⟩ := rep
  have fit : Fits t.nodeSize (compile t s).1 := by
    simp only [compile, measure_spec]
    exact visit_fits _ _ _ _ _ (by simp)
  refine ⟨fit.pending [] (by simp) q h, ?_⟩
  rw [pending, List.append_nil] at h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, b, tree⟩ := sol z hz
  obtain ⟨l, r, _⟩ := tree.normal hw
  rw [(Hole.indices_spec z.1).1]
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact (Typed.ofType _ _ _ l.hasType).boundSupport_valid i h
  · exact (Typed.ofType _ _ _ r.hasType).boundSupport_valid i h

/-- No valid external index is silently clipped. Consume the actual
prepared row, retaining precisely the external binders used in either input. -/
theorem prepare_lookup {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (row : Nat) (q : Hole) (h : (prepare t s).2.1[row]? = some q) :
    (prepare t s).2.2.1[row]? =
      some (restrictTo q.ctx.length (q.left.boundSupport ++ q.right.boundSupport)) := by
  rw [prepare_eq] at h ⊢
  dsimp only at h ⊢
  have mem := List.mem_of_getElem? h
  obtain ⟨le, lt⟩ := prepare_valid ht hs q mem
  rw [narrow_lookup _ _ _ _ h, restrictTo_stable _ _ _ lt le, q.indices_spec.1]

end Papers.higher_order_pattern_anti_unification.Compact
