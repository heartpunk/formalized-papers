module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemmas 5–6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
A direct-address alternative for partitioning bounded word sequences. -/
public import Papers.higher_order_pattern_anti_unification.Coordinates

public section
namespace Papers.higher_order_pattern_anti_unification.Sparse

variable {α : Type}

/-- Suffixes still to be read, paired with the original row labels. -/
abbrev Rows (α : Type) := List (List Nat × α)

/-- The list of labels at one key, with multiplicities in input order. -/
@[expose] def labels (key : List Nat) : Rows α → List α
  | [] => []
  | (k,v) :: rs => if k = key then v :: labels key rs else labels key rs

/-- The rows that descend through one child of a prefix. -/
@[expose] def below (i : Nat) : Rows α → Rows α
  | [] => []
  | ([],_) :: rs => below i rs
  | (j :: k,v) :: rs => if j = i then (k,v) :: below i rs else below i rs

theorem below_labels (i : Nat) (k : List Nat) (rs : Rows α) :
    labels k (below i rs) = labels (i :: k) rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨_ | ⟨j,t⟩,v⟩
    · simpa [below, labels] using ih
    · by_cases h : j = i <;> simp [below, h, labels, ih]

/-- One array reused between all prefix groups. -/
abbrev Table (α : Type) := Array (Rows α)

/-- Bucket access. The caller proves relevant words fit the allocated array. -/
@[expose] def read (a : Table α) (i : Nat) : Rows α := a[i]?.getD []

/-- All buckets are available for the next pass. -/
@[expose] def EmptyTable (a : Table α) : Prop := ∀ i, read a i = []

/-- The required range of the digit alphabet. -/
@[expose] def Fits (n : Nat) (rs : Rows α) : Prop :=
  ∀ row ∈ rs, ∀ i ∈ row.1, i < n

/-- A prefix's completed labels and nonempty child indices. -/
structure Split (α : Type) where
  /-- Buckets indexed by the next digit. -/
  tab : Table α
  /-- Indices that first received a row. -/
  used : List Nat
  /-- Labels whose keys end at this prefix. -/
  done : List α
  /-- Number of row visits. -/
  count : Nat

/-- Distribute from right to left to preserve the order of duplicate keys.
Read each digit once and touch only one slot, regardless of the array size. -/
@[expose] def split (a : Table α) : Rows α → Split α
  | [] => ⟨a, [], [], 0⟩
  | ([],v) :: rs =>
    let s := split a rs
    ⟨s.tab, s.used, v :: s.done, s.count+1⟩
  | (i :: k,v) :: rs =>
    let s := split a rs
    let used := if (read s.tab i).isEmpty then i :: s.used else s.used
    ⟨s.tab.modify i ((k,v) :: ·), used, s.done, s.count+1⟩

theorem read_modify (a : Table α) (i j : Nat) (h : i < a.size) (f : Rows α → Rows α) :
    read (a.modify i f) j = if i = j then f (read a j) else read a j := by
  unfold read
  rw [Array.getElem?_modify]
  by_cases e : i = j
  · subst j
    simp [Array.getElem?_eq_getElem h]
  · simp [e]

theorem split_spec (a : Table α) (rs : Rows α) (empty : EmptyTable a) (fit : Fits a.size rs) :
    (split a rs).tab.size = a.size ∧ (split a rs).done = labels [] rs ∧
    (split a rs).count = rs.length ∧ (split a rs).used.Nodup ∧
    (split a rs).used.length ≤ rs.length ∧
    (∀ i, read (split a rs).tab i = below i rs) ∧
    (∀ i, i ∈ (split a rs).used ↔ below i rs ≠ []) := by
  induction rs with
  | nil => simp [split, labels, below]; exact empty
  | cons x rs ih =>
    obtain ⟨sz, done, count, nd, le, rd, mem⟩ :=
      ih (fun r h => fit r (List.mem_cons_of_mem _ h))
    rcases x with ⟨_ | ⟨j,k⟩,v⟩
    · simp only [split, labels, below, ite_true, List.length_cons]
      exact ⟨sz, by rw [done], by rw [count], nd, by omega, rd, mem⟩
    · have lt : j < (split a rs).tab.size := by
        rw [sz]
        exact fit _ List.mem_cons_self j List.mem_cons_self
      simp only [split, Array.size_modify, labels, List.cons_ne_nil, ↓reduceIte, List.length_cons]
      refine ⟨sz, done, by rw [count], ?_, ?_, ?_, ?_⟩
      · split
        · rename_i e
          exact List.nodup_cons.mpr ⟨fun m => (mem j).mp m
            ((rd j).symm.trans (List.isEmpty_iff.mp e)), nd⟩
        · exact nd
      · split
        · exact Nat.succ_le_succ le
        · omega
      · intro i
        rw [read_modify _ _ _ lt, rd, below]
      · intro i
        by_cases e : j = i
        · subst i
          cases h : below j rs <;> simp [below, rd, h, mem]
        · simp [below, e]
          split <;> simp [Ne.symm e, mem]

/-- A word per remaining digit plus one terminal per row. -/
@[expose] def mass : Rows α → Nat
  | [] => 0
  | (k,_) :: rs => k.length + 1 + mass rs

/-- Total unprocessed length across the active prefix groups. -/
@[expose] def work (todo : List (Rows α)) : Nat := (todo.map mass).sum

theorem work_cons (g : Rows α) (todo : List (Rows α)) :
    work (g :: todo) = mass g + work todo := by simp [work]

theorem work_insert (i : Nat) (k : List Nat) (v : α) (rs : Rows α)
    (ids : List Nat) (nd : ids.Nodup) :
    work (ids.map (fun j => below j ((i :: k,v) :: rs))) =
      (if i ∈ ids then k.length + 1 else 0) + work (ids.map (fun j => below j rs)) := by
  induction ids with
  | nil => simp [work]
  | cons j js ih =>
    obtain ⟨ne, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, work_cons, work_cons, ih nd', below]
    by_cases e : i = j
    · subst i
      simp [mass, ne, Nat.add_assoc]
    · simp [e, Nat.add_left_comm]

theorem work_below (rs : Rows α) (ids : List Nat) (nd : ids.Nodup) :
    work (ids.map (fun j => below j rs)) + rs.length ≤ mass rs := by
  induction rs with
  | nil =>
    induction ids with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      simpa [work, mass, below] using ih (List.nodup_cons.mp nd).2
  | cons x xs ih =>
    rcases x with ⟨_ | ⟨i,k⟩,v⟩
    · simp only [below, List.length_cons, List.length_nil, mass]; omega
    · rw [work_insert _ _ _ _ _ nd, List.length_cons, mass, List.length_cons]
      split <;> omega

/-- Move the touched buckets onto a worklist and clear only those cells. -/
@[expose] def drain : List Nat → Table α → List (Rows α) → Table α × List (Rows α) × Nat
  | [], a, todo => (a, todo, 0)
  | i :: is, a, todo =>
    let r := drain is a todo
    let xs := read r.1 i
    (r.1.modify i (fun _ => []), xs :: r.2.1, r.2.2 + 1)

theorem drain_spec (ids : List Nat) (a : Table α) (todo : List (Rows α)) (nd : ids.Nodup)
    (fit : ∀ i ∈ ids, i < a.size) :
    (drain ids a todo).1.size = a.size ∧
    (drain ids a todo).2.1 = ids.map (read a) ++ todo ∧
    (drain ids a todo).2.2 = ids.length ∧
    (∀ i, read (drain ids a todo).1 i = if i ∈ ids then [] else read a i) := by
  induction ids with
  | nil => simp [drain]
  | cons j js ih =>
    obtain ⟨ne, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨sz, e, cnt, rd⟩ := ih nd' (fun i h => fit i (List.mem_cons_of_mem _ h))
    have lt : j < (drain js a todo).1.size := by rw [sz]; exact fit _ List.mem_cons_self
    simp only [drain, Array.size_modify, sz, e, cnt, rd j, ne, ↓reduceIte,
      List.map_cons, List.cons_append, List.length_cons]
    refine ⟨True.intro, True.intro, True.intro, ?_⟩
    intro i
    rw [read_modify _ _ _ lt, rd]
    by_cases e : i = j
    · simp [e]
    · simp [e, Ne.symm e]

theorem below_fit (rs : Rows α) (n : Nat) (fit : Fits n rs) (j : Nat) :
    Fits n (below j rs) := by
  induction rs with
  | nil => exact fit
  | cons x rs ih =>
    have tail := ih (fun r h => fit _ (List.mem_cons_of_mem _ h))
    rcases x with ⟨_ | ⟨i,k⟩,v⟩
    · exact tail
    · rw [below]
      split
      · intro row h
        rcases List.mem_cons.mp h with rfl | h
        · exact fun d hd => fit _ List.mem_cons_self d (List.mem_cons_of_mem _ hd)
        · exact tail _ h
      · exact tail

theorem read_lt (a : Table α) (i : Nat) (h : read a i ≠ []) : i < a.size := by
  by_cases e : i < a.size
  · exact e
  · exact False.elim (h (by simp [read, Array.getElem?_eq_none (Nat.le_of_not_lt e)]))

/-- Only genuine, nonempty prefix groups need to be put on the worklist. -/
@[expose] def Ready (n : Nat) (todo : List (Rows α)) : Prop :=
  ∀ rs ∈ todo, rs ≠ [] ∧ Fits n rs

/-- A group can be identified by a complete key in a pending prefix. -/
@[expose] def Class (todo : List (Rows α)) (g : List α) : Prop :=
  ∃ rs ∈ todo, ∃ k, labels k rs = g ∧ g ≠ []

theorem labels_nil (k : List Nat) (rs : Rows α) (h : labels k rs ≠ []) :
    rs ≠ [] := by rintro rfl; exact h rfl

theorem classes (rs : Rows α) (todo : List (Rows α)) (g : List α) (ids : List Nat)
    (mem : ∀ i, i ∈ ids ↔ below i rs ≠ []) :
    Class (rs :: todo) g ↔ (labels [] rs = g ∧ g ≠ []) ∨
      Class (ids.map (fun i => below i rs) ++ todo) g := by
  constructor
  · rintro ⟨r, hr, k, h, ne⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · cases k with
      | nil => exact .inl ⟨h,ne⟩
      | cons j k =>
        rw [← below_labels] at h
        have hj := (mem j).mpr (labels_nil _ _ (h ▸ ne))
        exact .inr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩), k,h,ne⟩
    · exact .inr ⟨_, List.mem_append_right _ hr,k,h,ne⟩
  · rintro (⟨e,ne⟩ | ⟨r, hr, k, h, ne⟩)
    · exact ⟨_,List.mem_cons_self,[],e,ne⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
        exact ⟨_,List.mem_cons_self,i :: k,(below_labels i k rs).symm.trans h,ne⟩
      · exact ⟨_,List.mem_cons_of_mem _ hr,k,h,ne⟩

/-- Process each prefix exactly once. Suffixes share the original list
tails. The fuel bound counts all digits and row terminals. -/
@[expose] def walk : Nat → Table α → List (Rows α) → List (List α) × Nat
  | 0, _, _ => ([], 0)
  | _+1, _, [] => ([], 0)
  | f+1, a, rs :: todo =>
    let s := split a rs
    let d := drain s.used s.tab todo
    let r := walk f d.1 d.2.1
    (if s.done.isEmpty then r.1 else s.done :: r.1, s.count + d.2.2 + r.2 + 1)

theorem step_work (rs : Rows α) (todo : List (Rows α)) (ids : List Nat) (nd : ids.Nodup) :
    work (ids.map (fun i => below i rs) ++ todo) + rs.length ≤ work (rs :: todo) := by
  have e (xs ys : List (Rows α)) : work (xs ++ ys) = work xs + work ys := by simp [work]
  rw [e, work_cons]
  have := work_below rs ids nd
  omega

/-- Weight all rows by the original label. The weight can distinguish
indices, so conservation includes multiplicities as well as total size. -/
@[expose] def charge (f : α → Nat) (rs : Rows α) := (rs.map (fun e => f e.2)).sum

theorem charge_insert (f : α → Nat) (i : Nat) (k : List Nat) (v : α) (rs : Rows α)
    (ids : List Nat) (nd : ids.Nodup) :
    (ids.map (fun j => charge f (below j ((i :: k,v) :: rs)))).sum =
      (if i ∈ ids then f v else 0) + (ids.map (fun j => charge f (below j rs))).sum := by
  induction ids with
  | nil => simp
  | cons j js ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih nd', below]
    by_cases e : i = j
    · subst i
      simp [charge,ne,Nat.add_assoc]
    · simp [e,Nat.add_left_comm]

theorem charge_split (f : α → Nat) (rs : Rows α) (ids : List Nat) (nd : ids.Nodup)
    (covered : ∀ i, below i rs ≠ [] → i ∈ ids) :
    ((labels [] rs).map f).sum + (ids.map (fun j => charge f (below j rs))).sum =
      charge f rs := by
  induction rs with
  | nil =>
    induction ids with
    | nil => rfl
    | cons i is ih =>
      simpa [labels,below,charge] using ih (List.nodup_cons.mp nd).2 (by simp [below])
  | cons x xs ih =>
    rcases x with ⟨_ | ⟨i,k⟩,v⟩
    · have e := ih covered
      simp only [labels,ite_true,below,List.map_cons,List.sum_cons]
      rw [Nat.add_assoc,e]
      simp [charge]
    · have e := ih (fun j hj => covered j (by rw [below]; split <;> simp [hj]))
      have m := covered i (by simp [below])
      rw [charge_insert _ _ _ _ _ _ nd, ite_eq_left m]
      simp only [labels,List.cons_ne_nil,↓reduceIte]
      rw [Nat.add_left_comm,e]
      simp [charge]


theorem walk_full (fuel : Nat) (a : Table α) (todo : List (Rows α))
    (empty : EmptyTable a) (ready : Ready a.size todo) (bound : work todo ≤ fuel) :
    (walk fuel a todo).2 ≤ 3 * work todo ∧
      (∀ g, g ∈ (walk fuel a todo).1 ↔ Class todo g) ∧
      ∀ f : α → Nat, ((walk fuel a todo).1.flatten.map f).sum =
        (todo.map (charge f)).sum := by
  induction fuel generalizing a todo with
  | zero =>
    cases todo with
    | nil => simp [walk, Class]
    | cons rs todo =>
      have pos := List.length_pos_iff.mpr (ready _ List.mem_cons_self).1
      have le := work_below rs [] (by simp)
      rw [work_cons] at bound
      exfalso
      omega
  | succ fuel ih =>
    cases todo with
    | nil => simp [walk, Class]
    | cons rs todo =>
      obtain ⟨ne,fit⟩ := ready _ List.mem_cons_self
      have pos := List.length_pos_iff.mpr ne
      let s := split a rs
      let d := drain s.used s.tab todo
      obtain ⟨sz,done,count,nd,le,rd,mem⟩ := split_spec a rs empty fit
      have used : ∀ i ∈ s.used, i < s.tab.size := by
        intro i hi
        exact read_lt _ _ (by rw [show read s.tab i = _ from rd i]; exact (mem _).mp hi)
      obtain ⟨size,children,cost,reset⟩ := drain_spec s.used s.tab todo nd used
      have eq : d.2.1 = s.used.map (fun i => below i rs) ++ todo := by
        rw [show d.2.1 = _ from children]
        exact congrArg (· ++ todo) (List.map_congr_left fun i _ => rd i)
      have clear : EmptyTable d.1 := by
        intro i
        rw [show read d.1 i = _ from reset i]
        by_cases e : i ∈ s.used
        · simp [e]
        · have h : ¬below i rs ≠ [] := fun k => e ((mem i).mpr k)
          rw [ite_eq_right e, show read s.tab i = _ from rd i]
          cases he : below i rs
          · rfl
          · exact False.elim (h (by simp [he]))
      have ok : Ready d.1.size d.2.1 := by
        rw [eq, show d.1.size = a.size from size.trans sz]
        intro xs hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
          exact ⟨(mem _).mp hi, below_fit _ _ fit _⟩
        · exact ready _ (List.mem_cons_of_mem _ hx)
      have less : work d.2.1 + rs.length ≤ work (rs :: todo) := by
        rw [eq]
        exact step_work _ _ _ nd
      obtain ⟨recCost,recGroups,tot⟩ := ih d.1 d.2.1 clear ok (by omega)
      rw [walk]
      refine ⟨?_,?_,?_⟩
      · change s.count + d.2.2 + (walk fuel d.1 d.2.1).2 + 1 ≤ _
        rw [show s.count = _ from count, show d.2.2 = _ from cost]
        change s.used.length ≤ rs.length at le
        omega
      · intro g
        rw [classes rs todo g s.used mem, ← eq, ← recGroups]
        change g ∈ (if s.done.isEmpty then (walk fuel d.1 d.2.1).1 else
          s.done :: (walk fuel d.1 d.2.1).1) ↔ _
        rw [show s.done = _ from done]
        cases labels [] rs <;> cases g <;> simp [eq_comm]

      · intro f
        let gs := (walk fuel d.1 d.2.1).1
        have push : (if s.done.isEmpty then gs else s.done :: gs).flatten =
            s.done ++ gs.flatten := by
          cases s.done <;> simp
        change (((if s.done.isEmpty then gs else s.done :: gs).flatten).map f).sum = _
        rw [push, List.map_append, List.sum_append, show (gs.flatten.map f).sum = _ from tot f,
          eq, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons,
          ← Nat.add_assoc, show s.done = _ from done]
        exact congrArg (· + (todo.map (charge f)).sum)
          (charge_split f rs s.used nd fun i => (mem i).mpr)

theorem walk_spec (fuel : Nat) (a : Table α) (todo : List (Rows α))
    (empty : EmptyTable a) (ready : Ready a.size todo) (bound : work todo ≤ fuel) :
    (walk fuel a todo).2 ≤ 3 * work todo ∧
      ∀ g, g ∈ (walk fuel a todo).1 ↔ Class todo g := by
  obtain ⟨h,k,_⟩ := walk_full fuel a todo empty ready bound
  exact ⟨h,k⟩

/-- Compute required alphabet size and digit visits together. -/
@[expose] def extent : List Nat → Nat × Nat
  | [] => (0,0)
  | i :: is =>
    let r := extent is
    (max (i+1) r.1, r.2+1)

/-- Determine both the capacity and recursion budget directly from the input. -/
@[expose] def shape : Rows α → Nat × Nat
  | [] => (0,0)
  | (k,_) :: rs =>
    let t := extent k
    let r := shape rs
    (max t.1 r.1, t.2+1+r.2)

theorem extent_spec (k : List Nat) :
    (extent k).2 = k.length ∧ ∀ i ∈ k, i < (extent k).1 := by
  induction k with
  | nil => simp [extent]
  | cons i is ih =>
    refine ⟨congrArg Nat.succ ih.1, ?_⟩
    intro j hj
    simp only [extent]
    rcases List.mem_cons.mp hj with rfl | h
    · omega
    · have := ih.2 j h
      omega

theorem shape_spec (rs : Rows α) : (shape rs).2 = mass rs ∧ Fits (shape rs).1 rs := by
  induction rs with
  | nil => simp [shape, mass, Fits]
  | cons x rs ih =>
    rcases x with ⟨k,v⟩
    simp only [shape, (extent_spec k).1, ih.1, mass]
    refine ⟨True.intro, ?_⟩
    intro row h i hi
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.lt_of_lt_of_le ((extent_spec k).2 _ hi) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih.2 _ hr _ hi) (Nat.le_max_right _ _)

/-- Direct-address partition. Charge the size pass, array initialization
and all row, terminal, touched-slot and prefix visits. -/
@[expose] def partition : Rows α → List (List α) × Nat
  | [] => ([],0)
  | x :: rs =>
    let s := shape (x :: rs)
    let r := walk s.2 (Array.replicate s.1 []) [x :: rs]
    (r.1, s.2 + s.1 + r.2)

theorem partition_full (rs : Rows α) :
    (partition rs).2 ≤ (shape rs).1 + 4 * mass rs ∧
    (∀ g, g ∈ (partition rs).1 ↔ ∃ k, labels k rs = g ∧ g ≠ []) ∧
    ∀ f : α → Nat, ((partition rs).1.flatten.map f).sum = charge f rs := by
  cases rs with
  | nil => simp [partition, labels, charge]
  | cons x rs =>
    let t := x :: rs
    let a : Table α := Array.replicate (shape t).1 []
    have empty : EmptyTable a := by
      intro i
      simp [read, a, Array.getElem?_replicate]
      split <;> rfl
    have fit : Ready a.size [t] := by
      intro r h
      rw [List.mem_singleton.mp h]
      exact ⟨List.cons_ne_nil _ _, by simpa [a] using (shape_spec t).2⟩
    have w : work [t] = mass t := by simp [work]
    have e := (shape_spec t).1
    obtain ⟨cost, classes, tot⟩ := walk_full (shape t).2 a [t] empty fit (by omega)
    refine ⟨?_,fun g => ?_,?_⟩
    · change (shape t).2 + (shape t).1 + (walk (shape t).2 a [t]).2 ≤
        (shape t).1 + 4 * mass t
      omega
    · simpa [Class,partition,t,a] using classes g

    · intro f
      simpa [partition,t,a] using tot f

theorem partition_spec (rs : Rows α) :
    (partition rs).2 ≤ (shape rs).1 + 4 * mass rs ∧
    ∀ g, g ∈ (partition rs).1 ↔ ∃ k, labels k rs = g ∧ g ≠ [] := by
  obtain ⟨h,k,_⟩ := partition_full rs
  exact ⟨h,k⟩

theorem partition_charge (rs : Rows α) (f : α → Nat) :
    ((partition rs).1.flatten.map f).sum = charge f rs :=
  (partition_full rs).2.2 f

end Papers.higher_order_pattern_anti_unification.Sparse
