module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemma 6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Exact typed signature partition with direct de Bruijn words. -/
public import Papers.higher_order_pattern_anti_unification.Sparse
public import Papers.higher_order_pattern_anti_unification.Indexed

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Types follow two prefix-coded terms. The app token marks an absent type. -/
@[expose] def typeToken : Option Ty → KeyToken
  | none => .app
  | some a => .result a

/-- Serialize a typed joint signature. -/
@[expose] def Signature.tokens (k : Signature) :=
  k.left.tokensAcc (k.right.tokensAcc (k.types.map typeToken))

theorem tokens_inj (x y : Signature) (e : x.tokens = y.tokens) : x = y := by
  obtain ⟨l, e⟩ := Term.tokensAcc_injective _ _ _ _ e
  obtain ⟨r, e⟩ := Term.tokensAcc_injective _ _ _ _ e
  have inj : Function.Injective typeToken := by
    intro a b h
    cases a <;> cases b <;> simp [typeToken] at h ⊢ <;> assumption
  have t := (List.map_inj_right (f := typeToken) @inj).mp e
  cases x; cases y; cases l; cases r; cases t; rfl

/-- Bits 0 and 1, delimited by 2. Larger digits are reserved for indices. -/
@[expose] def block : List Bool → List Nat → List Nat
  | [], acc => 2 :: acc
  | false :: xs, acc => 0 :: block xs acc
  | true :: xs, acc => 1 :: block xs acc

theorem block_inj (xs ys : List Bool) (a b : List Nat) (h : block xs a = block ys b) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons y _ => cases y <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> cases h
    | cons y ys =>
      cases x <;> cases y <;> simp [block] at h ⊢ <;> exact ih _ h

/-- Each index is a single digit. Other tokens use exact typed bit encodings. -/
@[expose] def digits : List KeyToken → List Nat
  | [] => []
  | .bound i :: ts => (i+3) :: digits ts
  | t :: ts => 2 :: block (Indexed.key t) (digits ts)

theorem digits_inj (xs ys : List KeyToken) (h : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => cases y <;> cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> cases h
    | cons y ys =>
      have aux (a b : KeyToken) (e : block (Indexed.key a) (digits xs) =
          block (Indexed.key b) (digits ys)) : a :: xs = b :: ys := by
        obtain ⟨p,q⟩ := block_inj _ _ _ _ e
        rw [Indexed.key_inj _ _ p, ih _ q]
      cases x <;> cases y <;> first
        | exact aux _ _ (List.cons.inj h).2
        | cases h
        | simp [digits] at h; rw [h.1, ih _ h.2]

/-- Original row numbers remain available for binder position lookups. -/
@[expose] def numberRows (ks : List Signature) : Sparse.Rows Nat :=
  ks.zipIdx.map (fun e => (digits e.1.tokens, e.2))

/-- Third phase partition, operating on the keys from the indexed pass. -/
@[expose] def Batch.groups (b : Batch) := Sparse.partition (numberRows b.keys)

/-- Sum an indexed weight by looking each row up in its original position. -/
theorem indexed_charge (qs : List Hole) (start : Nat) (f : Nat → Nat) (w : Hole → Nat)
    (ok : ∀ i q, qs[i]? = some q → f (start + i) = w q) :
    Sparse.charge f (((qs.map Hole.signature).zipIdx start).map
      (fun e => (digits e.1.tokens,e.2))) = (qs.map w).sum := by
  induction qs generalizing start with
  | nil => rfl
  | cons q qs ih =>
    have next : ∀ i r, qs[i]? = some r → f (start+1+i) = w r := by
      intro i r hr
      rw [show start+1+i = start+(i+1) by omega]
      exact ok (i+1) r hr
    have head : f start = w q := ok 0 q rfl
    have tail := ih (start+1) next
    simp only [Sparse.charge, List.zipIdx_cons, List.map_cons, List.sum_cons, head] at tail ⊢
    rw [tail]

/-- Every row is linked with its actual multiplicity, even for duplicate
signatures. Weighting by row size bounds all representative payloads. -/
theorem groups_charge {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (f : Nat → Nat) (w : Hole → Nat)
    (ok : ∀ i q, (batch t s).holes[i]? = some q → f i = w q) :
    ((batch t s).groups.1.flatten.map f).sum = ((batch t s).holes.map w).sum := by
  rw [Batch.groups, Sparse.partition_charge, numberRows, (batch_spec ht hs).1]
  exact indexed_charge _ 0 f w fun i q h => by simpa using ok i q h

theorem labels_mem (rs : Sparse.Rows Nat) (k : List Nat) (i : Nat) :
    i ∈ Sparse.labels k rs ↔ (k,i) ∈ rs := by
  induction rs with
  | nil => simp [Sparse.labels]
  | cons x rs ih =>
    rcases x with ⟨u,v⟩
    by_cases e : u = k
    · simp [Sparse.labels, e, ih]
    · simp [Sparse.labels, e, Ne.symm e, ih]

theorem labels_rows (ks : List Signature) (k : List Nat) (i : Nat) :
    i ∈ Sparse.labels k (numberRows ks) ↔
      ∃ sig, ks[i]? = some sig ∧ digits sig.tokens = k := by
  rw [labels_mem, numberRows, List.mem_map]
  constructor
  · rintro ⟨⟨x,j⟩,h,e⟩
    obtain ⟨p,rfl⟩ := Prod.mk.inj e
    exact ⟨_, List.mem_zipIdx_iff_getElem?.mp h, p⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨(x,i),List.mem_zipIdx_iff_getElem?.mpr h,rfl⟩

theorem groups_exact (b : Batch) (g : List Nat) :
    g ∈ b.groups.1 ↔
      ∃ sig : Signature, Sparse.labels (digits sig.tokens) (numberRows b.keys) = g ∧ g ≠ [] := by
  rw [Batch.groups, (Sparse.partition_spec _).2]
  constructor
  · rintro ⟨k,e,ne⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil g ne
    rw [← e,labels_rows] at hi
    obtain ⟨x,_,h⟩ := hi
    exact ⟨x,by rw [h, e],ne⟩
  · rintro ⟨sig,e,ne⟩
    exact ⟨_,e,ne⟩

theorem exact_class (ks : List Signature) (x : Signature) (i : Nat) :
    i ∈ Sparse.labels (digits x.tokens) (numberRows ks) ↔ ks[i]? = some x := by
  rw [labels_rows]
  constructor
  · rintro ⟨y,h,e⟩
    rw [h,tokens_inj _ _ (digits_inj _ _ e)]
  · exact fun e => ⟨_,e,rfl⟩

theorem covered (b : Batch) (i : Nat) (x : Signature) (hi : b.keys[i]? = some x) :
    ∃ g ∈ b.groups.1, i ∈ g := by
  have m := (exact_class _ _ _).mpr hi
  exact ⟨_, (groups_exact _ _).mpr ⟨x,rfl,List.ne_nil_of_mem m⟩, m⟩

/-- Every row of the original compact run lies in a class. -/
theorem groups_cover {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (i : Nat) (q : Hole) (hi : (batch t s).holes[i]? = some q) :
    ∃ g ∈ (batch t s).groups.1, i ∈ g := by
  apply covered _ _ q.signature
  rw [(batch_spec ht hs).1, List.getElem?_map, hi]
  rfl

/-- The actual partition contains together exactly the pairs with a
joint typed binder map. The empty case cannot produce a spurious group. -/
theorem groups_iff {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (g : List Nat) (hg : g ∈ (batch t s).groups.1) (i j : Nat) (m : i ∈ g)
    (q r : Hole) (hi : (batch t s).holes[i]? = some q) (hj : (batch t s).holes[j]? = some r) :
    j ∈ g ↔ ∃ ρ, Corresponds q r ρ := by
  obtain ⟨x,rfl,_⟩ := (groups_exact _ _).mp hg
  rw [exact_class] at m
  rw [exact_class, ← batch_iff ht hs i j q r hi hj, m, eq_comm]

/-- Additional digits actually emitted for non-index token payloads,
including both delimiters after accounting for the token itself. -/
@[expose] def payload : List KeyToken → Nat
  | [] => 0
  | .bound _ :: ts => payload ts
  | t :: ts => (Indexed.key t).length + 1 + payload ts

theorem block_length (xs : List Bool) (a : List Nat) :
    (block xs a).length = xs.length+1+a.length := by
  induction xs with
  | nil => simp [block, Nat.add_comm]
  | cons b xs ih => cases b <;> simp only [block, List.length_cons, ih] <;> omega

theorem digits_length (ts : List KeyToken) :
    (digits ts).length = ts.length + payload ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [digits, block_length, List.length_cons, ih, payload] <;> omega

theorem block_extent (xs : List Bool) (a : List Nat) (n : Nat)
    (h : (Sparse.extent a).1 ≤ n+3) : (Sparse.extent (block xs a)).1 ≤ n+3 := by
  induction xs with
  | nil => simp only [block, Sparse.extent]; omega
  | cons b xs ih => cases b <;> simp only [block, Sparse.extent] <;> omega

theorem digits_extent (ts : List KeyToken) (n : Nat)
    (h : ∀ i, KeyToken.bound i ∈ ts → i < n) :
    (Sparse.extent (digits ts)).1 ≤ n+3 := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have step (k : KeyToken) :
        (Sparse.extent (2 :: block (Indexed.key k) (digits xs))).1 ≤ n+3 := by
      have := block_extent (Indexed.key k) _ _ b
      rw [Sparse.extent]
      simp only
      omega
    cases x with
    | bound i =>
      have lt := h i List.mem_cons_self
      simp only [digits, Sparse.extent]
      omega
    | _ => exact step _

theorem renamed_bound (t : Term) (ρ : BinderMap) (n : Nat) (lim : ∀ i, ρ i ≤ n) :
    (t.renameBound ρ).nodeSize = t.nodeSize ∧
      ∀ j, KeyToken.bound j ∈ (t.renameBound ρ).tokens → j < n + t.nodeSize := by
  induction t generalizing ρ n with
  | free v | const v => simp [Term.renameBound, Term.tokens, Term.tokensAcc]
  | bound i =>
    simp only [Term.renameBound, Term.tokens, Term.tokensAcc, List.mem_singleton,
      KeyToken.bound.injEq, Term.nodeSize]
    exact ⟨True.intro,fun j e => e.symm ▸ Nat.lt_succ_of_le (lim i)⟩
  | lam a t ih =>
    have next : ∀ i, ρ.lift i ≤ n+1 := by
      intro i
      cases i with
      | zero => exact Nat.zero_le _
      | succ i => exact Nat.succ_le_succ (lim i)
    obtain ⟨eq,bd⟩ := ih _ _ next
    refine ⟨by rw [Term.renameBound, Term.nodeSize, eq, Term.nodeSize], ?_⟩
    intro j hj
    simp [Term.renameBound, Term.tokens, Term.tokensAcc] at hj
    have := bd j hj
    rw [Term.nodeSize]
    omega
  | app f x ih jh =>
    obtain ⟨ef,bf⟩ := ih _ _ lim
    obtain ⟨ex,bx⟩ := jh _ _ lim
    refine ⟨by rw [Term.renameBound, Term.nodeSize, ef, ex, Term.nodeSize], ?_⟩
    intro j hj
    rw [Term.renameBound, Term.tokens, Term.tokensAcc, Term.tokensAcc_append] at hj
    rw [Term.nodeSize]
    rcases List.mem_append.mp ((List.mem_cons.mp hj).resolve_left (by intro h; cases h)) with h | h
    · have := bf j h
      omega
    · have := bx j h
      omega

theorem first_le (xs : List Nat) (i : Nat) : first xs i ≤ xs.length := by
  unfold first
  induction xs with
  | nil => exact Nat.zero_le _
  | cons j xs ih =>
    rw [List.findIdx_cons, List.length_cons]
    split <;> omega

theorem signature_budget (q : Hole) :
    q.signature.tokens.length + 1 ≤ 3*q.size ∧
    (Sparse.extent (digits q.signature.tokens)).1 ≤ 2*q.size + 3 := by
  have slim : q.support.length ≤ q.size := by
    rw [Hole.support, List.length_append]
    exact Nat.add_le_add (support_length _) (support_length _)
  have lim : ∀ i, first q.support i ≤ q.support.length := first_le _
  obtain ⟨el,bl⟩ := renamed_bound q.left _ _ lim
  obtain ⟨er,br⟩ := renamed_bound q.right _ _ lim
  constructor
  · have a := (q.left.renameBound (first q.support)).appCount_lt_size
    have b := (q.right.renameBound (first q.support)).appCount_lt_size
    simp only [Signature.tokens, Hole.signature, Term.tokensAcc_append, List.length_append,
      List.length_map, Term.tokens_length]
    unfold Hole.size at *
    omega
  · apply digits_extent
    intro i hi
    simp only [Signature.tokens, Hole.signature, Term.tokensAcc_append, List.mem_append] at hi
    unfold Hole.size at *
    rcases hi with hl | hr | ht
    · have := bl i hl
      omega
    · have := br i hr
      omega
    · obtain ⟨x,_,e⟩ := List.mem_map.mp ht
      cases x <;> cases e

/-- Total variable representation overhead of all non-index tokens. -/
@[expose] def volume (ks : List Signature) : Nat :=
  (ks.map (fun k => payload k.tokens)).sum

theorem rows_budget (qs : List Hole) (offset : Nat) :
    let ks := qs.map Hole.signature
    let rs := (ks.zipIdx offset).map (fun e => (digits e.1.tokens, e.2))
    (Sparse.shape rs).1 ≤ 2*(qs.map Hole.size).sum + 3 ∧
    Sparse.mass rs ≤ 3*(qs.map Hole.size).sum + volume ks := by
  induction qs generalizing offset with
  | nil => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons q qs ih =>
    have ⟨h, k⟩ := signature_budget q
    have ⟨a,b⟩ := ih (offset+1)
    simp only [List.map_cons, List.zipIdx_cons, Sparse.shape, Sparse.mass, digits_length,
      List.sum_cons, volume] at *
    constructor <;> omega

/-- Counted visits of compact compilation, support, signatures and
direct-address partition. Payload costs for symbols and types stay explicit.
This theorem excludes call synthesis and machine costs of serialization. -/
theorem batch_partition_cost {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    b.visits + b.groups.2 ≤ 70 * (t.nodeSize + s.nodeSize) + 4 * volume b.keys + 3 := by
  obtain ⟨keys, v⟩ := batch_spec ht hs
  have w := (compile_inputs ht hs).2.1
  rw [← batch_holes] at w
  have p := (Sparse.partition_spec (numberRows (batch t s).keys)).1
  have budget :
      (Sparse.shape (numberRows (batch t s).keys)).1 ≤
        2*((batch t s).holes.map Hole.size).sum + 3 ∧
      Sparse.mass (numberRows (batch t s).keys) ≤
        3*((batch t s).holes.map Hole.size).sum + volume (batch t s).keys := by
    rw [keys]
    exact rows_budget _ 0
  simp only [Batch.groups]
  omega

theorem solves_aligned {final : State} (hw : final.wellFormed) (scope : final.scoped)
    (cl : final.storeClashes) (sat : final.mergeSaturated)
    {q r : Hole} {p u : Term} (hq : Solves final q p) (hr : Solves final r u)
    (same : q.signature = r.signature) : p.renameBound (q.align r) = u := by
  obtain ⟨_,b,l⟩ := hq
  obtain ⟨_,c,k⟩ := hr
  obtain ⟨map,eq,_⟩ := align_correct q r same
  have h := (l.normal hw).1.renamePartial r.ctx (q.align r)
    (fun i hi => map.typed i (List.mem_append_left _ hi))
  rw [eq] at h
  have ty := Option.some.inj (h.hasType.symm.trans (k.normal hw).1.hasType)
  have e := Ty.base.inj ty
  subst c
  exact align_output q r same final hw scope cl sat _ p u l k

/-- For the run on the supplied inputs, the reference calls consumed by
the compact frame in each computed group are related by the actual alignment.
All store, scope, typing and saturation premises follow from the inputs. -/
theorem groups_reference {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    ∃ (X : Symbol) (p : Term) (pairs : List (Hole × Term)),
      antiUnifyReference (initialAUP X a t s) = some p ∧
      b.holes = pairs.map Prod.fst ∧ b.frame.plug (pairs.map Prod.snd) = some (p,[]) ∧
      ∀ g ∈ b.groups.1, ∀ i ∈ g, ∀ j ∈ g, ∀ x y,
        pairs[i]? = some x → pairs[j]? = some y →
        x.2.renameBound (x.1.align y.1) = y.2 := by
  obtain ⟨_,_,X,final,p,_,ref,hw,scope,cl,sat,_,pairs,sol,pend,plug⟩ := compile_inputs ht hs
  have holes : (batch t s).holes = pairs.map Prod.fst := by
    rw [batch_holes,pend,List.append_nil]
  refine ⟨X,p,pairs,ref,holes,?_,?_⟩
  · have run := plug []
    rw [List.append_nil] at run
    exact run
  · intro g hg i hi j hj x y hx hy
    obtain ⟨key,rfl,_⟩ := (groups_exact _ _).mp hg
    rw [exact_class, (batch_spec ht hs).1,holes,List.getElem?_map,List.getElem?_map,hx] at hi
    rw [exact_class, (batch_spec ht hs).1,holes,List.getElem?_map,List.getElem?_map,hy] at hj
    exact solves_aligned hw scope cl sat (sol x (List.mem_of_getElem? hx))
      (sol y (List.mem_of_getElem? hy)) (Option.some.inj (hi.trans hj.symm))

end Papers.higher_order_pattern_anti_unification.Compact
