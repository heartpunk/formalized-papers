module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Lemmas 5–6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Thread one binder stack through emission. Partition the actual emitted rows. -/
public import Papers.higher_order_pattern_anti_unification.WordKey

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- Linear-use state for the pass over the retained labels. -/
structure Flow where
  /-- Current stack of type pointers. -/
  env : Array Nat
  /-- Unconsumed typed signatures in frame order. -/
  todo : List Signature
  /-- Completed word sequences, most recent first. -/
  out : List (List Nat)
  /-- Constructor, stack and emission visits. -/
  count : Nat

/-- Walk in lockstep, consuming one typed signature for each hole. -/
@[expose] def pour : Frame → Mask → Flow → Flow
  | .hole q,.hole l r,⟨env,k :: ks,acc,n⟩ =>
    let u := row q k l r env
    ⟨env,ks,u.1 :: acc,n+u.2+1⟩
  | .lam _ p,.lam i u,st =>
    let z := pour p u { st with env := st.env.push i }
    { z with env := z.env.pop, count := z.count+3 }
  | .app f x,.app u v,st =>
    let z := pour x v (pour f u st)
    { z with count := z.count+1 }
  | _,_,st => { st with count := st.count+1 }

theorem pour_spec (xs : List KeyToken) (f : Frame) (Γ : Context) (paths : Paths Γ f)
    (env : Array Nat) (eq : env.toList.reverse = Γ.map (fun a => code xs (.lam a)))
    (tail : List Signature) (out : List (List Nat)) (n : Nat) :
    let ks := (f.pending []).map Hole.signature
    ∃ m ≤ n + 3*f.cells + 5*f.residual,
      pour f (mask xs f) ⟨env,ks ++ tail,out,n⟩ =
        ⟨env,tail,(ks.map (key xs)).reverse ++ out,m⟩ := by
  induction f generalizing Γ env tail out n with
  | atom h =>
    exact ⟨n+1,by simp only [Frame.cells,Frame.residual]; omega,rfl⟩
  | hole q =>
    rw [Paths] at paths
    subst Γ
    obtain ⟨h,c⟩ := row_spec xs q env eq
    simp only [Frame.pending,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      mask,pour,h,List.reverse_cons,List.reverse_nil,Frame.cells,Frame.residual]
    exact ⟨_,by omega,rfl⟩
  | lam a t ih =>
    have next : (env.push (code xs (.lam a))).toList.reverse =
        (a :: Γ).map (fun b => code xs (.lam b)) := by simp [eq]
    rw [Paths] at paths
    obtain ⟨m,le,he⟩ := ih _ paths _ next tail out n
    simp only [Frame.pending,mask,pour,he,Array.pop_push,Frame.cells,Frame.residual]
    exact ⟨m+3,by omega,rfl⟩
  | app f x ih jh =>
    rw [Paths] at paths
    obtain ⟨m,le,he⟩ := ih _ paths.1 _ eq ((x.pending []).map Hole.signature ++ tail) out n
    obtain ⟨k,lt,hk⟩ := jh _ paths.2 _ eq tail
      ((((f.pending []).map Hole.signature).map (key xs)).reverse ++ out) m
    have e : (Frame.app f x).pending [] = f.pending [] ++ x.pending [] :=
      f.pending_append _
    simp only [e,mask,pour,List.map_append,List.append_assoc,he,hk,List.reverse_append,
      Frame.cells,Frame.residual]
    exact ⟨k+1,by omega,rfl⟩

theorem frame_digit (xs : List KeyToken) (f : Frame) (Γ : Context) (paths : Paths Γ f)
    (typesBound : ∀ a ∈ Γ, code xs (.lam a) < xs.length)
    (ok : (mask xs f).FitsAt xs.length) (q : Hole) (mem : q ∈ f.pending [])
    (d : Nat) (hd : d ∈ key xs q.signature) : d ≤ 4*xs.length + 8*q.size := by
  induction f generalizing Γ with
  | atom h => cases mem
  | hole r =>
    rw [Paths] at paths
    subst Γ
    have e : q = r := List.mem_singleton.mp mem
    subst r
    exact key_digit xs q ok.1 ok.2 typesBound d hd
  | lam a f ih =>
    rw [Paths] at paths
    apply ih _ paths _ ok.2 mem
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ok.1
    · exact typesBound b h
  | app f x ih jh =>
    rw [Paths] at paths
    rw [Frame.pending,Frame.pending_append] at mem
    exact (List.mem_append.mp mem).elim (ih _ paths.1 typesBound ok.1)
      (jh _ paths.2 typesBound ok.2)

/-- Number the emitted words in original order. -/
@[expose] def rows (ws : List (List Nat)) := ws.zipIdx

/-- Unzip the frame and normalize the order once before partitioning. -/
@[expose] def issue (b : Batch) (m : Mask) : Sparse.Rows Nat × Nat :=
  let r := pour b.frame m ⟨#[],b.keys,[],0⟩
  let us := rows r.out.reverse
  (us,r.count + 3*us.length)

theorem issue_namespace (xs : List KeyToken) {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    let u := issue b (mask xs b.frame)
    u.1 = rows (b.keys.map (key xs)) ∧ u.2 ≤ 32*(t.nodeSize + s.nodeSize) := by
  let b := batch t s
  have ep : b.frame = (compile t s).1 := rfl
  have ok : Paths [] b.frame := visit_paths _ _ _ _
  have ks : (b.frame.pending []).map Hole.signature = b.keys := by
    rw [ep,← batch_holes]; exact (batch_spec ht hs).1.symm
  obtain ⟨m,le,he⟩ := pour_spec xs b.frame [] ok #[] rfl [] [] 0
  rw [ks,List.append_nil,List.append_nil] at he
  obtain ⟨c,w,_⟩ := compile_inputs ht hs
  have cells : b.frame.cells ≤ (compile t s).2 :=
    Nat.le_trans (visit_cells _ _ _ _) (Nat.le_add_left _ _)
  have payload : b.frame.residual ≤ t.nodeSize + s.nodeSize := by
    simpa [Frame.pending_size,ep] using w
  have len : b.keys.length ≤ t.nodeSize + s.nodeSize := by
    rw [← ks,List.length_map,ep]
    exact Nat.le_trans (holes_length _) w
  change (issue b (mask xs b.frame)).1 = rows (b.keys.map (key xs)) ∧
    (issue b (mask xs b.frame)).2 ≤ 32*(t.nodeSize + s.nodeSize)
  simp only [issue,he,List.reverse_reverse,rows,List.length_zipIdx,List.length_map]
  exact ⟨True.intro,by omega⟩

theorem issue_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    let xs := vocabulary t s
    let u := issue b (mask xs b.frame)
    u.1 = rows (b.keys.map (key xs)) ∧ u.2 ≤ 32*(t.nodeSize + s.nodeSize) :=
  issue_namespace (vocabulary t s) ht hs

theorem extent_limit (ds : List Nat) (n : Nat) (h : ∀ d ∈ ds, d ≤ n) :
    (Sparse.extent ds).1 ≤ n+1 := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    have a := h d List.mem_cons_self
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [Sparse.extent]
    omega

theorem rows_limit (xs : List KeyToken) (qs : List Hole)
    (ok : ∀ q ∈ qs, ∀ d ∈ key xs q.signature, d ≤ 4*xs.length + 8*q.size) (start : Nat) :
    let rs := (((qs.map Hole.signature).map (key xs)).zipIdx start)
    (Sparse.shape rs).1 ≤ 4*xs.length + 8*(qs.map Hole.size).sum + 1 ∧
      Sparse.mass rs ≤ 3*(qs.map Hole.size).sum := by
  induction qs generalizing start with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨u,v⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h)) (start+1)
    have d := extent_limit _ _ (ok q List.mem_cons_self)
    have l : (key xs q.signature).length + 1 ≤ 3*q.size := by
      rw [key,List.length_map]
      exact (signature_budget q).1
    simp only [List.map_cons,List.zipIdx_cons,List.sum_cons,Sparse.shape,Sparse.mass]
    constructor <;> omega

theorem partition_namespace (xs : List KeyToken) {a : Ty} {t s : Term}
    (ht : LongNormal [] t a)
    (hs : LongNormal [] s a) (covers : Covers xs t s) :
    let b := batch t s
    let rs := rows (b.keys.map (key xs))
    (Sparse.partition rs).2 ≤ 20*(t.nodeSize+s.nodeSize) + 4*xs.length + 1 := by
  let b := batch t s
  obtain ⟨eq,fit⟩ := prepare_namespace xs t s covers
  rw [eq] at fit
  have paths : Paths [] b.frame := visit_paths _ _ _ _
  have ok : ∀ q ∈ b.holes, ∀ d ∈ key xs q.signature, d ≤ 4*xs.length + 8*q.size := by
    intro q h d hd
    rw [show b.holes = _ from batch_holes t s] at h
    exact frame_digit xs b.frame [] paths (by simp) fit q h d hd
  obtain ⟨extent,mass⟩ := rows_limit xs b.holes ok 0
  have size : (b.holes.map Hole.size).sum ≤ t.nodeSize+s.nodeSize := by
    rw [show b.holes = _ from batch_holes t s]
    exact (compile_inputs ht hs).2.1
  change (Sparse.partition (rows (b.keys.map (key xs)))).2 ≤ _
  rw [show b.keys = _ from (batch_spec ht hs).1,rows]
  apply Nat.le_trans (Sparse.partition_spec _).1
  simp only [b] at extent mass size
  omega

theorem partition_bound {a : Ty} {t s : Term} (ht : LongNormal [] t a)
    (hs : LongNormal [] s a) :
    let b := batch t s
    let xs := vocabulary t s
    let rs := rows (b.keys.map (key xs))
    (Sparse.partition rs).2 ≤ 24*(t.nodeSize+s.nodeSize) + 1 := by
  have h := partition_namespace _ ht hs (canonical_covers _ _)
  have l := vocabulary_size t s
  dsimp only
  omega

theorem labels_eq (xs : List KeyToken) (ks : List Signature) (u : Signature) (start : Nat) :
    Sparse.labels (key xs u) ((ks.map (key xs)).zipIdx start) =
      Sparse.labels (digits u.tokens)
        ((ks.zipIdx start).map (fun e => (digits e.1.tokens,e.2))) := by
  induction ks generalizing start with
  | nil => rfl
  | cons v ks ih =>
    have e : key xs v = key xs u ↔ digits v.tokens = digits u.tokens := by
      constructor
      · intro h; rw [key_inj xs _ _ h]
      · intro h; rw [tokens_inj _ _ (digits_inj _ _ h)]
    simp only [List.map_cons,List.zipIdx_cons,Sparse.labels,ih,e]

theorem charge_eq (xs : List KeyToken) (ks : List Signature) (f : Nat → Nat) (start : Nat) :
    Sparse.charge f ((ks.map (key xs)).zipIdx start) =
      Sparse.charge f ((ks.zipIdx start).map (fun e => (digits e.1.tokens,e.2))) := by
  induction ks generalizing start with
  | nil => rfl
  | cons v ks ih =>
    have h := ih (start+1)
    simp only [Sparse.charge,List.map_cons,List.zipIdx_cons,List.sum_cons] at h ⊢
    rw [h]

/-- New grouping, in possibly different class order but with the same
first representative and the same ordered members of every class. -/
@[expose] def groups (xs : List KeyToken) (b : Batch) :=
  (Sparse.partition (rows (b.keys.map (key xs)))).1

theorem groups_eq (xs : List KeyToken) (b : Batch) (g : List Nat) :
    g ∈ groups xs b ↔ g ∈ b.groups.1 := by
  rw [groups,(Sparse.partition_spec _).2,groups_exact]
  constructor
  · rintro ⟨k,e,ne⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil g ne
    rw [← e,labels_mem,rows,List.mem_zipIdx_iff_getElem?,List.getElem?_map] at hi
    cases h : b.keys[i]? with
    | none => simp [h] at hi
    | some v =>
      rw [h,Option.map_some] at hi
      rw [← show key xs v = k from Option.some.inj hi,rows,labels_eq] at e
      exact ⟨v,e,ne⟩
  · rintro ⟨v,e,ne⟩
    exact ⟨key xs v,(labels_eq xs b.keys v 0).trans e,ne⟩

theorem groups_cost {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (xs : List KeyToken) :
    let b := batch t s
    ((groups xs b).flatten.map (slotWork b.holes)).sum ≤ 12*(b.holes.map Hole.size).sum := by
  have h := groups_budget ht hs
  simp only [Batch.groups,Sparse.partition_charge,numberRows] at h
  simp only [groups,Sparse.partition_charge,rows,charge_eq]
  exact h

end Papers.higher_order_pattern_anti_unification.Compact.Words
