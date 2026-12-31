module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Account for building the shared calls, with η expansion deferred. -/
public import Papers.higher_order_pattern_anti_unification.Linked

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- Follow one codomain link per consumed argument. Domain types remain shared. -/
@[expose] def codomain : Ty → String × Nat
  | .base b => (b,1)
  | .arr _ a =>
    let r := codomain a
    (r.1,r.2+1)

theorem codomain_fold (as : List Ty) (b : String) :
    codomain (as.foldr Ty.arr (.base b)) = (b,as.length+1) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.foldr_cons,codomain,ih]; rfl

/-- Read a canonical head's result without inspecting the argument subtrees. -/
@[expose] def scanHead (ts : Array (Option Ty)) : Term → String × Nat
  | .app f _ =>
    let r := scanHead ts f
    (r.1,r.2+1)
  | .bound i => codomain (typeAt ts i)
  | .const v | .free v => codomain v.ty
  | .lam _ _ => ("",1)

theorem scanHead_apps (ts : Array (Option Ty)) (h : Term) (xs : List Term) :
    scanHead ts (h.apps xs) = ((scanHead ts h).1,(scanHead ts h).2 + xs.length) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    change scanHead ts ((h.app x).apps xs) = _
    rw [ih,scanHead,List.length_cons]
    exact Prod.ext rfl (by simp only; omega)

theorem scanHead_spec (q : Hole) (b : String) (hn : LongNormal q.ctx q.left (.base b)) :
    let r := scanHead q.signature.types.toArray q.signature.left
    r.1 = resultBase q.signature.types.toArray q.signature.left.head ∧
      r.2 ≤ 2*q.left.nodeSize := by
  have base {Γ : Context} {t : Term} (n : LongNormal Γ t (.base b)) : Neutral Γ t (.base b) := by
    cases n with
    | base h => exact h
  have neutral := base hn
  obtain ⟨h,args,e,ha,_⟩ := neutral.spine
  let xs := args.map Prod.fst
  have atom (u : Term) (d : Ty) (hd : HeadAtom q.ctx u d) (eq : q.left.head = u) :
      scanHead q.signature.types.toArray (u.renameBound (first q.support)) = codomain d := by
    cases hd with
    | free _ | const _ => rfl
    | bound i a look =>
      have mem : i ∈ q.support := List.mem_append_left _ (q.left.head_bound_mem i eq)
      rw [Term.renameBound,scanHead,typeAt_first _ _ mem,look]
      rfl
  have head : q.left.head = h := by rw [e,Term.head_apps,ha.head_eq]
  have left : q.signature.left = (h.apps xs).renameBound (first q.support) :=
    congrArg (fun t => t.renameBound (first q.support)) e
  have width (ys : List Term) : ys.length ≤ (ys.map Term.nodeSize).sum := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      have := y.nodeSize_pos
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have size : q.left.nodeSize = h.nodeSize + (xs.map Term.nodeSize).sum := by
    rw [e,Term.nodeSize_apps]
  have hv := h.nodeSize_pos
  have w := width xs
  have len : xs.length = args.length := List.length_map _
  dsimp only
  rw [resultBase_spec q b hn]
  simp only [left,Term.renameBound_apps,scanHead_apps,atom h _ ha head,
    codomain_fold,List.length_map]
  exact ⟨True.intro,by omega⟩

/-- Recover the coordinate and type for each retained parameter in one pass. -/
@[expose] def parameters (a : Array Nat) (ts : Array (Option Ty)) :
    List Nat → List (Nat × Ty) × Nat
  | [] => ([],0)
  | i :: is =>
    let j := a[i]?.getD 0
    let r := parameters a ts is
    ((j,typeAt ts j) :: r.1,r.2+1)

theorem parameters_spec (a : Array Nat) (ts : Array (Option Ty)) (is : List Nat) :
    parameters a ts is =
      (is.map (fun i => let j := a[i]?.getD 0; (j,typeAt ts j)),is.length) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [parameters,ih]; rfl

/-- Construct a typed class descriptor and count occurrence visits, rank
writes, type cache allocation, result scans and parameter lookups. -/
@[expose] def buildCall (id : Nat) (q : Hole) (k : Signature) (args : List Nat)
    (a : Array Nat) : (Template × Array Nat) × Nat :=
  let occ := q.indices
  let ranks := positions a 0 occ.1
  let ts := k.types.toArray
  let ps := parameters ranks.1 ts args
  let hd := scanHead ts k.left
  ((⟨id,hd.1,ps.1⟩,ranks.1),occ.2 + ranks.2 + ts.size + ps.2 + hd.2 + 1)

theorem buildCall_spec (id : Nat) (q : Hole) (a : Array Nat) (b : String)
    (hn : LongNormal q.ctx q.left (.base b)) :
    let args := restrictTo q.ctx.length q.support
    let r := buildCall id q q.signature args a
    r.1 = create id q q.signature args a ∧ r.2 ≤ 7*q.size + 1 := by
  let args := restrictTo q.ctx.length q.support
  have sub : args ⊆ q.support := fun {_} h => ((restrictTo_mem _ _ _).mp h).2
  have len := symbol_subset_length (live_nodup q) sub
  obtain ⟨hd,scan⟩ := scanHead_spec q b hn
  have idx := q.indices_spec.2
  have pos := (positions_spec a 0 q.indices.1).2
  have count := q.indices_length
  have support : q.support.length ≤ q.size := by
    rw [show q.support = _ from q.indices_spec.1.symm]
    exact count
  have tl : q.signature.types.length = q.support.length := List.length_map _
  have left : q.left.nodeSize ≤ q.size := Nat.le_add_right _ _
  simp only [buildCall,create,parameters_spec,hd,List.size_toArray,tl,pos]
  exact ⟨True.intro,by omega⟩

/-- Link calls in group order, counting each actual slot update. -/
@[expose] def install (c : Template) : List Nat → Slots → Slots × Nat
  | [], a => (a,0)
  | i :: is, a =>
    let r := install c is (a.modify i (fun _ => some c))
    (r.1,r.2+1)

theorem install_spec (c : Template) (is : List Nat) (a : Slots) :
    install c is a = (attach c is a,is.length) := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => rw [install,ih]; rfl

/-- Count representative reads and links alongside the actual slot construction.
A missing input returns failure, as in assign. -/
@[expose] def connect (qs : Array Hole) (ks : Array Signature) (args : Buckets) :
    List (List Nat) → Array Nat → Slots → Option Slots × Nat
  | [], _, out => (some out,1)
  | [] :: _, _, _ => (none,1)
  | (i :: is) :: gs, scratch, out =>
    match qs[i]?,ks[i]?,args[i]? with
    | some q,some k,some xs =>
      let c := buildCall i q k xs scratch
      let a := install c.1.1 (i :: is) out
      let r := connect qs ks args gs c.1.2 a.1
      (r.1,c.2 + a.2 + r.2 + 3)
    | _,_,_ => (none,3)

/-- Per-slot budget, looked up by original row number. -/
@[expose] def slotWork (qs : List Hole) (i : Nat) :=
  ((qs[i]?).map fun q => 7*q.size + 5).getD 0

theorem weight_length (is : List Nat) (f : Nat → Nat) (every : ∀ j ∈ is, 1 ≤ f j) :
    is.length ≤ (is.map f).sum := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons j js step =>
    have h := every _ List.mem_cons_self
    have tail := step (fun k hk => every k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem connect_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (gs : List (List Nat)) (sub : ∀ g ∈ gs, g ∈ (batch t s).groups.1)
    (scratch : Array Nat) (out : Slots) :
    let b := batch t s
    let r := connect b.holes.toArray b.keys.toArray b.arguments gs scratch out
    r.1 = assign b.holes.toArray b.keys.toArray b.arguments gs scratch out ∧
      r.2 ≤ (gs.flatten.map (slotWork b.holes)).sum + 1 := by
  induction gs generalizing scratch out with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons g gs ih =>
    have hg := sub _ List.mem_cons_self
    cases g with
    | nil => exact ⟨rfl,Nat.le_add_left _ _⟩
    | cons i is =>
      obtain ⟨q,hq⟩ := group_hole ht hs _ hg i List.mem_cons_self
      obtain ⟨_,b,hl,_⟩ := hole_info ht hs _ (List.mem_of_getElem? hq)
      let args := restrictTo q.ctx.length q.support
      let c := buildCall i q q.signature args scratch
      obtain ⟨eq,cost⟩ := buildCall_spec i q scratch b hl
      have rest := ih (fun _ h => sub _ (List.mem_cons_of_mem _ h)) c.1.2
        (attach c.1.1 (i :: is) out)
      have low : is.length ≤ (is.map (slotWork (batch t s).holes)).sum := by
        have every : ∀ j ∈ is, 1 ≤ slotWork (batch t s).holes j := by
          intro j hj
          obtain ⟨p,hp⟩ := group_hole ht hs _ hg j (List.mem_cons_of_mem _ hj)
          simp only [slotWork,hp,Option.map_some,Option.getD_some]
          omega
        exact weight_length _ _ every
      have look : (batch t s).keys[i]? = some q.signature := by
        rw [(batch_spec ht hs).1,List.getElem?_map,hq]
        rfl
      have work : slotWork (batch t s).holes i = 7*q.size+5 := by
        rw [slotWork,hq]
        rfl
      have ceq : c.1 = create i q q.signature args scratch := eq
      have wc : c.2 ≤ 7*q.size+1 := cost
      simp only [connect,assign,fetch,List.getElem?_toArray,hq,look,batch_arguments ht hs i q hq,
        install_spec,List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        work,List.length_cons]
      constructor
      · refine rest.1.trans ?_
        rw [ceq]
        rfl
      · have := rest.2
        simp only [c,args,Hole.support] at this wc ⊢
        omega

/-- Size the scratch table in one traversal of the actual external occurrences. -/
@[expose] def reserve : List Hole → Nat × Nat
  | [] => (0,1)
  | q :: qs =>
    let occ := q.indices
    let d := Sparse.extent occ.1
    let r := reserve qs
    (max d.1 r.1,occ.2 + d.2 + 1 + r.2)

theorem reserve_spec (qs : List Hole) (n : Nat)
    (valid : ∀ q ∈ qs, ∀ i ∈ q.indices.1, i < n) :
    (reserve qs).1 = measureWidth qs ∧ (reserve qs).1 ≤ n ∧
      (reserve qs).2 ≤ 4*(qs.map Hole.size).sum + 1 := by
  induction qs with
  | nil => exact ⟨rfl,Nat.zero_le _,Nat.le_refl _⟩
  | cons q qs ih =>
    have extent (xs : List Nat) (h : ∀ i ∈ xs, i < n) : (Sparse.extent xs).1 ≤ n := by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons i is step =>
        have := step (fun j hj => h j (List.mem_cons_of_mem _ hj))
        have hi := h i List.mem_cons_self
        simp only [Sparse.extent]
        omega
    have b := extent _ (valid q List.mem_cons_self)
    obtain ⟨eq,w,c⟩ := ih fun r hr => valid r (List.mem_cons_of_mem _ hr)
    have pos : 0 < q.size := Nat.add_pos_left q.left.nodeSize_pos _
    have := q.indices_spec.2
    have len := q.indices_length
    simp only [reserve,measureWidth,(Sparse.extent_spec q.indices.1).1,List.map_cons,
      List.sum_cons]
    exact ⟨by rw [eq],by omega,by omega⟩

/-- Include the slot and scratch allocations and the two row arrays. -/
@[expose] def link (b : Batch) (gs : List (List Nat)) : Option Slots × Nat :=
  let w := reserve b.holes
  let qs := b.holes.toArray
  let ks := b.keys.toArray
  let r := connect qs ks b.arguments gs (Array.replicate w.1 0) (Array.replicate qs.size none)
  (r.1,w.2 + w.1 + qs.size + ks.size + qs.size + r.2)

theorem link_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (gs : List (List Nat)) (sub : ∀ g ∈ gs, g ∈ (batch t s).groups.1)
    (budget : (gs.flatten.map (slotWork (batch t s).holes)).sum ≤
      12*((batch t s).holes.map Hole.size).sum) :
    let b := batch t s
    let r := link b gs
    r.1 = assign b.holes.toArray b.keys.toArray b.arguments gs
        (Array.replicate (measureWidth b.holes) 0) (Array.replicate b.holes.length none) ∧
      r.2 ≤ 20*(t.nodeSize + s.nodeSize) + 2 := by
  let b := batch t s
  have valid : ∀ q ∈ b.holes, ∀ i ∈ q.indices.1, i < t.nodeSize := by
    intro q h i hi
    obtain ⟨le,lt⟩ := prepare_valid ht hs q ((batch_holes _ _) ▸ h)
    exact Nat.lt_of_lt_of_le (lt i hi) le
  obtain ⟨width,w,c⟩ := reserve_spec b.holes t.nodeSize valid
  obtain ⟨run,cost⟩ := connect_spec ht hs gs sub (Array.replicate (reserve b.holes).1 0)
    (Array.replicate b.holes.length none)
  have rows := holes_length b.holes
  have size := (compile_inputs ht hs).2.1
  rw [← batch_holes] at size
  have len : b.keys.length = b.holes.length := by
    rw [show b.keys = _ from (batch_spec ht hs).1]
    exact List.length_map _
  simp only [link,List.size_toArray]
  constructor
  · exact run.trans (by rw [width])
  · simp only [b] at rows len w c cost
    omega

theorem slot_budget (qs : List Hole) :
    (qs.map (fun q => 7*q.size + 5)).sum ≤ 12*(qs.map Hole.size).sum := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    have pos : 0 < q.size := Nat.add_pos_left q.left.nodeSize_pos _
    simp only [List.map_cons,List.sum_cons]
    omega

theorem groups_budget {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    (b.groups.1.flatten.map (slotWork b.holes)).sum ≤ 12*(b.holes.map Hole.size).sum := by
  dsimp only
  rw [groups_charge ht hs _ (fun q => 7*q.size + 5)]
  · exact slot_budget _
  · intro i q h
    rw [slotWork,h]
    rfl

/-- The link stage consumes the actual classes in the sparse partition.
This includes all allocations of indexed row arrays and result slots. -/
theorem link_templates {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    let b := batch t s
    let r := link b b.groups.1
    r.1 = b.templates ∧ r.2 ≤ 20*(t.nodeSize + s.nodeSize) + 2 :=
  link_spec ht hs _ (fun _ h => h) (groups_budget ht hs)

end Papers.higher_order_pattern_anti_unification.Compact
