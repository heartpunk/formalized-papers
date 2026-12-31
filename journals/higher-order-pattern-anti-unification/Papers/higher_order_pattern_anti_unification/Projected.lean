module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Local argument projection and explicit calls, before fresh strings and η expansion. -/
public import Papers.higher_order_pattern_anti_unification.WordSolve

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- A call with actual member-local indices and type pointers. -/
structure Call where
  /-- Class symbol in a disjoint namespace. -/
  id : Nat
  /-- Curried type of the class head. -/
  ty : Ty
  /-- Local binder positions and their types, in call order. -/
  args : List (Nat × Ty)

/-- Render a call without consulting the input terms or a representative. -/
@[expose] def Call.render (a : Call) (limit : Nat) : Term :=
  (Term.free ⟨freshName (limit+1+a.id),a.ty⟩).apps
    (a.args.map fun p => etaExpand p.2 (.bound p.1))

/-- Follow each occurrence pointer once and construct the curried head type. -/
@[expose] def project (refs : Array Nat) (result : String) :
    List (Nat × Ty) → Ty × List (Nat × Ty) × Nat
  | [] => (.base result,[],1)
  | (i,a) :: ps =>
    let r := project refs result ps
    (.arr a r.1,(refs[i]?.getD 0,a) :: r.2.1,r.2.2+1)

theorem project_spec (refs : Array Nat) (result : String) (ps : List (Nat × Ty)) :
    let r := project refs result ps
    r.1 = ps.foldr (fun p t => Ty.arr p.2 t) (.base result) ∧
      r.2.1.map (fun p => etaExpand p.2 (.bound p.1)) = actuals refs ps ∧
      r.2.2 = ps.length+1 := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨t,a,c⟩ := ih
    cases p
    simp only [project,List.foldr_cons,List.map_cons,List.length_cons,t,a,c]
    exact ⟨True.intro,rfl,True.intro⟩

/-- Charge collection of the local stream and allocation of its lookup array. -/
@[expose] def localize (q : Hole) (c : Template) : Call × Nat :=
  let occ := q.indices
  let refs := occ.1.toArray
  let p := project refs c.result c.params
  (⟨c.id,p.1,p.2.1⟩,occ.2+refs.size+p.2.2+1)

theorem localize_spec (q : Hole) (c : Template) (bound : c.params.length ≤ q.size) :
    let r := localize q c
    (∀ limit, r.1.render limit = c.call limit q) ∧ r.2 ≤ 4*q.size+2 := by
  obtain ⟨ty,args,cost⟩ := project_spec q.indices.1.toArray c.result c.params
  constructor
  · intro limit
    simp only [localize,Call.render,ty,args,Template.call,Template.symbol]
  · have := q.indices_spec.2
    have := q.indices_length
    simp only [localize,List.size_toArray,cost]
    omega

theorem member_bound (b : Batch) (j : Nat) (c : Template) (h : Link b j c)
    (r : Hole) (hr : b.holes[j]? = some r) : c.params.length ≤ r.size := by
  obtain ⟨q,u,_,hu,e,p,_⟩ := h
  have eu := Option.some.inj (hu.symm.trans hr)
  subst u
  have sub : restrictTo q.ctx.length q.support ⊆ q.support :=
    fun {_} m => ((restrictTo_mem _ _ _).mp m).2
  have len : q.support.length = r.support.length := by
    have eq := congrArg (fun k => k.types.length) e
    simpa [Hole.signature] using eq
  rw [p,specs,List.length_map]
  apply Nat.le_trans (symbol_subset_length (live_nodup q) sub)
  rw [len,show r.support = _ from r.indices_spec.1.symm]
  exact r.indices_length

/-- Project in slot order, producing all local argument vectors before rendering. -/
@[expose] def localizeAll : List Hole → List (Option Template) → Option (List Call) × Nat
  | [],[] => (some [],1)
  | q :: qs,some c :: cs =>
    let r := localizeAll qs cs
    let u := localize q c
    (r.1.map (u.1 :: ·),r.2+u.2+1)
  | _,_ => (none,1)

theorem localizeAll_spec (qs : List Hole) (cs : List (Option Template))
    (sz : cs.length = qs.length)
    (ok : ∀ (j : Nat) (q : Hole), qs[j]? = some q →
      ∃ c : Template, cs[j]? = some (some c) ∧ c.params.length ≤ q.size) :
    ∃ us, (localizeAll qs cs).1 = some us ∧
      (∀ limit, expand limit qs cs = some (us.map (fun u => u.render limit))) ∧
      (localizeAll qs cs).2 ≤ 7*(qs.map Hole.size).sum+1 := by
  induction qs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨[],rfl,fun _ => rfl,Nat.le_refl _⟩
    | cons => simp at sz
  | cons q qs ih =>
    obtain ⟨c,hc,le⟩ := ok 0 q rfl
    cases cs with
    | nil => cases hc
    | cons x cs =>
      have ex : x = some c := Option.some.inj hc
      subst x
      obtain ⟨us,eu,hu,co⟩ := ih cs (Nat.succ.inj sz)
        (fun i r h => ok (i+1) r h)
      obtain ⟨e,k⟩ := localize_spec q c le
      refine ⟨(localize q c).1 :: us,?_,?_,?_⟩
      · rw [localizeAll,eu]; rfl
      · intro limit
        rw [expand,hu,List.map_cons,e]
        rfl
      · have pos : 0 < q.size := Nat.add_pos_left q.left.nodeSize_pos _
        simp only [localizeAll,List.map_cons,List.sum_cons]
        omega

/-- Explicit tree with local calls. It contains no pending equations or templates. -/
inductive Tree where
  | call (a : Call)
  | atom (h : Term)
  | lam (a : Ty) (p : Tree)
  | app (f x : Tree)

/-- Materialize the explicit result, performing fresh renaming and η expansion only. -/
@[expose] def Tree.render (limit : Nat) : Tree → Term
  | .call c => c.render limit
  | .atom t => t
  | .lam a p => .lam a (p.render limit)
  | .app f x => .app (f.render limit) (x.render limit)

/-- Replace every hole with its fully projected call, charging every frame cell. -/
@[expose] def assemble : Frame → List Call → Option (Tree × List Call) × Nat
  | .hole _,[] => (none,1)
  | .hole _,c :: cs => (some (.call c,cs),1)
  | .atom t,cs => (some (.atom t,cs),1)
  | .lam a p,cs =>
    let r := assemble p cs
    (r.1.map (fun e => (.lam a e.1,e.2)),r.2+1)
  | .app f x,cs =>
    let r := assemble f cs
    match r.1 with
    | none => (none,r.2+1)
    | some (p,rest) =>
      let z := assemble x rest
      (z.1.map (fun e => (.app p e.1,e.2)),r.2+z.2+1)

theorem assemble_spec (f : Frame) (cs : List Call) (limit : Nat)
    (p : Term) (tail : List Term)
    (h : f.plug (cs.map (fun c => c.render limit)) = some (p,tail)) :
    ∃ u rest, assemble f cs = (some (u,rest),f.cells) ∧ u.render limit = p ∧
      rest.map (fun c => c.render limit) = tail := by
  induction f generalizing cs p tail with
  | atom t =>
    cases h
    exact ⟨.atom t,cs,rfl,rfl,rfl⟩
  | hole q =>
    cases cs with
    | nil => cases h
    | cons c cs =>
      cases h
      exact ⟨.call c,cs,rfl,rfl,rfl⟩
  | lam a t ih =>
    rw [Frame.plug] at h
    cases e : t.plug (cs.map (fun c => c.render limit)) with
    | none => rw [e] at h; cases h
    | some z =>
      obtain ⟨q,vs⟩ := z
      rw [e] at h
      cases h
      obtain ⟨u,rest,eq,rfl,w⟩ := ih _ _ _ e
      exact ⟨.lam a u,rest,by rw [assemble,eq];rfl,rfl,w⟩
  | app f x ih jh =>
    rw [Frame.plug] at h
    cases e : f.plug (cs.map (fun c => c.render limit)) with
    | none => rw [e] at h; cases h
    | some z =>
      obtain ⟨q,vs⟩ := z
      rw [e] at h
      obtain ⟨u,rs,eq,rfl,rfl⟩ := ih _ _ _ e
      change (do
        let (v,z) ← x.plug (rs.map (fun c => c.render limit))
        some (Term.app (u.render limit) v,z)) = some (p,tail) at h
      cases k : x.plug (rs.map (fun c => c.render limit)) with
      | none => rw [k] at h; cases h
      | some z =>
        obtain ⟨d,vs⟩ := z
        rw [k] at h
        cases h
        obtain ⟨v,rest,ev,rfl,w⟩ := jh _ _ _ k
        exact ⟨.app u v,rest,by simp only [assemble,eq,ev];rfl,rfl,w⟩

/-- Force all argument projections and assemble a tree without retaining source rows. -/
@[expose] def finish (v : Solution) : Option Tree × Nat :=
  let r := localizeAll v.rows v.slots.toList
  let cost := v.slots.size + r.2
  match r.1 with
  | none => (none,cost+1)
  | some cs =>
    let z := assemble v.frame cs
    (match z.1 with
      | some (tree,[]) => some tree
      | _ => none, cost+z.2+1)

theorem finish_spec {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (v : Solution) (ev : solve t s = some v) (limit : Nat) (p : Term)
    (decoded : v.decode limit = some p) :
    ∃ tree, (finish v).1 = some tree ∧ tree.render limit = p ∧
      (finish v).2 ≤ 16*(t.nodeSize+s.nodeSize)+2 := by
  obtain ⟨slots,run,sz,ok⟩ := templates_spec ht hs
  dsimp only [solve] at ev
  rw [run] at ev
  cases ev
  let b := batch t s
  have valid : ∀ (j : Nat) (q : Hole), b.holes[j]? = some q →
      ∃ c : Template, slots.toList[j]? = some (some c) ∧ c.params.length ≤ q.size := by
    intro j q h
    obtain ⟨c,hc,lk⟩ := ok j (List.getElem?_eq_some_iff.mp h).1
    exact ⟨c,by simpa using hc,member_bound b _ _ lk q h⟩
  obtain ⟨cs,ec,expandEq,cost⟩ := localizeAll_spec b.holes slots.toList
    (by rw [Array.length_toList,sz]) valid
  change (Solution.mk b.frame b.holes slots).decode limit = some p at decoded
  simp only [Solution.decode,expandEq] at decoded
  change (do
    let (u,[]) ← b.frame.plug (cs.map (fun c => c.render limit)) | none
    return u) = some p at decoded
  have plug : b.frame.plug (cs.map (fun c => c.render limit)) = some (p,[]) := by
    cases e : b.frame.plug (cs.map (fun c => c.render limit)) with
    | none => rw [e] at decoded; cases decoded
    | some z =>
      obtain ⟨u,tail⟩ := z
      rw [e] at decoded
      cases tail <;> cases decoded
      rfl
  obtain ⟨tree,rest,h,r,w⟩ := assemble_spec _ _ _ _ _ plug
  cases rest with
  | cons => cases w
  | nil =>
    have cells : b.frame.cells ≤ (compile t s).2 :=
      Nat.le_trans (visit_cells _ _ _ _) (Nat.le_add_left _ _)
    obtain ⟨comp,sum,_⟩ := compile_inputs ht hs
    have size : (b.holes.map Hole.size).sum ≤ t.nodeSize+s.nodeSize := by
      rw [show b.holes = _ from batch_holes _ _]
      exact sum
    have len : slots.size ≤ (b.holes.map Hole.size).sum :=
      Nat.le_trans (Nat.le_of_eq sz) (holes_length _)
    change ∃ tree, (finish ⟨b.frame,b.holes,slots⟩).1 = some tree ∧
      tree.render limit = p ∧ (finish ⟨b.frame,b.holes,slots⟩).2 ≤ _
    simp only [finish,ec,h]
    exact ⟨tree,rfl,r,by omega⟩

/-- Run all the way to an explicit tree of local calls. -/
@[expose] def compute (x y : Ref) : Option Tree × Nat :=
  let r := run x y
  match r.1 with
  | none => (none,r.2+1)
  | some v =>
    let z := finish v
    (z.1,r.2+z.2+1)

theorem compute_least (xs : List KeyToken) {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) (cover : Covers xs t s) :
    let r := compute (ref xs t) (ref xs s)
    r.2 ≤ 144*(t.nodeSize+s.nodeSize)+4*xs.length+7 ∧
    ∃ tree, r.1 = some tree ∧
      let p := tree.render (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences))
      Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨eq,cost⟩ := run_namespace xs ht hs cover
  obtain ⟨v,p,ev,d,least⟩ := solve_least ht hs
  obtain ⟨tree,e,r,h⟩ := finish_spec ht hs v ev _ _ d
  simp only [compute,eq,ev]
  exact ⟨by omega,tree,e,by rw [r]; exact least⟩

end Papers.higher_order_pattern_anti_unification.Compact.Words
