module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3.
A decomposition witness for the actual Dec/Abs/Sol derivation followed by
Mer, using bound coordinates at each node.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.BoundCalls

public section

namespace Papers.higher_order_pattern_anti_unification

mutual
  /-- A proof tree of an AUP's decomposition, with leaves interpreted
  through one actual saturated store. Its output is the normal open body
  in the reversed binder-type context of that AUP. -/
  inductive DecompTree (mid final : State) : AUP → Term → Prop where
    | stored (q r : AUP) (f : Symbol → Symbol) :
        q ∈ mid.store → r ∈ final.store →
        PermutingMatcher r.args q.args [(r.left,q.left),(r.right,q.right)] f →
        DecompTree mid final q (abstractAll q.args (r.call.renameFree f))
    | dec (q : AUP) (cs : List AUP) (head : Term) (ts ss : List Term)
        (ps : List Term) (b : String) :
        q.result = .base b → RigidHead q.args head →
        q.left = head.apps ts → q.right = head.apps ss →
        DecChildren q ts ss cs → DecompTreeList mid final cs ps →
        DecompTree mid final q ((abstractAll q.args head).apps ps)
    | abs (q : AUP) (a b : Ty) (t s : Term) (v X : Symbol) (p : Term) :
        q.result = .arr a b → q.left = .lam a t → q.right = .lam a s →
        v.ty = a → v ∉ q.variables →
        (absChild q v X b t s).wellFormed → DecompTree mid final (absChild q v X b t s) p →
        DecompTree mid final q (.lam a p)
    | sol (q : AUP) (Y : Symbol) (p : Term) (b : String) :
        q.result = .base b → clash q → (solChild q Y).wellFormed →
          DecompTree mid final (solChild q Y) p →
        DecompTree mid final q
          (p.renameBound (BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args))))
  /-- A vector of aligned child decomposition trees. -/
  inductive DecompTreeList (mid final : State) : List AUP → List Term → Prop where
    | nil : DecompTreeList mid final [] []
    | cons {q : AUP} {p : Term} {qs : List AUP} {ps : List Term} :
        DecompTree mid final q p → DecompTreeList mid final qs ps →
        DecompTreeList mid final (q :: qs) (p :: ps)
end

/-- A proved tree together with the normality and actual accumulated
substitution correspondence needed at the next parent node. -/
structure TreeImage (mid final : State) (q : AUP) (p : Term) : Prop where
  tree : DecompTree mid final q p
  normal : LongNormal (binderTypes q.args) p q.result
  image : Conv [] q.generalizer.ty (final.subst.apply q.generalizer) (bindLams q.args p)

/-- Child witnesses for the Dec proof, carrying both their tree and the
conversion of their actual call in the parent's binder coordinates. -/
inductive DecTreeImages (mid final : State) (vs : List Symbol) (σ : Substitution) :
    List AUP → List Term → Prop where
  | nil : DecTreeImages mid final vs σ [] []
  | cons {q : AUP} {p : Term} {qs : List AUP} {ps : List Term} :
      DecompTree mid final q p →
      LongNormal (binderTypes vs) p q.result →
      Conv (binderTypes vs) q.result ((abstractAll vs q.call).substFree σ) p →
      DecTreeImages mid final vs σ qs ps →
      DecTreeImages mid final vs σ (q :: qs) (p :: ps)

theorem DecTreeImages.trees {mid final : State} {vs : List Symbol} {σ : Substitution}
    {qs : List AUP} {ps : List Term} (h : DecTreeImages mid final vs σ qs ps) :
    DecompTreeList mid final qs ps := by
  induction h with
  | nil => exact .nil
  | cons tree _ _ _ ih => exact .cons tree ih

theorem DecTreeImages.spine {mid final : State} {vs : List Symbol} {σ : Substitution}
    {qs : List AUP} {ps : List Term} (h : DecTreeImages mid final vs σ qs ps)
    (f g : Term) (b : Ty)
    (hn : Neutral (binderTypes vs) g ((qs.map AUP.result).foldr Ty.arr b))
    (hc : Conv (binderTypes vs) ((qs.map AUP.result).foldr Ty.arr b) f g) :
    Neutral (binderTypes vs) (g.apps ps) b ∧
      Conv (binderTypes vs) b (f.apps (qs.map fun q => (abstractAll vs q.call).substFree σ))
        (g.apps ps) := by
  induction h generalizing f g with
  | nil => exact ⟨hn,hc⟩
  | cons _ hp cv _ ih =>
    exact ih _ _ (.app hn hp) ((hc.appLeft cv.typed.1).trans (cv.appRight hc.typed.2))

/-- If a child has the same binder vector as its parent, its normal call
instance is literally the child's normal body, not a renamed variant. -/
theorem abstractedCall_instance_full (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.args) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (p : Term)
    (hp : LongNormal (binderTypes q.args) p q.result)
    (cv : Conv [] q.generalizer.ty (σ q.generalizer) (bindLams q.args p)) :
    Conv (binderTypes q.args) q.result ((abstractAll q.args q.call).substFree σ) p := by
  have hc := (abstractedCall_instance q.args q fresh (fun _ h => h) qw σ hσ p hp cv).2
  have e := hp.renameBound_agree (BinderMap.bindArgs id (q.args.map (binderIndex q.args))) id
    (BinderMap.bindArgs_full_identity q.args qw.2.1)
  rw [Term.renameBound_id] at e
  rw [e] at hc
  exact hc

theorem chooseDecTreeImages (mid final : State) (vs : List Symbol) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (cs : List AUP)
    (same : ∀ q ∈ cs, q.args = vs)
    (hw : ∀ q ∈ cs, q.wellFormed) (fresh : ∀ q ∈ cs, q.generalizer ∉ q.args)
    (image : ∀ q ∈ cs, ∃ p, TreeImage mid final q p ∧ σ q.generalizer =
      final.subst.apply q.generalizer) :
    ∃ ps, DecTreeImages mid final vs σ cs ps := by
  induction cs with
  | nil => exact ⟨[],.nil⟩
  | cons q cs ih =>
    have hm : q ∈ q :: cs := List.mem_cons_self
    obtain ⟨p,hp,he⟩ := image q hm
    have cv := hp.image
    rw [← he] at cv
    have hc := abstractedCall_instance_full q (hw q hm) (fresh q hm) σ hσ p hp.normal cv
    have hn := hp.normal
    rw [same q hm] at hn hc
    obtain ⟨ps,ht⟩ := ih
      (fun q hm => same q (List.mem_cons_of_mem _ hm))
      (fun q hm => hw q (List.mem_cons_of_mem _ hm))
      (fun q hm => fresh q (List.mem_cons_of_mem _ hm))
      (fun q hm => image q (List.mem_cons_of_mem _ hm))
    exact ⟨p :: ps,.cons hp.tree hn hc ht⟩


private theorem store_no_arg (st : State) (hw : st.wellFormed) {q r : AUP}
    (hq : q ∈ st.store) (hr : r ∈ st.store) : q.generalizer ∉ r.args := by
  intro hm
  exact hw.2.2.1 q (List.mem_append_right _ hq) r (List.mem_append_right _ hr)
    (List.mem_append_left _ (List.mem_append_left _ hm))

theorem merge_leaf_tree {mid final : State} {n : Nat}
    (h : StepsWith mergePhase mid n final) (hw : mid.wellFormed) (hs : mid.scoped)
    (hf : mid.activeFixed) (q : AUP) (hq : q ∈ mid.store) :
    ∃ p, TreeImage mid final q p := by
  obtain ⟨r,hr,f,hm,hcv⟩ := merge_image_exists h hw hs hf q hq
  have hr' := h.merge_store_subset r hr
  have qw := hw.1 q (List.mem_append_right _ hq)
  have rw := hw.1 r (List.mem_append_right _ hr')
  let p := abstractAll q.args (r.call.renameFree f)
  have hc : r.mergeImage q f = bindLams q.args p := close_bindLams _ _
  have hp := mer_image_pattern r q f rw qw hm (store_no_arg mid hw hr' hq)
  rw [← r.mergeImage_eq q f hm (store_no_arg mid hw hr' hr'),hc,qw.1] at hp
  have hn := LongNormal.bindLams_inv q.args hp.1
  refine ⟨p,.mk (.stored q r f hq hr hm) ?_ ?_⟩
  · simpa using hn
  · simpa only [hc] using hcv

private theorem selected_image (st next final : State) (q : AUP) (rhs : Term)
    (hq : st.subst.apply q.generalizer = .free q.generalizer)
    (eq : next.subst = st.subst.comp [(q.generalizer,rhs)])
    (τ : FiniteSubstitution) (fac : final.subst.apply = next.subst.apply.comp τ.apply) :
    final.subst.apply q.generalizer = rhs.substFree τ.apply := by
  rw [fac,eq,FiniteSubstitution.comp_apply]
  change ((st.subst.apply q.generalizer).substFree (FiniteSubstitution.apply [(q.generalizer,
    rhs)])).substFree τ.apply = _
  rw [hq]
  simp [Term.substFree,FiniteSubstitution.apply]

private theorem active_image_factor (next final : State) (q : AUP)
    (hq : next.subst.apply q.generalizer = .free q.generalizer)
    (τ : FiniteSubstitution) (fac : final.subst.apply = next.subst.apply.comp τ.apply) :
    τ.apply q.generalizer = final.subst.apply q.generalizer := by
  rw [fac,Substitution.comp,hq]
  rfl

private theorem abstractedRigid_fixed (q : AUP) (head : Term) (hr : RigidHead q.args head)
    (σ : Substitution) : (abstractAll q.args head).substFree σ = abstractAll q.args head := by
  cases head with
  | const c => rw [abstractAll_const]; rfl
  | free v => rw [abstractAll_free_bound q.args v hr]; rfl
  | bound _ | lam _ _ | app _ _ => exact False.elim hr

private theorem lift_parent_conversion (vs : List Symbol) (raw p : Term) (a : Ty)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (cv : Conv (binderTypes vs) a ((abstractAll vs raw).substFree σ) p) :
    Conv [] (arrowVector vs a) ((close vs raw).substFree σ) (bindLams vs p) := by
  rw [close_bindLams,bindLams_substFree vs _ σ hσ]
  apply Conv.bindLams
  simpa using cv

/-- A selected Dec node is reconstructed from the actual composed call
images of its children, in their common bound coordinate system. -/
theorem dec_tree_image (mid final : State) (q : AUP) (cs : List AUP)
    (head : Term) (ts ss : List Term) (b : String) (qw : q.wellFormed)
    (ty : q.result = .base b) (rigid : RigidHead q.args head)
    (l : q.left = head.apps ts) (r : q.right = head.apps ss) (child : DecChildren q ts ss cs)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close q.args (head.apps (cs.map AUP.call))).substFree σ)
    (images : ∀ c ∈ cs, ∃ p, TreeImage mid final c p ∧
      σ c.generalizer = final.subst.apply c.generalizer)
    (fresh : ∀ c ∈ cs, c.generalizer ∉ c.args) :
    ∃ p, TreeImage mid final q p := by
  obtain ⟨ps,hps⟩ := chooseDecTreeImages mid final q.args σ
    hσ cs child.args child.typed fresh images
  have hty := dec_body_typed q cs head ts ss qw l child
  rw [ty] at hty
  have ha : (cs.map AUP.call).map (Term.typeOf []) = (cs.map AUP.result).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact c.call_typed (child.typed c hc).1
  have htHead := apps_head_type [] head _ _ (.base b) ha hty
  have hn := (rigid_abstractedHead q.args head rigid _ htHead).1
  have hc : Conv (binderTypes q.args) ((cs.map AUP.result).foldr Ty.arr (.base b))
      ((abstractAll q.args head).substFree σ) (abstractAll q.args head) := by
    rw [abstractedRigid_fixed q head rigid σ]
    exact .refl hn.hasType
  obtain ⟨normal,cv⟩ := hps.spine _ _ (.base b) hn hc
  let p := (abstractAll q.args head).apps ps
  have body : Conv (binderTypes q.args) (.base b)
      ((abstractAll q.args (head.apps (cs.map AUP.call))).substFree σ) p := by
    rw [abstractAll_apps,Term.substFree_apps,List.map_map,List.map_map]
    exact cv
  have cv' := lift_parent_conversion q.args (head.apps (cs.map AUP.call)) p (.base b) σ hσ body
  have hn' : LongNormal (binderTypes q.args) p q.result := by rw [ty]; exact .base normal
  refine ⟨p,.mk (.dec q cs head ts ss ps b ty rigid l r child hps.trees) hn' ?_⟩
  rw [selected,qw.1]
  change Conv [] (arrowVector q.args q.result) _ _
  rw [ty]
  exact cv'


/-- Reconstruct the Abs node using the normalized child body under its
one additional binder. -/
theorem abs_tree_image (mid final : State) (q : AUP) (a b : Ty) (t s : Term)
    (v X : Symbol) (p : Term) (qw : q.wellFormed)
    (ty : q.result = .arr a b) (l : q.left = .lam a t) (r : q.right = .lam a s)
    (vty : v.ty = a) (vfresh : v ∉ q.variables)
    (childW : (absChild q v X b t s).wellFormed) (fresh : X ∉ q.args ++ [v])
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close (q.args ++ [v]) (absChild q v X b t s).call).substFree σ)
    (im : TreeImage mid final (absChild q v X b t s) p)
    (he : σ X = final.subst.apply X) :
    TreeImage mid final q (.lam a p) := by
  let c := absChild q v X b t s
  have childNorm := im.normal
  have childImage := im.image
  change Conv [] X.ty (final.subst.apply X) (bindLams c.args p) at childImage
  rw [← he] at childImage
  have hc := abstractedCall_instance_full c childW fresh σ hσ p childNorm childImage
  have cv := lift_parent_conversion c.args c.call p b σ hσ hc
  have e : binderTypes c.args = v.ty :: binderTypes q.args := by
    simp [c,absChild,binderTypes,List.map_append,List.reverse_append]
  rw [e,vty] at childNorm
  refine ⟨.abs q a b t s v X p ty l r vty vfresh childW im.tree,?_,?_⟩
  · rw [ty]
    exact .lam childNorm
  · rw [selected,qw.1]
    change Conv [] (arrowVector q.args q.result) _ _
    rw [ty]
    change Conv [] (arrowVector q.args (.arr a b)) _ _
    change Conv [] (arrowVector (q.args ++ [v]) b)
      ((close (q.args ++ [v]) c.call).substFree σ)
      (bindLams (q.args ++ [v]) p) at cv
    rw [arrowVector_append,bindLams_append] at cv
    simpa [arrowVector,bindLams,vty] using cv

/-- Reconstruct the Sol node by embedding the trimmed child's bound body
back into the parent's complete argument vector. -/
theorem sol_tree_image (mid final : State) (q : AUP) (Y : Symbol) (b : String)
    (p : Term) (qw : q.wellFormed) (ty : q.result = .base b) (cl : clash q)
    (childW : (solChild q Y).wellFormed) (fresh : Y ∉ q.args)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close q.args (solChild q Y).call).substFree σ)
    (im : TreeImage mid final (solChild q Y) p)
    (he : σ Y = final.subst.apply Y) :
    TreeImage mid final q
      (p.renameBound (BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args)))) := by
  let c := solChild q Y
  have childImage := im.image
  change Conv [] Y.ty (final.subst.apply Y) (bindLams c.args p) at childImage
  rw [← he] at childImage
  have sub : ∀ v ∈ c.args, v ∈ q.args := fun _ hv => (List.mem_filter.mp hv).1
  obtain ⟨hn,hc⟩ := abstractedCall_instance q.args c fresh sub childW σ hσ p im.normal childImage
  have cv := lift_parent_conversion q.args c.call _ q.result σ hσ hc
  refine ⟨.sol q Y p b ty cl childW im.tree,hn,?_⟩
  rw [selected,qw.1]
  exact cv


private theorem active_no_arg (st : State) (hw : st.wellFormed) (q : AUP)
    (hq : q ∈ st.problems) : q.generalizer ∉ q.args := by
  intro hm
  exact hw.2.2.1 q hq q hq (List.mem_append_left _ (List.mem_append_left _ hm))

private theorem fresh_no_variables {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) : v ∉ q.variables := by
  intro hm
  apply h.2 v hv
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ hm⟩)

/-- Extract a proof tree for every current AUP from an actual
decomposition-only derivation followed by an actual merge-only
derivation. Each tree's body is normal, and closing it is equivalent
to the original AUP generalizer's actual final accumulated image. -/
theorem decomposition_tree_images {st mid final : State} {m n : Nat}
    (hd : StepsWith decompositionPhase st m mid) (hm : StepsWith mergePhase mid n final)
    (empty : mid.pending = []) (hw : st.wellFormed) (hs : st.scoped) (hf : st.activeFixed) :
    ∀ q ∈ st.problems, ∃ p, TreeImage mid final q p := by
  induction hd with
  | refl st =>
    intro q hq
    have hr : q ∈ st.store := by simpa [State.problems,empty] using hq
    exact merge_leaf_tree hm hw hs hf q hr
  | @cons st next mid m step phase tailSteps ih =>
    have nw := step.preservesWellFormed
    have ns := step.preservesScoped hs
    have nf := step.preservesActiveFixed hf
    have all := ih hm empty nw ns nf
    obtain ⟨τ,ht,fac⟩ := (tailSteps.steps.append hm.steps).subst_factor
    intro u hu
    cases step with
    | dec q rest cs head ts ss b wf perm ty rigid l r child fr =>
      by_cases e : u = q
      · subst u
        have sel := selected_image st _ final q (close q.args (head.apps (cs.map AUP.call)))
          (hf q hu) rfl τ fac
        have image : ∀ c ∈ cs, ∃ p, TreeImage mid final c p ∧
            τ.apply c.generalizer = final.subst.apply c.generalizer := by
          intro c hc
          have hc' : c ∈ (cs ++ rest) ++ st.store :=
            List.mem_append_left _ (List.mem_append_left _ hc)
          obtain ⟨p,hp⟩ := all c hc'
          exact ⟨p,hp,active_image_factor _ final c (nf c hc') τ fac⟩
        exact dec_tree_image mid final q cs head ts ss b (wf.1 q hu)
          ty rigid l r child τ.apply ht sel image
          (fun c hc => active_no_arg _ nw c (List.mem_append_left _ (List.mem_append_left _ hc)))
      · have hu' : u ∈ (cs ++ rest) ++ st.store := by
          rcases List.mem_append.mp hu with hup | hus
          · rcases List.mem_cons.mp (perm.mem_iff.mp hup) with eq | hr
            · exact False.elim (e eq)
            · exact List.mem_append_left _ (List.mem_append_right _ hr)
          · exact List.mem_append_right _ hus
        exact all u hu'
    | abs q rest a b t s v X wf perm ty l r vty fr xty =>
      by_cases e : u = q
      · subst u
        let c := absChild q v X b t s
        have sel := selected_image st _ final q (close (q.args ++ [v]) c.call)
          (hf q hu) rfl τ fac
        have hc : c ∈ (c :: rest) ++ st.store :=
          List.mem_append_left _ List.mem_cons_self
        obtain ⟨p,hp⟩ := all c hc
        have he := active_image_factor _ final c (nf c hc) τ fac
        exact ⟨.lam a p,abs_tree_image mid final q a b t s v X p (wf.1 q hu) ty l r vty
          (fresh_no_variables fr (v := v) (by simp) q hu) (nw.1 c hc)
          (active_no_arg _ nw c hc) τ.apply ht sel hp he⟩
      · have hu' : u ∈ (absChild q v X b t s :: rest) ++ st.store := by
          rcases List.mem_append.mp hu with hup | hus
          · rcases List.mem_cons.mp (perm.mem_iff.mp hup) with eq | hr
            · exact False.elim (e eq)
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
          · exact List.mem_append_right _ hus
        exact all u hu'
    | sol q rest Y b wf perm ty clash fr yty =>
      by_cases e : u = q
      · subst u
        let c := solChild q Y
        have sel := selected_image st _ final q (close q.args c.call)
          (hf q hu) rfl τ fac
        have hc : c ∈ rest ++ c :: st.store := List.mem_append_right _ List.mem_cons_self
        obtain ⟨p,hp⟩ := all c hc
        have he := active_image_factor _ final c (nf c hc) τ fac
        have fresh : Y ∉ q.args := by
          intro hm
          exact fresh_no_variables fr (v := Y) (by simp) q hu
            (List.mem_append_left _ (List.mem_append_left _ hm))
        exact ⟨_,sol_tree_image mid final q Y b p (wf.1 q hu) ty clash
          (nw.1 c hc) fresh τ.apply ht sel hp he⟩
      · have hu' : u ∈ rest ++ solChild q Y :: st.store := by
          rcases List.mem_append.mp hu with hup | hus
          · rcases List.mem_cons.mp (perm.mem_iff.mp hup) with eq | hr
            · exact False.elim (e eq)
            · exact List.mem_append_left _ hr
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hus)
        exact all u hu'
    | mer q r rest f wf hp mat =>
      change weight st.pending < weight st.pending at phase
      exact False.elim (Nat.lt_irrefl _ phase)

/-- For the fresh initial AUP, its actual final normal representative has
a global decomposition tree over the actual saturated disagreements. -/
theorem initial_decomposition_tree (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences) :
    ∃ (mid final : State) (m n : Nat) (p : Term),
      StepsWith decompositionPhase (initialState X a t s) m mid ∧
      mid.pending = [] ∧ StepsWith mergePhase mid n final ∧ final.terminal ∧
      DecompTree mid final (initialAUP X a t s) p ∧
      LongNormal [] p a ∧ Conv [] a (final.subst.apply X) p := by
  let init := initialState X a t s
  have hw := initialState_wellFormed X a t s Xty ht hs ft fs
  obtain ⟨m,n,mid,final,hd,he,hm,_,hf⟩ := init.two_phase_reachable hw
  obtain ⟨p,hp⟩ := decomposition_tree_images hd hm he hw
    (initial_scoped (initialAUP X a t s) rfl) (initial_activeFixed X a t s)
    (initialAUP X a t s) List.mem_cons_self
  exact ⟨mid,final,m,n,p,hd,he,hm,hf,hp.tree,hp.normal,Xty ▸ hp.image⟩

end Papers.higher_order_pattern_anti_unification
