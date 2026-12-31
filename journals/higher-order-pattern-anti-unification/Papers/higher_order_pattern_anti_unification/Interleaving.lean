module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 4.
Transport a canonical decomposition witness through arbitrary actual
rule interleavings, not by assuming a phased schedule.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.Leastness

public section

namespace Papers.higher_order_pattern_anti_unification

/-- A normal open tree body and the actual final accumulated image
of its closed AUP, without committing to an intermediate store. -/
structure RunImage (final : State) (q : AUP) (p : Term) : Prop where
  tree : BoundTree final (binderTypes q.args) q.result (abstractAll q.args q.left)
    (abstractAll q.args q.right) p
  normal : LongNormal (binderTypes q.args) p q.result
  image : Conv [] q.generalizer.ty (final.subst.apply q.generalizer) (bindLams q.args p)

theorem selected_run_image (st next final : State) (q : AUP) (rhs : Term)
    (hq : st.subst.apply q.generalizer = .free q.generalizer)
    (eq : next.subst = st.subst.comp [(q.generalizer,rhs)])
    (τ : FiniteSubstitution) (fac : final.subst.apply = next.subst.apply.comp τ.apply) :
    final.subst.apply q.generalizer = rhs.substFree τ.apply := by
  rw [fac,eq,FiniteSubstitution.comp_apply]
  change ((st.subst.apply q.generalizer).substFree (FiniteSubstitution.apply [(q.generalizer,
    rhs)])).substFree τ.apply = _
  rw [hq]
  simp [Term.substFree,FiniteSubstitution.apply]

theorem active_run_factor (next final : State) (q : AUP)
    (hq : next.subst.apply q.generalizer = .free q.generalizer)
    (τ : FiniteSubstitution) (fac : final.subst.apply = next.subst.apply.comp τ.apply) :
    τ.apply q.generalizer = final.subst.apply q.generalizer := by
  rw [fac,Substitution.comp,hq]
  rfl

theorem run_parent_conversion (vs : List Symbol) (raw p : Term) (a : Ty)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (cv : Conv (binderTypes vs) a ((abstractAll vs raw).substFree σ) p) :
    Conv [] (arrowVector vs a) ((close vs raw).substFree σ) (bindLams vs p) := by
  rw [close_bindLams,bindLams_substFree vs _ σ hσ]
  apply Conv.bindLams
  simpa using cv

theorem run_active_no_arg (st : State) (hw : st.wellFormed) (q r : AUP)
    (hq : q ∈ st.problems) (hr : r ∈ st.problems) : q.generalizer ∉ r.args := by
  intro hm
  exact hw.2.2.1 q hq r hr (List.mem_append_left _ (List.mem_append_left _ hm))

theorem run_fresh_no_variables {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) :
    v ∉ q.variables := by
  intro hm
  apply h.2 v hv
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ hm⟩)

/-- Collect child trees and the normal instances of their unresolved
calls in one common coordinate context. -/
theorem collect_run_children (final : State) (vs : List Symbol) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (cs : List AUP)
    (same : ∀ q ∈ cs, q.args = vs)
    (hw : ∀ q ∈ cs, q.wellFormed) (fresh : ∀ q ∈ cs, q.generalizer ∉ q.args)
    (image : ∀ q ∈ cs, ∃ p, RunImage final q p ∧ σ q.generalizer =
      final.subst.apply q.generalizer) :
    ∃ ps, BoundTreeList final (binderTypes vs) (cs.map AUP.result)
      (cs.map fun q => abstractAll vs q.left) (cs.map fun q => abstractAll vs q.right) ps ∧
      NormalInstances (binderTypes vs) σ (cs.map fun q => (abstractAll vs q.call,q.result)) ps := by
  induction cs with
  | nil => exact ⟨[],.nil _,.nil⟩
  | cons q cs ih =>
    have mem : q ∈ q :: cs := List.mem_cons_self
    obtain ⟨p,hp,he⟩ := image q mem
    have cv := hp.image
    rw [← he] at cv
    have hc := abstractedCall_instance_full q (hw q mem) (fresh q mem) σ hσ p hp.normal cv
    have hn := hp.normal
    have tree := hp.tree
    rw [same q mem] at hn hc tree
    obtain ⟨ps,ht,hcall⟩ := ih
      (fun q hm => same q (List.mem_cons_of_mem _ hm))
      (fun q hm => hw q (List.mem_cons_of_mem _ hm))
      (fun q hm => fresh q (List.mem_cons_of_mem _ hm))
      (fun q hm => image q (List.mem_cons_of_mem _ hm))
    exact ⟨p :: ps,.cons tree ht,.cons hn hc hcall⟩

theorem dec_run_image (final : State) (q : AUP) (cs : List AUP)
    (head : Term) (ts ss : List Term) (b : String) (qw : q.wellFormed)
    (ty : q.result = .base b) (rigid : RigidHead q.args head)
    (l : q.left = head.apps ts) (r : q.right = head.apps ss) (child : DecChildren q ts ss cs)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close q.args (head.apps (cs.map AUP.call))).substFree σ)
    (images : ∀ c ∈ cs, ∃ p, RunImage final c p ∧ σ c.generalizer = final.subst.apply c.generalizer)
    (fresh : ∀ c ∈ cs, c.generalizer ∉ c.args) :
    ∃ p, RunImage final q p := by
  obtain ⟨ps,trees,calls⟩ := collect_run_children final q.args
    σ hσ cs child.args child.typed fresh images
  have hty := dec_body_typed q cs head ts ss qw l child
  rw [ty] at hty
  have ha : (cs.map AUP.call).map (Term.typeOf []) = (cs.map AUP.result).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact c.call_typed (child.typed c hc).1
  have htHead := apps_head_type [] head _ _ (.base b) ha hty
  have atom := rigid_abstractedAtom q.args head rigid _ htHead
  have rig := (rigid_abstractedHead q.args head rigid _ htHead).2.1
  have tree := BoundTree.dec (final := final) (binderTypes q.args) b (abstractAll q.args head) _
    _ _ ps atom rig trees
  have hn := atom.neutral
  -- The child's source term is the abstracted call in the common parent context.
  have hn' : Neutral (binderTypes q.args) (abstractAll q.args head)
      (((cs.map fun c => (abstractAll q.args c.call,
        c.result)).map Prod.snd).foldr Ty.arr (.base b)) := by
    simpa [List.map_map,Function.comp_def] using hn
  obtain ⟨normal,cv'⟩ := calls.applySpine _ _ (.base b) hn' (.refl hn'.hasType)
  have fixed : (abstractAll q.args head).substFree σ = abstractAll q.args head :=
    Rigid.subst_atom atom rig σ
  let p := (abstractAll q.args head).apps ps
  have body : Conv (binderTypes q.args) (.base b)
      ((abstractAll q.args (head.apps (cs.map AUP.call))).substFree σ) p := by
    rw [abstractAll_apps,Term.substFree_apps,fixed,List.map_map,List.map_map]
    simpa [List.map_map,Function.comp_def] using cv'
  have lifted := run_parent_conversion q.args (head.apps (cs.map AUP.call)) p (.base b) σ hσ body
  refine ⟨p,⟨?_,?_,?_⟩⟩
  · rw [l,r,ty,abstractAll_apps,abstractAll_apps,← child.lefts,← child.rights,
      List.map_map,List.map_map]
    exact tree
  · rw [ty]
    exact .base normal
  · rw [selected,qw.1]
    change Conv [] (arrowVector q.args q.result) _ _
    rw [ty]
    exact lifted

theorem abs_run_image (final : State) (q : AUP) (a b : Ty) (t s : Term)
    (v X : Symbol) (p : Term) (qw : q.wellFormed)
    (ty : q.result = .arr a b) (l : q.left = .lam a t) (r : q.right = .lam a s)
    (vty : v.ty = a) (vfresh : v ∉ q.variables)
    (childW : (absChild q v X b t s).wellFormed) (fresh : X ∉ q.args ++ [v])
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close (q.args ++ [v]) (absChild q v X b t s).call).substFree σ)
    (im : RunImage final (absChild q v X b t s) p)
    (he : σ X = final.subst.apply X) :
    RunImage final q (.lam a p) := by
  let c := absChild q v X b t s
  have childNorm := im.normal
  have childImage := im.image
  change Conv [] X.ty (final.subst.apply X) (bindLams c.args p) at childImage
  rw [← he] at childImage
  have hc := abstractedCall_instance_full c childW fresh σ hσ p childNorm childImage
  have cv := run_parent_conversion c.args c.call p b σ hσ hc
  have e : binderTypes c.args = v.ty :: binderTypes q.args := by
    simp [c,absChild,binderTypes,List.map_append,List.reverse_append]
  rw [e,vty] at childNorm
  have ft : v ∉ t.freeOccurrences := fun hm => vfresh (List.mem_append_left _
    (List.mem_append_right _ (by simpa [l,Term.freeOccurrences] using hm)))
  have fs : v ∉ s.freeOccurrences := fun hm => vfresh (List.mem_append_right _
    (by simpa [r,Term.freeOccurrences] using hm))
  have tree := im.tree
  change BoundTree final (binderTypes c.args) b
    (abstractAll (q.args ++ [v]) (openAt v 0 t))
    (abstractAll (q.args ++ [v]) (openAt v 0 s)) p at tree
  rw [e,vty] at tree
  refine ⟨?_,?_,?_⟩
  · rw [ty,l,r,← vty,abstractAll_open_lam q.args v t ft,abstractAll_open_lam q.args v s fs]
    rw [vty]
    exact .lam tree
  · rw [ty]
    exact .lam childNorm
  · rw [selected,qw.1]
    change Conv [] (arrowVector q.args q.result) _ _
    rw [ty]
    change Conv [] (arrowVector (q.args ++ [v]) b)
      ((close (q.args ++ [v]) c.call).substFree σ)
      (bindLams (q.args ++ [v]) p) at cv
    rw [arrowVector_append,bindLams_append] at cv
    simpa [arrowVector,bindLams,vty] using cv

theorem sol_run_image (final : State) (q : AUP) (Y : Symbol)
    (p : Term) (qw : q.wellFormed)
    (childW : (solChild q Y).wellFormed) (fresh : Y ∉ q.args)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (selected : final.subst.apply q.generalizer =
      (close q.args (solChild q Y).call).substFree σ)
    (im : RunImage final (solChild q Y) p)
    (he : σ Y = final.subst.apply Y) :
    RunImage final q
      (p.renameBound (BinderMap.bindArgs id ((solChild q Y).args.map (binderIndex q.args)))) := by
  let c := solChild q Y
  have childImage := im.image
  change Conv [] Y.ty (final.subst.apply Y) (bindLams c.args p) at childImage
  rw [← he] at childImage
  have sub : ∀ v ∈ c.args, v ∈ q.args := fun _ hv => (List.mem_filter.mp hv).1
  obtain ⟨hn,hc⟩ := abstractedCall_instance q.args c fresh sub childW σ hσ p im.normal childImage
  have cv := run_parent_conversion q.args c.call _ q.result σ hσ hc
  have ht := BinderMap.ofNameMap_typed c.args q.args id (fun v hv => sub v hv) (fun _ => rfl)
  have hi := BinderMap.ofNameMap_injective c.args q.args id childW.2.1
    (fun v hv => sub v hv) (fun x _ y _ he => he)
  have h' := im.tree.rename (binderTypes q.args) _ ht hi
  have hl := abstractAll_subvector q.args c.args q.left q.result qw.2.2.1.hasType sub
    (fun v hv hm => List.mem_filter.mpr ⟨hm,decide_eq_true (Or.inl hv)⟩)
  have hr := abstractAll_subvector q.args c.args q.right q.result qw.2.2.2.hasType sub
    (fun v hv hm => List.mem_filter.mpr ⟨hm,decide_eq_true (Or.inr hv)⟩)
  have eq (t : Term) (ht : LongNormal (binderTypes c.args) t c.result) :
      t.renameBound (BinderMap.ofNameMap c.args q.args id) =
        t.renameBound (BinderMap.bindArgs id (c.args.map (binderIndex q.args))) :=
    ht.renameBound_agree _ _ (BinderMap.subvector_agree q.args c.args childW.2.1)
  change BoundTree final (binderTypes q.args) q.result
    ((abstractAll c.args q.left).renameBound (BinderMap.ofNameMap c.args q.args id))
    ((abstractAll c.args q.right).renameBound (BinderMap.ofNameMap c.args q.args id))
    (p.renameBound (BinderMap.ofNameMap c.args q.args id)) at h'
  have cl : LongNormal (binderTypes c.args) (abstractAll c.args q.left) q.result :=
    childW.2.2.1.abstractAll c.args
  have cr : LongNormal (binderTypes c.args) (abstractAll c.args q.right) q.result :=
    childW.2.2.2.abstractAll c.args
  rw [eq _ cl,eq _ cr,
    eq _ im.normal,hl,hr] at h'
  refine ⟨h',hn,?_⟩
  rw [selected,qw.1]
  exact cv

theorem bindLams_map_type (vs : List Symbol) (f : Symbol → Symbol) (p : Term)
    (ty : ∀ v, (f v).ty = v.ty) : bindLams (vs.map f) p = bindLams vs p := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change Term.lam (f v).ty (bindLams (vs.map f) p) = Term.lam v.ty (bindLams vs p)
    rw [ty,ih]

theorem binderTypes_map_type (vs : List Symbol) (f : Symbol → Symbol)
    (ty : ∀ v, (f v).ty = v.ty) : binderTypes (vs.map f) = binderTypes vs := by
  unfold binderTypes
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hv
  exact ty v

theorem nameMap_bindArgs_agree (D R : List Symbol) (f : Symbol → Symbol)
    (nd : D.Nodup) :
    ∀ i, i < (binderTypes D).length →
      BinderMap.ofNameMap D R f i =
        BinderMap.bindArgs id ((D.map f).map (binderIndex R)) i := by
  intro i hi
  have lt : i < D.reverse.length := by simpa [binderTypes] using hi
  let v := D.reverse[i]
  have ev : D.reverse[i]? = some v := List.getElem?_eq_getElem lt
  have hv : v ∈ D := List.mem_reverse.mp (List.mem_of_getElem? ev)
  rw [← binderIndex_of_lookup D nd i v ev,BinderMap.ofNameMap_index D R f v hv]
  rw [binderIndex_of_lookup D nd i v ev,BinderMap.bindArgs_lookup id _ i (by simpa using lt)]
  simp only [← List.map_reverse,List.getElem_map]
  rfl

/-- An actual Mer transition transports the survivor's entire bound tree
into the removed AUP's argument coordinates, preserving its final
accumulated substitution image. -/
theorem mer_run_image (final : State) (q r : AUP) (f : Symbol → Symbol)
    (qw : q.wellFormed) (rwf : r.wellFormed)
    (mat : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (fresh : q.generalizer ∉ q.args) (fresh' : q.generalizer ∉ r.args)
    (fl : ∀ v ∈ q.left.freeOccurrences, v ∉ q.args → v ∉ r.args)
    (fr : ∀ v ∈ q.right.freeOccurrences, v ∉ q.args → v ∉ r.args)
    (σ : Substitution) (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (sel : final.subst.apply r.generalizer = (q.mergeImage r f).substFree σ)
    (p : Term) (im : RunImage final q p) (he : σ q.generalizer = final.subst.apply q.generalizer) :
    ∃ p', RunImage final r p' := by
  have ty := mer_results_equal q r f qw rwf mat
  have lr : q.left.renameFree f = r.left ∧ q.right.renameFree f = r.right := by
    simpa [Problem.left,Problem.right] using mat.termMatches
  let z : AUP := ⟨q.generalizer,q.args.map f,r.left,r.right,q.result⟩
  have zargs : z.args = q.args.map f := rfl
  have zw : z.wellFormed := by
    refine ⟨?_,?_,?_,?_⟩
    · change q.generalizer.ty = arrowVector (q.args.map f) q.result
      rw [arrowVector_map _ _ _ mat.preservesType]
      exact qw.1
    · exact matcher_map_nodup _ _ _ _ mat qw.2.1
    · change LongNormal [] r.left q.result
      rw [ty]; exact rwf.2.2.1
    · change LongNormal [] r.right q.result
      rw [ty]; exact rwf.2.2.2
  have zsub : ∀ v ∈ z.args, v ∈ r.args := by
    intro v hv
    obtain ⟨u,hu,e⟩ := List.mem_map.mp hv
    rw [← e]
    exact mat.mapsInto u hu
  have cv := im.image
  change Conv [] z.generalizer.ty (final.subst.apply z.generalizer) (bindLams q.args p) at cv
  rw [← bindLams_map_type q.args f p mat.preservesType] at cv
  rw [← he] at cv
  have hn : LongNormal (binderTypes z.args) p z.result := by
    change LongNormal (binderTypes (q.args.map f)) p q.result
    rw [binderTypes_map_type _ _ mat.preservesType]
    exact im.normal
  obtain ⟨normal,conv⟩ := abstractedCall_instance r.args z fresh' zsub zw σ hσ p hn cv
  have lifted := run_parent_conversion r.args z.call _ z.result σ hσ conv
  let map := BinderMap.ofNameMap q.args r.args f
  have mt := BinderMap.ofNameMap_typed q.args r.args f mat.mapsInto mat.preservesType
  have mi := BinderMap.ofNameMap_injective q.args r.args f qw.2.1 mat.mapsInto mat.injectiveOn
  have tree := im.tree.rename (binderTypes r.args) map mt mi
  have el := abstractAll_ofNameMap q.args r.args q.left q.result qw.2.2.1.hasType f
    mat.mapsInto mat.preservesType mat.fixesOutside fl
  have er := abstractAll_ofNameMap q.args r.args q.right q.result qw.2.2.2.hasType f
    mat.mapsInto mat.preservesType mat.fixesOutside fr
  rw [lr.1] at el
  rw [lr.2] at er
  have e := im.normal.renameBound_agree _ _ (nameMap_bindArgs_agree q.args r.args f qw.2.1)
  change BoundTree final (binderTypes r.args) q.result
    ((abstractAll q.args q.left).renameBound map) ((abstractAll q.args q.right).renameBound map)
    (p.renameBound map) at tree
  dsimp only [map] at tree
  rw [← el,← er,e,ty] at tree
  refine ⟨_,⟨tree,?_,?_⟩⟩
  · rw [← ty]
    exact normal
  · rw [sel,q.mergeImage_eq r f mat fresh,rwf.1]
    change Conv [] (arrowVector r.args r.result) _ _
    rw [← ty]
    simpa [z,zargs,AUP.call,List.map_map,Function.comp_def] using lifted

/-- Every active AUP admits its canonical final decomposition in any
actual terminal derivation, allowing Mer to interleave with any pending
decomposition work. -/
theorem interleaved_run_images {st final : State} {n : Nat}
    (h : Steps st n final) (terminal : final.terminal)
    (hw : st.wellFormed) (hs : st.scoped) (hf : st.activeFixed) :
    ∀ q ∈ st.problems, ∃ p, RunImage final q p := by
  induction h with
  | refl st =>
    intro q hq
    have empty := (st.terminal_iff hw).mp terminal |>.1
    have hr : q ∈ st.store := by simpa [State.problems,empty] using hq
    have qw := hw.1 q hq
    obtain ⟨b,ty⟩ := (hw.2.2.2.2 q hr).1
    have fresh := run_active_no_arg st hw q q hq hq
    have tr := BoundTree.leaf (final := st) (binderTypes q.args) q id b hr ty
      (fun _ _ h => h) (fun _ _ _ _ e => e)
    simp only [Term.renameBound_id] at tr
    have tr' : BoundTree st (binderTypes q.args) q.result
        (abstractAll q.args q.left) (abstractAll q.args q.right) (abstractAll q.args q.call) := by
      rw [ty]
      exact tr
    have cv := (q.close_call_eta qw fresh).symm
    rw [← hf q hq,close_bindLams] at cv
    exact ⟨_,⟨tr',(tr'.normal hw).2.2,cv⟩⟩
  | @cons st next final n step tailSteps ih =>
    have nw := step.preservesWellFormed
    have ns := step.preservesScoped hs
    have nf := step.preservesActiveFixed hf
    have all := ih terminal nw ns nf
    obtain ⟨τ,ht,fac⟩ := tailSteps.subst_factor
    intro u hu
    cases step with
    | dec q rest cs head ts ss b wf perm ty rigid l r child fr =>
      by_cases e : u = q
      · subst u
        have sel := selected_run_image st _ final q (close q.args (head.apps (cs.map AUP.call)))
          (hf q hu) rfl τ fac
        have image : ∀ c ∈ cs, ∃ p, RunImage final c p ∧
            τ.apply c.generalizer = final.subst.apply c.generalizer := by
          intro c hc
          have hc' : c ∈ (cs ++ rest) ++ st.store :=
            List.mem_append_left _ (List.mem_append_left _ hc)
          obtain ⟨p,hp⟩ := all c hc'
          exact ⟨p,hp,active_run_factor _ final c (nf c hc') τ fac⟩
        exact dec_run_image final q cs head ts ss b (wf.1 q hu)
          ty rigid l r child τ.apply ht sel image
          (fun c hc => run_active_no_arg _ nw c c (List.mem_append_left _
            (List.mem_append_left _ hc)) (List.mem_append_left _ (List.mem_append_left _ hc)))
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
        have sel := selected_run_image st _ final q (close (q.args ++ [v]) c.call)
          (hf q hu) rfl τ fac
        have hc : c ∈ (c :: rest) ++ st.store :=
          List.mem_append_left _ List.mem_cons_self
        obtain ⟨p,hp⟩ := all c hc
        have he := active_run_factor _ final c (nf c hc) τ fac
        exact ⟨.lam a p,abs_run_image final q a b t s v X p (wf.1 q hu) ty l r vty
          (run_fresh_no_variables fr (v := v) (by simp) q hu) (nw.1 c hc)
          (run_active_no_arg _ nw c c hc hc) τ.apply ht sel hp he⟩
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
        have sel := selected_run_image st _ final q (close q.args c.call)
          (hf q hu) rfl τ fac
        have hc : c ∈ rest ++ c :: st.store := List.mem_append_right _ List.mem_cons_self
        obtain ⟨p,hp⟩ := all c hc
        have he := active_run_factor _ final c (nf c hc) τ fac
        have fresh : Y ∉ q.args := by
          intro hm
          exact run_fresh_no_variables fr (v := Y) (by simp) q hu
            (List.mem_append_left _ (List.mem_append_left _ hm))
        exact ⟨_,sol_run_image final q Y p (wf.1 q hu)
          (nw.1 c hc) fresh τ.apply ht sel hp he⟩
      · have hu' : u ∈ rest ++ solChild q Y :: st.store := by
          rcases List.mem_append.mp hu with hup | hus
          · rcases List.mem_cons.mp (perm.mem_iff.mp hup) with eq | hr
            · exact False.elim (e eq)
            · exact List.mem_append_left _ hr
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hus)
        exact all u hu'
    | mer q r rest f wf hp mat =>
      by_cases e : u = r
      · subst u
        have hq : q ∈ st.store := hp.mem_iff.mpr List.mem_cons_self
        have hr : r ∈ st.store := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
        have hq' : q ∈ st.problems := List.mem_append_right _ hq
        have fresh := run_active_no_arg st wf q q hq' hq'
        have fresh' := run_active_no_arg st wf q r hq' hu
        have qw := wf.1 q hq'
        have rwf := wf.1 r hu
        have sel := selected_run_image st _ final r _
          (hf r hu) rfl τ fac
        rw [← q.mergeImage_eq r f mat fresh] at sel
        have mem : q ∈ st.pending ++ q :: rest := List.mem_append_right _ List.mem_cons_self
        obtain ⟨p,hp⟩ := all q mem
        have he := active_run_factor _ final q (nf q mem) τ fac
        have fr := store_range_fresh st hs q r hq hr
        exact mer_run_image final q r f qw rwf mat fresh fresh'
          (fun v h => fr v (List.mem_append_left _ h))
          (fun v h => fr v (List.mem_append_right _ h)) τ.apply ht sel p hp he
      · have hu' : u ∈ st.pending ++ q :: rest := by
          rcases List.mem_append.mp hu with hup | hus
          · exact List.mem_append_left _ hup
          · apply List.mem_append_right
            rcases List.mem_cons.mp (hp.mem_iff.mp hus) with eq | hm
            · exact List.mem_cons.mpr (Or.inl eq)
            · rcases List.mem_cons.mp hm with eq | hm
              · exact False.elim (e eq)
              · exact List.mem_cons_of_mem _ hm
        exact all u hu'

/-- Every terminal rule sequence, with no restriction on its interleaving,
produces a least normal pattern for the original opened pair. -/
theorem terminal_run_least (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.variables) (final : State) (n : Nat)
    (h : Steps ⟨[q],[],[]⟩ n final) (terminal : final.terminal) :
    ∃ p, Pattern [] p q.metaType ∧ Conv [] q.metaType (final.subst.apply q.generalizer) p ∧
      Generalizes q.metaType p (close q.args q.left) ∧
      Generalizes q.metaType p (close q.args q.right) ∧
      ∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) → Generalizes q.metaType u p := by
  let init : State := ⟨[q],[],[]⟩
  have hw := singleton_initial_wellFormed q qw fresh
  have scope : init.scoped := by
    intro r hr v hv _
    change r ∈ [q] ++ [] at hr
    rw [List.append_nil,List.mem_singleton] at hr
    subst r
    simpa [init,State.opened,State.problems] using hv
  have fixed : init.activeFixed := by intro r hr; rfl
  have fw := h.preservesWellFormed hw
  have fscope := h.preservesScoped scope
  have clashes := h.preservesStoreClashes (show init.storeClashes from by
    intro r hr; cases hr)
  have sat := final.terminal_mergeSaturated fw terminal
  obtain ⟨body,hp⟩ := interleaved_run_images h terminal hw scope fixed q List.mem_cons_self
  have tree' := BoundTree.bindLams (Γ := []) q.args (by simpa using hp.tree)
  have tree'' : BoundTree final [] q.metaType (close q.args q.left) (close q.args q.right)
      (bindLams q.args body) := by
    rw [close_bindLams,close_bindLams]
    exact tree'
  have initPat : init.patternRepresentatives := by
    intro w
    exact ⟨_,etaExpand_free_pattern w,(etaExpand_conv [] w.ty (.free w) rfl).symm⟩
  obtain ⟨p,hpat,hcv⟩ := h.preservesPatternRepresentatives initPat q.generalizer
  have eq := hpat.1.unique_of_conv (qw.1 ▸ (tree''.normal fw).2.2) (hcv.symm.trans hp.image)
  subst p
  have cp : Conv [] q.metaType (final.subst.apply q.generalizer) (bindLams q.args body) :=
    qw.1 ▸ hp.image
  have hpat' : Pattern [] (bindLams q.args body) q.metaType := qw.1 ▸ hpat
  have instances (side : Side) : Generalizes q.metaType (bindLams q.args body)
      (close q.args (side.input q)) := by
    have hq : q ∈ init.problems := List.mem_cons_self
    have hv : init.tracked q.generalizer := Or.inr ⟨q,hq,rfl⟩
    have cv := h.witnessTransport hw scope side q.generalizer hv
    change Conv [] q.generalizer.ty ((final.subst.apply q.generalizer).substFree
      (final.witness side).apply)
      ((init.witness side).apply q.generalizer) at cv
    rw [show (init.witness side).apply q.generalizer = close q.args (side.input q) from
      init.witness_image side hw q hq,qw.1] at cv
    exact ⟨final.witness side,final.witness_typed side fw,
      (cp.symm.substFree _ (final.witness_typed side fw)).trans cv⟩
  exact ⟨_,hpat',cp,instances .left,instances .right,
    fun u h hl hr => tree''.least fw fscope clashes sat h hl hr⟩

theorem Conv.generalizes {a : Ty} {t u : Term} (h : Conv [] a t u) : Generalizes a t u := by
  refine ⟨[],fun _ => rfl,?_⟩
  change Conv [] a (t.substFree Term.free) u
  rw [Term.substFree_id]
  exact h

/-- Mutual generality, the paper's equivalence relation on
generalizations (not syntactic equality of their free symbols). -/
@[expose] def GeneralityEquivalent (a : Ty) (t u : Term) : Prop :=
  Generalizes a t u ∧ Generalizes a u t

/-- Theorem 4: arbitrary actual terminal derivations from the same
fresh initial AUP give mutually generalizing substitution images.
The paper states the empty-vector case; this also covers opened vectors. -/
theorem theorem_four (q : AUP) (qw : q.wellFormed) (fresh : q.generalizer ∉ q.variables)
    (s t : State) (m n : Nat)
    (h : Steps ⟨[q],[],[]⟩ m s) (k : Steps ⟨[q],[],[]⟩ n t)
    (hs : s.terminal) (ht : t.terminal) :
    GeneralityEquivalent q.metaType (s.subst.apply q.generalizer)
      (t.subst.apply q.generalizer) := by
  obtain ⟨p,hp,cp,hl,hr,least⟩ := terminal_run_least q qw fresh s m h hs
  obtain ⟨p',hp',cp',hl',hr',least'⟩ := terminal_run_least q qw fresh t n k ht
  exact ⟨generalizes_trans cp.generalizes
      (generalizes_trans (least' p hp hl hr) cp'.symm.generalizes),
    generalizes_trans cp'.generalizes
      (generalizes_trans (least p' hp' hl' hr') cp.symm.generalizes)⟩

/-- Corollary 1: any actual terminal run produces a least general
pattern modulo typed βη, and its result is equivalent to every other
least general pattern. -/
theorem corollary_one (q : AUP) (qw : q.wellFormed) (fresh : q.generalizer ∉ q.variables)
    (s : State) (n : Nat) (h : Steps ⟨[q],[],[]⟩ n s) (hs : s.terminal) :
    ∃ p, Pattern [] p q.metaType ∧ Conv [] q.metaType (s.subst.apply q.generalizer) p ∧
      Generalizes q.metaType p (close q.args q.left) ∧
      Generalizes q.metaType p (close q.args q.right) ∧
      (∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) → Generalizes q.metaType u p) ∧
      ∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) →
        (∀ v, Pattern [] v q.metaType → Generalizes q.metaType v (close q.args q.left) →
          Generalizes q.metaType v (close q.args q.right) → Generalizes q.metaType v u) →
        GeneralityEquivalent q.metaType p u := by
  obtain ⟨p,hp,cp,hl,hr,least⟩ := terminal_run_least q qw fresh s n h hs
  exact ⟨p,hp,cp,hl,hr,least,fun u hu hl' hr' least' =>
    ⟨least' p hp hl hr,least u hu hl' hr'⟩⟩

end Papers.higher_order_pattern_anti_unification
