module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3.
Structural alignment of an arbitrary competing higher-order pattern
with the computed anti-unification tree.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.Specialization

public section

namespace Papers.higher_order_pattern_anti_unification

theorem Rigid.head_rigid {t : Term} (h : Rigid t) : Rigid t.head := by
  induction h with
  | const v => exact .const v
  | bound i => exact .bound i
  | app _ ih => exact ih

theorem PatternShape.spine_patterns {Γ : Context} {t : Term} (h : PatternShape Γ t)
    (rig : Rigid t.head) : ∀ x ∈ t.spineArgs, PatternShape Γ x := by
  induction h with
  | lam h ih => cases rig
  | bound Γ i => intro x hm; cases hm
  | const Γ v => intro x hm; cases hm
  | app hrig hf hx ihf ihx =>
    intro x hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ihf hrig.head_rigid x hm
    · rw [List.mem_singleton.mp hm]
      exact hx
  | free nd ha =>
    rw [Term.head_apps] at rig
    cases rig

theorem PatternShape.rigid_or_free {Γ : Context} {t : Term} {a : Ty}
    (h : PatternShape Γ t) (hn : Neutral Γ t a) :
    Rigid t.head ∨ ∃ v is args, t = (Term.free v).apps args ∧
      is.Nodup ∧ BoundArguments Γ is args := by
  cases h with
  | lam h => cases hn
  | bound Γ i => exact Or.inl (.bound i)
  | const Γ v => exact Or.inl (.const v)
  | app rig hf hx => exact Or.inl rig.head_rigid
  | free nd ha => exact Or.inr ⟨_,_,_,rfl,nd,ha⟩

theorem Pattern.rigid_spine {Γ : Context} {t : Term} {b : String}
    (h : Pattern Γ t (.base b)) (rig : Rigid t.head) :
    ∃ (head : Term) (ps : List (Term × Ty)), t = head.apps (ps.map Prod.fst) ∧
      HeadAtom Γ head ((ps.map Prod.snd).foldr Ty.arr (.base b)) ∧
      Rigid head ∧ ∀ q ∈ ps, Pattern Γ q.1 q.2 := by
  obtain ⟨head,ps,e,ha,hp⟩ := h.1.base_inv.spine
  have hr := rig
  rw [e,Term.head_apps,ha.head_eq] at hr
  refine ⟨head,ps,e,ha,hr,?_⟩
  intro q hm
  refine ⟨hp q hm,h.2.spine_patterns rig _ ?_⟩
  rw [e,Term.spineArgs_apps,ha.spineArgs_nil,List.nil_append]
  exact List.mem_map.mpr ⟨q,hm,rfl⟩

/-- A specialization obligation comes from an actual occurrence in the
competing pattern, with both original substitutions and a computed subtree. -/
inductive ImageWitness (final : State) (σ τ : Substitution) : Symbol → Term → Prop where
  | occurrence (Γ : Context) (v : Symbol) (is : List Nat) (args : List Term)
      (b : String) (l r p : Term) :
      is.Nodup → BoundArguments Γ is args →
      ((Term.free v).apps args).typeOf Γ = some (.base b) →
      BoundTree final Γ (.base b) l r p →
      Conv Γ (.base b) (((Term.free v).apps args).substFree σ) l →
      Conv Γ (.base b) (((Term.free v).apps args).substFree τ) r →
      ImageWitness final σ τ v (specializeImage Γ is p)

theorem ImageWitness.normal {final : State} {σ τ : Substitution} {v : Symbol} {img : Term}
    (h : ImageWitness final σ τ v img) (hw : final.wellFormed)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (hτ : ∀ v, (τ v).typeOf [] = some v.ty) :
    LongNormal [] img v.ty := by
  cases h with
  | occurrence Γ v is args b l r p nd ha ht tree cv cw =>
    have ⟨hl,hr,hp⟩ := tree.normal hw
    exact (specializeImage_correct ha v _ p hp ht (fun i hm => by
      rcases List.mem_append.mp ((tree.support hw i).mp hm) with hm | hm
      · exact free_head_support_subset ha v σ (hσ v) l _ hl cv i hm
      · exact free_head_support_subset ha v τ (hτ v) r _ hr cw i hm)).1

theorem ImageWitness.unique {final : State} {σ τ : Substitution} {v : Symbol} {img img' : Term}
    (h : ImageWitness final σ τ v img) (h' : ImageWitness final σ τ v img')
    (hw : final.wellFormed) (hs : final.scoped) (cl : final.storeClashes)
    (sat : final.mergeSaturated)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (hτ : ∀ v, (τ v).typeOf [] = some v.ty) :
    img = img' := by
  cases h with
  | occurrence Γ v is args b l r p nd ha ht tree cv cw =>
    cases h' with
    | occurrence Δ v js args' b' l' r' p' nd' ha' ht' tree' cv' cw' =>
      have typeEq := (selectedBinders_type ha v (.base b) ht).symm.trans
        (selectedBinders_type ha' v (.base b') ht')
      have baseEq : b = b' := by
        have aux : ∀ (as bs : List Symbol) (b b' : String),
            arrowVector as (.base b) = arrowVector bs (.base b') → b = b' := by
          intro as
          induction as with
          | nil =>
            intro bs b b' he
            cases bs with
            | nil => exact Ty.base.inj he
            | cons _ _ => cases he
          | cons a as ih =>
            intro bs b b' he
            cases bs with
            | nil => cases he
            | cons a' bs => exact ih bs b b' (Ty.arr.inj he).2
        exact aux _ _ _ _ typeEq
      subst b'
      exact specializeImage_coherent hw hs cl sat ha ha' nd nd' v b σ τ (hσ v) (hτ v)
        tree tree' cv cw cv' cw' ht ht'

/-- A finite list of obligations is sufficient to specialize a source
pattern to its computed subtree. -/
@[expose] def RealizesImages (θ : Substitution) (ims : FiniteSubstitution) : Prop :=
  ∀ q ∈ ims, θ q.1 = q.2

theorem free_head_obligation {final : State} {Γ : Context} {is : List Nat} {args : List Term}
    {l r p : Term} (hw : final.wellFormed) (σ τ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (hτ : ∀ v, (τ v).typeOf [] = some v.ty)
    (v : Symbol) (b : String) (nd : is.Nodup) (ha : BoundArguments Γ is args)
    (ht : ((Term.free v).apps args).typeOf Γ = some (.base b))
    (tree : BoundTree final Γ (.base b) l r p)
    (cv : Conv Γ (.base b) (((Term.free v).apps args).substFree σ) l)
    (cw : Conv Γ (.base b) (((Term.free v).apps args).substFree τ) r) :
    ∃ ims : FiniteSubstitution, (∀ q ∈ ims, ImageWitness final σ τ q.1 q.2) ∧
      ∀ θ : Substitution, RealizesImages θ ims →
        Conv Γ (.base b) (((Term.free v).apps args).substFree θ) p := by
  refine ⟨[(v,specializeImage Γ is p)],?_,?_⟩
  · intro q hm
    rw [List.mem_singleton.mp hm]
    exact .occurrence Γ v is args b l r p nd ha ht tree cv cw
  · intro θ hθ
    rw [Term.substFree_apps,Term.substFree,ha.substFree_fixed θ,
      hθ _ List.mem_cons_self]
    have ⟨hl,hr,hp⟩ := tree.normal hw
    exact (specializeImage_correct ha v _ p hp ht (fun i hm => by
      rcases List.mem_append.mp ((tree.support hw i).mp hm) with hm | hm
      · exact free_head_support_subset ha v σ (hσ v) l _ hl cv i hm
      · exact free_head_support_subset ha v τ (hτ v) r _ hr cw i hm)).2

/-- Every competing Miller pattern whose instances are the two inputs
determines finitely many coherent specialization obligations. This
argument recursively aligns the actual computed tree with the competing
pattern; a competing free head may stop at any base-typed computed
subtree. -/
theorem BoundTree.specialization_obligations {final : State} {Γ : Context}
    {a : Ty} {l r p : Term} (tree : BoundTree final Γ a l r p)
    (hw : final.wellFormed) (cl : final.storeClashes) (σ τ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) (hτ : ∀ v, (τ v).typeOf [] = some v.ty) :
    ∀ t, Pattern Γ t a → Conv Γ a (t.substFree σ) l → Conv Γ a (t.substFree τ) r →
      ∃ ims : FiniteSubstitution, (∀ q ∈ ims, ImageWitness final σ τ q.1 q.2) ∧
      ∀ θ : Substitution, (∀ v, (θ v).typeOf [] = some v.ty) → RealizesImages θ ims →
        Conv Γ a (t.substFree θ) p :=
  BoundTree.rec
    (motive_1 := fun Γ a l r p _ =>
      ∀ t, Pattern Γ t a → Conv Γ a (t.substFree σ) l → Conv Γ a (t.substFree τ) r →
      ∃ ims : FiniteSubstitution, (∀ q ∈ ims, ImageWitness final σ τ q.1 q.2) ∧
      ∀ θ : Substitution, (∀ v, (θ v).typeOf [] = some v.ty) → RealizesImages θ ims →
        Conv Γ a (t.substFree θ) p)
    (motive_2 := fun Γ as ls rs ps _ =>
      ∀ ts : List (Term × Ty), ts.map Prod.snd = as →
        (∀ t ∈ ts, Pattern Γ t.1 t.2) →
        NormalInstances Γ σ ts ls → NormalInstances Γ τ ts rs →
      ∃ ims : FiniteSubstitution, (∀ q ∈ ims, ImageWitness final σ τ q.1 q.2) ∧
      ∀ θ : Substitution, (∀ v, (θ v).typeOf [] = some v.ty) → RealizesImages θ ims →
        NormalInstances Γ θ ts ps)
    (fun Γ q η b hq ty ht hi t pat cv cw => by
      let tr := BoundTree.leaf Γ q η b hq ty ht hi
      rcases pat.2.rigid_or_free pat.1.base_inv with rig | ⟨v,is,args,rfl,nd,ha⟩
      · obtain ⟨head,ts,eq,hat,rig,hpat⟩ := pat.rigid_spine rig
        rw [eq] at cv cw
        have ⟨hl,hr,_⟩ := tr.normal hw
        obtain ⟨ls,el,_⟩ := normal_rigid_spine_instance σ hσ b hat rig
          (fun q hm => (hpat q hm).1) _ hl cv
        obtain ⟨rs,er,_⟩ := normal_rigid_spine_instance τ hτ b hat rig
          (fun q hm => (hpat q hm).1) _ hr cw
        have clash := boundTree_leaf_clash final hw cl Γ q η b hq ty ht hi
        rw [el,er] at clash
        exact False.elim (boundClash_rigid_apps_false Γ head _ hat rig ls rs clash)
      · obtain ⟨ims,hi,hc⟩ := free_head_obligation hw σ τ hσ hτ v b nd ha pat.1.hasType tr cv cw
        exact ⟨ims,hi,fun θ _ => hc θ⟩)
    (fun child ih t pat cv cw => by
      obtain ⟨body,rfl,hpat⟩ := pat.arrow_inv
      have tr := BoundTree.lam child
      have ⟨hl,hr,_⟩ := tr.normal hw
      obtain ⟨lb,el,_,cvl⟩ := normal_lam_instance σ hσ hpat.1 hl cv
      obtain ⟨rb,er,_,cwr⟩ := normal_lam_instance τ hτ hpat.1 hr cw
      cases el
      cases er
      obtain ⟨ims,hi,hc⟩ := ih body hpat cvl cwr
      refine ⟨ims,hi,?_⟩
      intro θ hθ agree
      rw [Term.substFree,Substitution.lift_closed θ hθ]
      exact (hc θ hθ agree).lam)
    (fun Γ b head as ls rs ps ha rig children ih t pat cv cw => by
      let tr := BoundTree.dec Γ b head as ls rs ps ha rig children
      rcases pat.2.rigid_or_free pat.1.base_inv with rt | ⟨v,is,args,rfl,nd,hargs⟩
      · obtain ⟨head',ts,eq,ha',rig',hpat⟩ := pat.rigid_spine rt
        rw [eq] at cv cw
        have ⟨hl,hr,_⟩ := tr.normal hw
        obtain ⟨ls',el,il⟩ := normal_rigid_spine_instance σ hσ b ha' rig'
          (fun q hm => (hpat q hm).1) _ hl cv
        obtain ⟨rs',er,ir⟩ := normal_rigid_spine_instance τ hτ b ha' rig'
          (fun q hm => (hpat q hm).1) _ hr cw
        obtain ⟨ee,els⟩ := ha.apps_inj ha' ls ls' el
        obtain ⟨_,ers⟩ := ha.apps_inj ha' rs rs' er
        subst head'
        subst ls'
        subst rs'
        have htypes := foldr_arr_base_inj (ts.map Prod.snd) as b
          (Option.some.inj (ha'.typeOf.symm.trans ha.typeOf))
        obtain ⟨ims,hi,hc⟩ := ih ts htypes hpat il ir
        refine ⟨ims,hi,?_⟩
        intro θ hθ agree
        have all := hc θ hθ agree
        have ⟨_,conv⟩ := all.applySpine head head (.base b) ha'.neutral (.refl ha'.typeOf)
        rw [eq,Term.substFree_apps,Rigid.subst_atom ha' rig' θ,List.map_map]
        exact conv
      · obtain ⟨ims,hi,hc⟩ := free_head_obligation hw σ τ hσ hτ v b nd hargs pat.1.hasType tr cv cw
        exact ⟨ims,hi,fun θ _ => hc θ⟩)
    (fun Γ ts hty hp il ir => by
      cases il
      refine ⟨[],?_,fun _ _ _ => .nil⟩
      intro q hm; cases hm)
    (fun tree trees ih ihs ts hty hp il ir => by
      cases il with
      | cons hl cv il =>
        cases ir with
        | cons hr cw ir =>
          obtain ⟨e,es⟩ := List.cons.inj hty
          cases e
          obtain ⟨ims,hi,hc⟩ := ih _ (hp _ List.mem_cons_self) cv cw
          obtain ⟨more,hm,hcm⟩ := ihs _ es (fun q hq => hp _ (List.mem_cons_of_mem _ hq)) il ir
          refine ⟨ims ++ more,?_,?_⟩
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hi _ hq
            · exact hm _ hq
          · intro θ hθ agree
            have h₁ := hc θ hθ (fun q hq => agree _ (List.mem_append_left _ hq))
            have h₂ := hcm θ hθ (fun q hq => agree _ (List.mem_append_right _ hq))
            have norm := (tree.normal hw).2.2
            exact .cons norm h₁ h₂)
    tree

theorem FiniteSubstitution.apply_of_coherent (ims : FiniteSubstitution)
    (coh : ∀ q ∈ ims, ∀ r ∈ ims, q.1 = r.1 → q.2 = r.2) :
    RealizesImages ims.apply ims := by
  intro q hq
  unfold FiniteSubstitution.apply
  cases e : ims.find? (fun p => decide (p.1 = q.1)) with
  | none =>
    have hn := List.find?_eq_none.mp e q hq
    simp at hn
  | some r =>
    have hr := List.mem_of_find?_eq_some e
    have key : r.1 = q.1 := of_decide_eq_true (List.find?_some (p :=
      fun (p : Symbol × Term) => decide (p.1 = q.1)) e)
    exact coh r hr q hq key

theorem FiniteSubstitution.apply_typed_of_entries (ims : FiniteSubstitution)
    (ht : ∀ q ∈ ims, q.2.typeOf [] = some q.1.ty) :
    ∀ v, (ims.apply v).typeOf [] = some v.ty := by
  intro v
  unfold FiniteSubstitution.apply
  cases e : ims.find? (fun p => decide (p.1 = v)) with
  | none => rfl
  | some q =>
    have key : q.1 = v := of_decide_eq_true (List.find?_some (p :=
      fun (p : Symbol × Term) => decide (p.1 = v)) e)
    exact key ▸ ht q (List.mem_of_find?_eq_some e)

/-- Leastness of the computed bound tree against arbitrary Miller
patterns, with no assumption that the competitor is already least. -/
theorem BoundTree.least {final : State} {a : Ty} {l r p t : Term}
    (tree : BoundTree final [] a l r p) (hw : final.wellFormed) (hs : final.scoped)
    (cl : final.storeClashes) (sat : final.mergeSaturated) (pat : Pattern [] t a)
    (hl : Generalizes a t l) (hr : Generalizes a t r) :
    Generalizes a t p := by
  obtain ⟨σ,hσ,cv⟩ := hl
  obtain ⟨τ,hτ,cw⟩ := hr
  obtain ⟨ims,ob,convert⟩ := tree.specialization_obligations hw cl σ.apply τ.apply hσ hτ t pat cv cw
  have typed := ims.apply_typed_of_entries (fun q hq => ((ob q hq).normal hw hσ hτ).hasType)
  have real := ims.apply_of_coherent (fun q hq r hr key => by
    obtain ⟨v,img⟩ := q
    obtain ⟨w,img'⟩ := r
    change v = w at key
    subst w
    exact (ob _ hq).unique (ob _ hr) hw hs cl sat hσ hτ)
  exact ⟨ims,typed,convert ims.apply typed real⟩

/-- Theorem 3 for actual completed two-phase rule derivations from the
fresh closed initial pair. The resulting normal Miller pattern is a
generalizer of both inputs and is an instance of every competing Miller
pattern that generalizes them. No leastness restriction is placed on
the competing pattern. -/
theorem theorem_three_two_phase (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences)
    (mid final : State) (m n : Nat)
    (hd : StepsWith decompositionPhase (initialState X a t s) m mid)
    (he : mid.pending = []) (hm : StepsWith mergePhase mid n final)
    (terminal : final.terminal) :
    ∃ p, Pattern [] p a ∧ Conv [] a (final.subst.apply X) p ∧
      Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  let init := initialState X a t s
  have hw := initialState_wellFormed X a t s Xty ht hs ft fs
  have scope := initial_scoped (initialAUP X a t s) rfl
  have allSteps := hd.steps.append hm.steps
  have fw := allSteps.preservesWellFormed hw
  have fscope := allSteps.preservesScoped scope
  have clashes := allSteps.preservesStoreClashes (show init.storeClashes from by
    intro q hq; cases hq)
  have sat := final.terminal_mergeSaturated fw terminal
  obtain ⟨p,hp⟩ := decomposition_tree_images hd hm he hw scope (initial_activeFixed X a t s)
    (initialAUP X a t s) List.mem_cons_self
  have tree : BoundTree final [] a t s p :=
    hp.tree.toBoundTree (hd.steps.preservesWellFormed hw) (hd.steps.preservesScoped scope)
      fw hm.merge_store_subset (hw.1 _ List.mem_cons_self)
  obtain ⟨q,hq,cv,hlt,hrt⟩ := theorem_two X a t s Xty ht hs ft fs final (m+n) allSteps
  have cp : Conv [] a (final.subst.apply X) p := Xty ▸ hp.image
  have eq := hq.1.unique_of_conv hp.normal (cv.symm.trans cp)
  subst q
  exact ⟨p,hq,cp,hlt,hrt,fun u h hl hr => tree.least fw fscope clashes sat h hl hr⟩

/-- There is an actual terminating decomposition-then-merge derivation
whose output is a least general higher-order pattern. -/
theorem theorem_three_reachable (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences) :
    ∃ (mid final : State) (m n : Nat) (p : Term),
      StepsWith decompositionPhase (initialState X a t s) m mid ∧
      mid.pending = [] ∧ StepsWith mergePhase mid n final ∧ final.terminal ∧
      Pattern [] p a ∧ Conv [] a (final.subst.apply X) p ∧
      Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  have hw := initialState_wellFormed X a t s Xty ht hs ft fs
  obtain ⟨m,n,mid,final,hd,he,hm,_,hf⟩ := (initialState X a t s).two_phase_reachable hw
  obtain ⟨p,hp⟩ := theorem_three_two_phase X a t s Xty ht hs ft fs mid final m n hd he hm hf
  exact ⟨mid,final,m,n,p,hd,he,hm,hf,hp⟩

/-- Close a bound-coordinate tree over its named initial AUP vector. -/
theorem BoundTree.bindLams {final : State} {Γ : Context} {a : Ty} {l r p : Term}
    (vs : List Symbol) (h : BoundTree final (binderTypes vs ++ Γ) a l r p) :
    BoundTree final Γ (arrowVector vs a) (bindLams vs l) (bindLams vs r) (bindLams vs p) := by
  induction vs generalizing Γ with
  | nil => exact h
  | cons v vs ih =>
    have h' : BoundTree final (binderTypes vs ++ v.ty :: Γ) a l r p := by
      simpa [binderTypes_cons,List.append_assoc] using h
    exact .lam (ih h')

theorem singleton_initial_wellFormed (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.variables) : (⟨[q],[],[]⟩ : State).wellFormed := by
  unfold State.wellFormed State.problems
  simp only [List.append_nil,List.mem_singleton]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r e; subst r; exact qw
  · simp
  · intro r er p ep; subst r; subst p; exact fresh
  · intro v; rfl
  · simp

/-- Exact initially opened AUP variant of Theorem 3: the supplied
argument vector is already open as named symbols, and the three
generalization statements concern the lambda-closed terms. -/
theorem theorem_three_opened_two_phase (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.variables)
    (mid final : State) (m n : Nat)
    (hd : StepsWith decompositionPhase ⟨[q],[],[]⟩ m mid)
    (he : mid.pending = []) (hm : StepsWith mergePhase mid n final)
    (terminal : final.terminal) :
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
  have allSteps := hd.steps.append hm.steps
  have fw := allSteps.preservesWellFormed hw
  have fscope := allSteps.preservesScoped scope
  have clashes := allSteps.preservesStoreClashes (show init.storeClashes from by
    intro r hr; cases hr)
  have sat := final.terminal_mergeSaturated fw terminal
  obtain ⟨body,hp⟩ := decomposition_tree_images hd hm he hw scope fixed q List.mem_cons_self
  have tree := hp.tree.toBoundTree (hd.steps.preservesWellFormed hw)
    (hd.steps.preservesScoped scope)
    fw hm.merge_store_subset qw
  have tree' := BoundTree.bindLams (Γ := []) q.args (by simpa using tree)
  have tree'' : BoundTree final [] q.metaType (close q.args q.left) (close q.args q.right)
      (bindLams q.args body) := by
    rw [close_bindLams,close_bindLams]
    exact tree'
  have initPat : init.patternRepresentatives := by
    intro w
    exact ⟨_,etaExpand_free_pattern w,(etaExpand_conv [] w.ty (.free w) rfl).symm⟩
  obtain ⟨p,hpat,hcv⟩ := allSteps.preservesPatternRepresentatives initPat q.generalizer
  have eq := hpat.1.unique_of_conv (qw.1 ▸ (tree''.normal fw).2.2) (hcv.symm.trans hp.image)
  subst p
  have cp : Conv [] q.metaType (final.subst.apply q.generalizer) (bindLams q.args body) :=
    qw.1 ▸ hp.image
  have hpat' : Pattern [] (bindLams q.args body) q.metaType := qw.1 ▸ hpat
  have instances (side : Side) : Generalizes q.metaType (bindLams q.args body)
      (close q.args (side.input q)) := by
    have hq : q ∈ init.problems := List.mem_cons_self
    have hv : init.tracked q.generalizer := Or.inr ⟨q,hq,rfl⟩
    have cv := allSteps.witnessTransport hw scope side q.generalizer hv
    change Conv [] q.generalizer.ty ((final.subst.apply q.generalizer).substFree
      (final.witness side).apply) ((init.witness side).apply q.generalizer) at cv
    rw [show (init.witness side).apply q.generalizer = close q.args (side.input q) from
      init.witness_image side hw q hq,qw.1] at cv
    exact ⟨final.witness side,final.witness_typed side fw,
      (cp.symm.substFree _ (final.witness_typed side fw)).trans cv⟩
  exact ⟨_,hpat',cp,instances .left,instances .right,
    fun u h hl hr => tree''.least fw fscope clashes sat h hl hr⟩

/-- Theorem 3, including the paper's arbitrary initially opened binder
vector, with an actual reachable terminating sequence. -/
theorem theorem_three (q : AUP) (qw : q.wellFormed) (fresh : q.generalizer ∉ q.variables) :
    ∃ (mid final : State) (m n : Nat) (p : Term),
      StepsWith decompositionPhase ⟨[q],[],[]⟩ m mid ∧
      mid.pending = [] ∧ StepsWith mergePhase mid n final ∧ final.terminal ∧
      Pattern [] p q.metaType ∧ Conv [] q.metaType (final.subst.apply q.generalizer) p ∧
      Generalizes q.metaType p (close q.args q.left) ∧
      Generalizes q.metaType p (close q.args q.right) ∧
      ∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) → Generalizes q.metaType u p := by
  have hw := singleton_initial_wellFormed q qw fresh
  obtain ⟨m,n,mid,final,hd,he,hm,_,hf⟩ := (⟨[q],[],[]⟩ : State).two_phase_reachable hw
  obtain ⟨p,hp⟩ := theorem_three_opened_two_phase q qw fresh mid final m n hd he hm hf
  exact ⟨mid,final,m,n,p,hd,he,hm,hf,hp⟩

end Papers.higher_order_pattern_anti_unification
