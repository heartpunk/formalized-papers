module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1
and Theorem 2(a), rule substitution images.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/

public import Papers.higher_order_pattern_anti_unification.ClosurePatterns
public import Papers.higher_order_pattern_anti_unification.Transport

public section

namespace Papers.higher_order_pattern_anti_unification

theorem abstractAll_typeOf (vs : List Symbol) (t : Term) (Γ : Context) :
    (abstractAll vs t).typeOf (binderTypes vs ++ Γ) = t.typeOf Γ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [binderTypes_cons,List.append_assoc]
    change (abstractFree v vs.length (abstractAll vs t)).typeOf
      (binderTypes vs ++ v.ty :: Γ) = _
    have e := abstract_typeOf v (binderTypes vs) Γ (abstractAll vs t)
    have len : (binderTypes vs).length = vs.length := by simp [binderTypes]
    rw [len] at e
    rw [e,ih]

theorem rigid_abstractedHead (vs : List Symbol) (h : Term)
    (hr : RigidHead vs h) (a : Ty) (ty : h.typeOf [] = some a) :
    Neutral (binderTypes vs) (abstractAll vs h) a ∧
      Rigid (abstractAll vs h) ∧ PatternShape (binderTypes vs) (abstractAll vs h) := by
  cases h with
  | const c =>
    rw [abstractAll_const]
    have e : c.ty = a := Option.some.inj ty
    subst a
    exact ⟨.const _ _,.const _,.const _ _⟩
  | free v =>
    have hv : v ∈ vs := hr
    rw [abstractAll_free_bound vs v hv]
    have e : v.ty = a := Option.some.inj ty
    subst a
    exact ⟨.bound (binderIndex_typed vs v hv),.bound _,.bound _ _⟩
  | bound i | lam _ _ | app _ _ => exact False.elim hr

theorem neutralRigidApps (Γ : Context) (cs : List AUP) (f : Term) (g : AUP → Term) (b : Ty)
    (hn : Neutral Γ f ((cs.map AUP.result).foldr Ty.arr b))
    (hr : Rigid f) (hs : PatternShape Γ f)
    (hc : ∀ c ∈ cs, Pattern Γ (g c) c.result) :
    Neutral Γ (f.apps (cs.map g)) b ∧
      Rigid (f.apps (cs.map g)) ∧ PatternShape Γ (f.apps (cs.map g)) := by
  induction cs generalizing f with
  | nil => exact ⟨hn,hr,hs⟩
  | cons c cs ih =>
    have h := hc c (by simp)
    exact ih (.app f (g c)) (.app hn h.1) (.app hr) (.app hr hs h.2)
      (fun c hm => hc c (by simp [hm]))

theorem dec_image_pattern (q : AUP) (cs : List AUP) (h : Term) (ts ss : List Term)
    (hq : q.wellFormed) (hl : q.left = h.apps ts) (hc : DecChildren q ts ss cs)
    (hr : RigidHead q.args h) (b : String) (hb : q.result = .base b)
    (fresh : ∀ c ∈ cs, c.generalizer ∉ q.args) :
    Pattern [] (close q.args (h.apps (cs.map AUP.call))) q.generalizer.ty := by
  have hty := dec_body_typed q cs h ts ss hq hl hc
  rw [hb] at hty
  have ha : (cs.map AUP.call).map (Term.typeOf []) = (cs.map AUP.result).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro c hm
    exact c.call_typed (hc.typed c hm).1
  have hhead := apps_head_type [] h _ _ (.base b) ha hty
  have hh := rigid_abstractedHead q.args h hr _ hhead
  have hcs : ∀ c ∈ cs, Pattern (binderTypes q.args) (abstractAll q.args c.call) c.result := by
    intro c hm
    exact abstractedCall_pattern q.args c (fresh c hm) (hc.typed c hm).2.1
      (fun v hv => hc.args c hm ▸ hv) (hc.typed c hm).1
  have hbody := neutralRigidApps (binderTypes q.args) cs _ _ (.base b) hh.1 hh.2.1 hh.2.2 hcs
  rw [close_bindLams,hq.1]
  change Pattern [] _ (arrowVector q.args q.result)
  rw [hb]
  apply Pattern.bindLams
  simp only [List.append_nil,abstractAll_apps,List.map_map]
  exact ⟨.base hbody.1,hbody.2.2⟩

theorem abs_image_pattern (q : AUP) (v X : Symbol) (a b : Ty) (t s : Term)
    (hq : q.wellFormed) (ty : q.result = .arr a b) (vty : v.ty = a)
    (Xty : X.ty = (absChild q v X b t s).metaType)
    (hl : q.left = .lam a t) (hr : q.right = .lam a s)
    (vfresh : v ∉ q.args) (Xfresh : X ∉ q.args ++ [v]) :
    Pattern [] (close (q.args ++ [v]) (absChild q v X b t s).call) q.generalizer.ty := by
  have hc := absChild_wellFormed q v X a b t s hq ty hl hr vty vfresh Xty
  have p := closedCall_pattern (q.args ++ [v]) (absChild q v X b t s)
    Xfresh hc.2.1 (fun _ hx => hx) Xty
  rw [hq.1]
  change Pattern [] _ (arrowVector q.args q.result)
  rw [ty,← vty]
  rw [arrowVector_append] at p
  exact p

theorem sol_image_pattern (q : AUP) (Y : Symbol) (hq : q.wellFormed)
    (Yty : Y.ty = (solChild q Y).metaType) (fresh : Y ∉ q.args) :
    Pattern [] (close q.args (solChild q Y).call) q.generalizer.ty := by
  have hc := solChild_wellFormed q Y hq Yty
  rw [hq.1]
  exact closedCall_pattern q.args (solChild q Y) fresh hc.2.1
    (fun v hv => (List.mem_filter.mp hv).1) Yty


theorem matcher_map_nodup (D R : List Symbol) (P : Problem) (f : Symbol → Symbol)
    (h : PermutingMatcher D R P f) (nd : D.Nodup) : (D.map f).Nodup := by
  suffices aux : ∀ xs : List Symbol, xs.Nodup → (∀ x ∈ xs, x ∈ D) → (xs.map f).Nodup by
    exact aux D nd (fun _ hx => hx)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro nd sub
    have hn := List.nodup_cons.mp nd
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2 (fun u hu => sub u (by simp [hu]))⟩
    intro hm
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hm
    have e' := h.injectiveOn y (sub y (by simp [hy])) x (sub x (by simp)) e
    exact hn.1 (e' ▸ hy)

theorem mer_image_pattern (q r : AUP) (f : Symbol → Symbol)
    (hq : q.wellFormed) (hr : r.wellFormed)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (fresh : q.generalizer ∉ r.args) :
    Pattern [] (close r.args (etaExpand q.result ((Term.free q.generalizer).apps
      (q.args.map fun v => etaExpand (f v).ty (.free (f v)))))) r.generalizer.ty := by
  let p : AUP := ⟨q.generalizer,q.args.map f,q.left,q.right,q.result⟩
  have nd : p.args.Nodup := matcher_map_nodup _ _ _ _ h hq.2.1
  have sub : ∀ v ∈ p.args, v ∈ r.args := by
    intro v hv
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
    exact e ▸ h.mapsInto x hx
  have pty : p.generalizer.ty = arrowVector p.args p.result := by
    change q.generalizer.ty = arrowVector (q.args.map f) q.result
    rw [arrowVector_map _ _ _ h.preservesType]
    exact hq.1
  have hp := closedCall_pattern r.args p fresh nd sub pty
  rw [hr.1]
  change Pattern [] _ (arrowVector r.args r.result)
  rw [← mer_results_equal q r f hq hr h]
  simpa [p,AUP.call,List.map_map,Function.comp_def] using hp

private theorem pending_mem {st : State} {q : AUP} {rest : List AUP}
    (h : st.pending.Perm (q :: rest)) : q ∈ st.problems :=
  List.mem_append_left _ (h.mem_iff.mpr List.mem_cons_self)

private theorem store_mem {st : State} {q r : AUP} {rest : List AUP}
    (h : st.store.Perm (q :: r :: rest)) :
    q ∈ st.problems ∧ r ∈ st.problems :=
  ⟨List.mem_append_right _ (h.mem_iff.mpr List.mem_cons_self),
   List.mem_append_right _ (h.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))⟩

private theorem fresh_not_arg {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) : v ∉ q.args := by
  intro hm
  apply h.2 v hv
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ hm))⟩

/-- Each actual step composes the current substitution with a singleton
whose image is a well-typed eta-long Miller pattern. -/
theorem Step.deltaPattern {st st' : State} (h : Step st st') :
    ∃ v rhs, st'.subst = st.subst.comp [(v,rhs)] ∧ Pattern [] rhs v.ty := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    refine ⟨q.generalizer,_,rfl,dec_image_pattern q cs head ts ss
      (wf.1 q (pending_mem hp)) l child rigid b ty ?_⟩
    intro c hm
    exact fresh_not_arg fr (List.mem_map.mpr ⟨c,hm,rfl⟩) q (pending_mem hp)
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    have hv := fresh_not_arg fr (v := v) (by simp) q (pending_mem hp)
    have hX := fresh_not_arg fr (v := X) (by simp) q (pending_mem hp)
    have ne : v ≠ X := by
      intro eq
      have hn := (List.nodup_cons.mp fr.1).1
      exact hn (by simp [eq])
    refine ⟨q.generalizer,_,rfl,abs_image_pattern q v X a b t s
      (wf.1 q (pending_mem hp)) ty vty xty l r hv ?_⟩
    simp [hX,Ne.symm ne]
  | sol q rest Y b wf hp ty clash fr yty =>
    exact ⟨q.generalizer,_,rfl,sol_image_pattern q Y (wf.1 q (pending_mem hp)) yty
      (fresh_not_arg fr (by simp) q (pending_mem hp))⟩
  | mer q r rest f wf hp mat =>
    have ⟨hq,hr⟩ := store_mem hp
    exact ⟨r.generalizer,_,rfl,mer_image_pattern q r f (wf.1 q hq) (wf.1 r hr) mat
      (fun hm => wf.2.2.1 q hq r hr (List.mem_append_left _ (List.mem_append_left _ hm)))⟩


/-- Pointwise existential normal representatives avoid choosing an infinite
family of witnesses: each desired image is normalized independently. -/
@[expose] def State.patternRepresentatives (st : State) : Prop :=
  ∀ v, ∃ p, Pattern [] p v.ty ∧ Conv [] v.ty (st.subst.apply v) p

/-- Singleton substitution whose unchanged symbols are represented by their normal η-expansions. -/
@[expose] def normalizedSingleton (v : Symbol) (rhs : Term) : Substitution :=
  fun w => if v = w then rhs else etaExpand w.ty (.free w)

theorem normalizedSingleton_pattern (v : Symbol) (rhs : Term) (h : Pattern [] rhs v.ty) :
    ∀ w, Pattern [] (normalizedSingleton v rhs w) w.ty := by
  intro w
  by_cases e : v = w
  · subst w
    simpa [normalizedSingleton] using h
  · simpa [normalizedSingleton,e] using etaExpand_free_pattern w

theorem normalizedSingleton_conv (v : Symbol) (rhs : Term) (h : Pattern [] rhs v.ty) :
    ∀ w, Conv [] w.ty (FiniteSubstitution.apply [(v,rhs)] w) (normalizedSingleton v rhs w) := by
  intro w
  by_cases e : v = w
  · subst w
    simpa [normalizedSingleton,FiniteSubstitution.apply,List.find?_cons] using
      (Conv.refl h.1.hasType)
  · have hc := (etaExpand_conv [] w.ty (.free w) (by rfl)).symm
    simpa [normalizedSingleton,FiniteSubstitution.apply,e] using hc

theorem Step.preservesPatternRepresentatives {st st' : State} (h : Step st st')
    (hs : st.patternRepresentatives) : st'.patternRepresentatives := by
  obtain ⟨v,rhs,eq,hpattern⟩ := h.deltaPattern
  let θ : FiniteSubstitution := [(v,rhs)]
  let τ := normalizedSingleton v rhs
  have ht := singleton_typed v rhs hpattern.1.hasType
  have hp := normalizedSingleton_pattern v rhs hpattern
  have ht' : ∀ w, (τ w).typeOf [] = some w.ty := fun w => (hp w).1.hasType
  intro w
  obtain ⟨p,pp,cv⟩ := hs w
  obtain ⟨u,up,cu⟩ := pattern_substitution τ hp pp
  refine ⟨u,up,?_⟩
  rw [eq,FiniteSubstitution.comp_apply]
  change Conv [] w.ty ((st.subst.apply w).substFree θ.apply) u
  exact (cv.substFree θ.apply ht).trans
    ((p.substFree_convOn [] w.ty pp.1.hasType θ.apply τ ht ht'
      (fun v _ => normalizedSingleton_conv _ _ hpattern v)).trans cu)

theorem Steps.preservesPatternRepresentatives {st final : State} {n : Nat}
    (h : Steps st n final) (hs : st.patternRepresentatives) :
    final.patternRepresentatives := by
  induction h with
  | refl => exact hs
  | cons h _ ih => exact ih (h.preservesPatternRepresentatives hs)

theorem initial_patternRepresentatives (X : Symbol) (a : Ty) (t s : Term) :
    (initialState X a t s).patternRepresentatives := by
  intro w
  exact ⟨_,etaExpand_free_pattern w,(etaExpand_conv [] w.ty (.free w) rfl).symm⟩

/-- Theorem 2(a), interpreted modulo typed βη, because the rule system
stores raw composed substitution representatives. -/
theorem theorem_two_pattern (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (final : State) (n : Nat)
    (h : Steps (initialState X a t s) n final) :
    ∃ p, Pattern [] p a ∧ Conv [] a (final.subst.apply X) p := by
  rw [← Xty]
  exact h.preservesPatternRepresentatives (initial_patternRepresentatives X a t s) X

/-- Theorem 2: each finite derivation's initial substitution image has
an η-long Miller pattern representative, and both source terms are its
instances. In particular this holds at any terminal derivation. -/
theorem theorem_two (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences)
    (final : State) (n : Nat) (h : Steps (initialState X a t s) n final) :
    ∃ p, Pattern [] p a ∧ Conv [] a (final.subst.apply X) p ∧
      Generalizes a p t ∧ Generalizes a p s := by
  obtain ⟨p,hp,cv⟩ := theorem_two_pattern X a t s Xty final n h
  obtain ⟨hl,hr⟩ := theorem_two_instances X a t s Xty ht hs ft fs final n h
  have trans_to {u : Term} (hu : Generalizes a (final.subst.apply X) u) : Generalizes a p u := by
    obtain ⟨σ,hσ,hc⟩ := hu
    exact ⟨σ,hσ,(cv.symm.substFree σ.apply hσ).trans hc⟩
  exact ⟨p,hp,cv,trans_to hl,trans_to hr⟩

end Papers.higher_order_pattern_anti_unification
