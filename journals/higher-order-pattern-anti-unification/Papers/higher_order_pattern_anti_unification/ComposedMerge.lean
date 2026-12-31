module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1 and
Theorem 3: transport of the actual composed substitution during Mer.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.MergeTransport

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Closing a function applied to distinct fresh named arguments is its
iterated η expansion, modulo the actual typed conversion. -/
theorem close_apps_eta (vs : List Symbol) (f : Term) (b : Ty)
    (ht : f.typeOf [] = some (arrowVector vs b)) (nd : vs.Nodup)
    (fresh : ∀ v ∈ vs, v ∉ f.freeOccurrences) :
    Conv [] (arrowVector vs b) (close vs (f.apps (vs.map Term.free))) f := by
  induction vs generalizing f with
  | nil => exact .refl ht
  | cons v vs ih =>
    have hn := List.nodup_cons.mp nd
    have hft : (.app f (.free v) : Term).typeOf [] = some (arrowVector vs b) :=
      (Term.typeOf_app_iff [] _ _ _).mpr ⟨v.ty,ht,rfl⟩
    have hf' : ∀ w ∈ vs, w ∉ (Term.app f (.free v)).freeOccurrences := by
      intro w hw
      simp only [Term.freeOccurrences,List.mem_append,List.mem_singleton,not_or]
      exact ⟨fresh w (List.mem_cons_of_mem _ hw),fun eq => hn.1 (eq ▸ hw)⟩
    have cv := ih (Term.app f (.free v)) hft hn.2 hf'
    have ha := (cv.abstract v [] [] rfl).lam
    have e : abstractFree v 0 (.app f (.free v)) = .app (f.shift 0) (.bound 0) := by
      simp only [abstractFree]
      rw [abstract_eq_shift v 0 f (fresh v List.mem_cons_self)]
      simp
    change Conv [] (arrowVector (v :: vs) b) (close (v :: vs) (f.apps ((v :: vs).map Term.free)))
      (.lam v.ty (abstractFree v 0 (.app f (.free v)))) at ha
    rw [e] at ha
    exact ha.trans (.step ha.typed.2 ht (.eta v.ty f))

/-- Closing an unresolved AUP's normalized call is equivalent to its
generalizer, provided the generalizer is not itself a binder argument. -/
theorem AUP.close_call_eta (q : AUP) (hq : q.wellFormed)
    (fresh : q.generalizer ∉ q.args) :
    Conv [] q.generalizer.ty (close q.args q.call) (.free q.generalizer) := by
  rw [hq.1]
  change Conv [] (arrowVector q.args q.result) _ _
  have ht : (Term.free q.generalizer).typeOf [] = some (arrowVector q.args q.result) :=
    congrArg some hq.1
  have ca := (Conv.refl ht).applyEtaSymbols q.args
  have ce := etaExpand_conv [] q.result _ ca.typed.1
  have cv := (ce.trans ca).close q.args
  exact cv.trans (close_apps_eta q.args (.free q.generalizer) q.result ht hq.2.1
    (fun v hv => by
      simp only [Term.freeOccurrences,List.mem_singleton]
      intro eq
      exact fresh (eq ▸ hv)))


theorem AUP.call_occurrences (q : AUP) (v : Symbol) :
    v ∈ q.call.freeOccurrences ↔ v = q.generalizer ∨ v ∈ q.args := by
  unfold AUP.call
  rw [etaExpand_freeOccurrences,Term.freeOccurrences_apps]
  simp only [Term.freeOccurrences,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map]
  constructor
  · rintro (e | ⟨t,⟨w,hw,e⟩,hv⟩)
    · exact Or.inl e
    · subst t
      rw [etaExpand_freeOccurrences,Term.freeOccurrences,List.mem_singleton] at hv
      exact Or.inr (hv ▸ hw)
  · rintro (e | hv)
    · exact Or.inl e
    · exact Or.inr ⟨etaExpand v.ty (.free v),⟨v,hv,rfl⟩,by
        simp [etaExpand_freeOccurrences,Term.freeOccurrences]⟩

/-- The exact singleton image assigned by Mer, expressed using the
existing normalized AUP call and its free-variable renaming. -/
@[expose] def AUP.mergeImage (retained removed : AUP) (f : Symbol → Symbol) : Term :=
  close removed.args (retained.call.renameFree f)

theorem AUP.mergeImage_eq (q r : AUP) (f : Symbol → Symbol)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (fresh : q.generalizer ∉ q.args) :
    q.mergeImage r f = close r.args
      (etaExpand q.result ((Term.free q.generalizer).apps
        (q.args.map fun v => etaExpand (f v).ty (.free (f v))))) := by
  unfold AUP.mergeImage AUP.call
  rw [etaExpand_renameFree]
  congr 2
  rw [Term.renameFree_subst,Term.substFree_apps,Term.substFree,h.fixesOutside _ fresh,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro v hm
  simp only [Function.comp_apply,← Term.renameFree_subst,
    etaExpand_renameFree,h.preservesType,Term.renameFree]

theorem AUP.mergeImage_type (q r : AUP) (f : Symbol → Symbol)
    (hq : q.wellFormed) (hr : r.wellFormed)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (fresh : q.generalizer ∉ q.args) :
    (q.mergeImage r f).typeOf [] = some r.generalizer.ty := by
  rw [q.mergeImage_eq r f h fresh]
  exact mer_image_typed q r f hq hr h

/-- The only possible free symbol in a closed Mer image is its retained
generalizer; all retained argument occurrences were mapped into and
closed over the removed AUP's argument vector. -/
theorem AUP.mergeImage_occurrences (q r : AUP) (f : Symbol → Symbol)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (fresh : q.generalizer ∉ q.args) (v : Symbol)
    (hv : v ∈ (q.mergeImage r f).freeOccurrences) : v = q.generalizer := by
  rw [AUP.mergeImage,freeOccurrences_close_iff,freeOccurrences_rename] at hv
  obtain ⟨w,hw,e⟩ := List.mem_map.mp hv.1
  rcases (q.call_occurrences w).mp hw with he | ha
  · subst w
    exact e.symm.trans (h.fixesOutside _ fresh)
  · exact False.elim (hv.2 (e ▸ h.mapsInto w ha))

theorem Term.renameFree_comp (t : Term) (f g : Symbol → Symbol) :
    (t.renameFree f).renameFree g = t.renameFree (g ∘ f) := by
  induction t with
  | bound i | free i | const i => rfl
  | lam a t ih => simp [Term.renameFree,ih]
  | app f x ihf ihx => simp [Term.renameFree,ihf,ihx]

/-- Composition restricted to the original selected domain: this keeps
all genuinely rigid symbols fixed even when an intermediate domain
overlaps other symbols. -/
@[expose] def composeOn (D : List Symbol) (f g : Symbol → Symbol) : Symbol → Symbol :=
  fun v => if v ∈ D then g (f v) else v

/-- Compose simultaneous pair matchers. The exact freshness premise is
the same range freshness later derived for actual stored pairs. -/
theorem PermutingMatcher.compose_pair
    (q r p : AUP) (f g : Symbol → Symbol)
    (hf : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (hg : PermutingMatcher r.args p.args [(r.left,p.left),(r.right,p.right)] g)
    (fresh : ∀ v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences, v ∉ q.args → v ∉ r.args) :
    PermutingMatcher q.args p.args [(q.left,p.left),(q.right,p.right)] (composeOn q.args f g) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    simp only [composeOn,ite_eq_left hv]
    exact hg.mapsInto _ (hf.mapsInto v hv)
  · intro w hw
    obtain ⟨v,hv,e⟩ := hg.onto w hw
    obtain ⟨u,hu,e'⟩ := hf.onto v hv
    refine ⟨u,hu,?_⟩
    simp [composeOn,hu,e',e]
  · intro x hx y hy he
    simp only [composeOn,ite_eq_left hx,ite_eq_left hy] at he
    exact hf.injectiveOn x hx y hy (hg.injectiveOn _ (hf.mapsInto x hx)
      _ (hf.mapsInto y hy) he)
  · intro v
    by_cases hv : v ∈ q.args
    · simp [composeOn,hv,hg.preservesType,hf.preservesType]
    · simp [composeOn,hv]
  · intro v hv
    simp [composeOn,hv]
  · have e1 : q.left.renameFree f = r.left ∧ q.right.renameFree f = r.right := by
      simpa [Problem.left,Problem.right] using hf.termMatches
    have e2 : r.left.renameFree g = p.left ∧ r.right.renameFree g = p.right := by
      simpa [Problem.left,Problem.right] using hg.termMatches
    have agree (v : Symbol) (hm : v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences) :
        composeOn q.args f g v = (g ∘ f) v := by
      by_cases hv : v ∈ q.args
      · simp [composeOn,hv]
      · simp [composeOn,hv,Function.comp_apply,hf.fixesOutside _ hv,
          hg.fixesOutside _ (fresh v hm hv)]
    have l := renameFree_agrees (composeOn q.args f g) (g ∘ f) q.left
      (fun v hv => agree v (List.mem_append_left _ hv))
    have r := renameFree_agrees (composeOn q.args f g) (g ∘ f) q.right
      (fun v hv => agree v (List.mem_append_right _ hv))
    rw [← Term.renameFree_comp,e1.1,e2.1] at l
    rw [← Term.renameFree_comp,e1.2,e2.2] at r
    simp [Problem.left,Problem.right,l,r]


/-- Substituting one actual closed merge image into another composes their
argument correspondences. The freshness conditions are exactly the
generalizer-versus-arguments disjointness in the state invariant. -/
theorem AUP.mergeImage_subst_compose (p q r : AUP) (g f : Symbol → Symbol)
    (pw : p.wellFormed) (qw : q.wellFormed) (rw : r.wellFormed)
    (hg : PermutingMatcher p.args q.args [(p.left,q.left),(p.right,q.right)] g)
    (hf : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f)
    (hpg : p.generalizer ∉ p.args) (hpq : p.generalizer ∉ q.args)
    (hpr : p.generalizer ∉ r.args) (hqg : q.generalizer ∉ q.args)
    (hqr : q.generalizer ∉ r.args) :
    Conv [] r.generalizer.ty
      ((q.mergeImage r f).substFree (FiniteSubstitution.apply [(q.generalizer,p.mergeImage q g)]))
      (p.mergeImage r (composeOn p.args g f)) := by
  let τ : Substitution := FiniteSubstitution.apply [(q.generalizer,p.mergeImage q g)]
  have hτ := singleton_typed q.generalizer (p.mergeImage q g)
    (p.mergeImage_type q g pw qw hg hpg)
  have fixed : ∀ v ∈ r.args, τ v = .free v := by
    intro v hv
    have ne : q.generalizer ≠ v := fun e => hqr (e ▸ hv)
    simp [τ,FiniteSubstitution.apply,ne]
  have noFree : ∀ v ∈ r.args, ∀ w ∈ (q.call.renameFree f).freeOccurrences,
      w ≠ v → v ∉ (τ w).freeOccurrences := by
    intro v hv w hw ne
    by_cases eq : q.generalizer = w
    · subst w
      intro hm
      have h := p.mergeImage_occurrences q g hg hpg v
        (by simpa [τ,FiniteSubstitution.apply] using hm)
      exact hpr (h ▸ hv)
    · simp [τ,FiniteSubstitution.apply,eq,Term.freeOccurrences,Ne.symm ne]
  have cl := close_subst_closed τ r.args (q.call.renameFree f) hτ fixed noFree
  change Conv [] r.generalizer.ty
    ((close r.args (q.call.renameFree f)).substFree τ) _
  rw [← cl]
  have qt : q.generalizer.ty = arrowVector q.args q.result := qw.1
  have callty := q.call_typed qt
  have renamedTy := (Term.renameFree_typeOf [] f q.call hf.preservesType).trans callty
  have qbody : q.call.renameFree f = etaExpand q.result
      ((Term.free q.generalizer).apps (q.args.map fun v => etaExpand (f v).ty (.free (f v)))) := by
    rw [AUP.call,etaExpand_renameFree]
    congr 1
    rw [Term.renameFree_subst,Term.substFree_apps,Term.substFree,hf.fixesOutside _ hqg,List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply,← Term.renameFree_subst,
      etaExpand_renameFree,hf.preservesType,Term.renameFree]
  rw [qbody]
  let args := q.args.map fun v => etaExpand (f v).ty (.free (f v))
  let raw := (Term.free q.generalizer).apps args
  have rawty : raw.typeOf [] = some q.result := by
    have h := ((Conv.refl (show (Term.free q.generalizer).typeOf [] =
        some (arrowVector (q.args.map f) q.result) by
        rw [arrowVector_map _ _ _ hf.preservesType]; exact congrArg
          some qt)).applyEtaSymbols (q.args.map f)).typed.1
    simpa [raw,args,List.map_map,Function.comp_def] using h
  have cv1 := (etaExpand_conv [] q.result raw rawty).substFree τ hτ
  have em : args.map (Term.substFree τ) = args := by
    unfold args
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact etaExpand_fixed τ (f v) (fixed _ (hf.mapsInto v hv))
  have ev : τ q.generalizer = p.mergeImage q g := by simp [τ,FiniteSubstitution.apply]
  have cv2 := close_apply_eta_renamed q.args (p.call.renameFree g) q.result
    (by
      rw [Term.renameFree_typeOf [] g p.call hg.preservesType,← mer_results_equal p q g pw qw hg]
      exact p.call_typed pw.1)
    f hf.preservesType hf.fixesOutside
  change Conv [] q.result ((p.mergeImage q g).apps args) ((p.call.renameFree g).renameFree f) at cv2
  unfold raw at cv1
  rw [Term.substFree_apps,Term.substFree,ev,em] at cv1
  have cv3 := (cv1.trans cv2).close r.args
  have eq : (p.call.renameFree g).renameFree f =
      p.call.renameFree (composeOn p.args g f) := by
    rw [Term.renameFree_comp]
    apply renameFree_agrees
    intro v hv
    rcases (p.call_occurrences v).mp hv with e | ha
    · subst v
      simp [composeOn,hpg,Function.comp_apply,hg.fixesOutside _ hpg,hf.fixesOutside _ hpq]
    · simp [composeOn,ha,Function.comp_apply]
  rw [eq] at cv3
  rw [rw.1]
  change Conv [] (arrowVector r.args r.result) _ _
  rw [← mer_results_equal q r f qw rw hf]
  exact cv3


theorem AUP.selfMatcher (q : AUP) :
    PermutingMatcher q.args q.args [(q.left,q.left),(q.right,q.right)] id := by
  refine ⟨fun _ h => h,fun v hv => ⟨v,hv,rfl⟩,fun _ _ _ _ h => h,
    fun _ => rfl,fun _ _ => rfl,?_⟩
  simp [Problem.left,Problem.right,renameFree_id]

private theorem no_gen_arg (st : State) (hw : st.wellFormed) (q r : AUP)
    (hq : q ∈ st.store) (hr : r ∈ st.store) : q.generalizer ∉ r.args := by
  intro hm
  exact hw.2.2.1 q (List.mem_append_right _ hq) r (List.mem_append_right _ hr)
    (List.mem_append_left _ (List.mem_append_left _ hm))

private theorem nodup_map_inj {α β : Type} (f : α → β) (xs : List α)
    (nd : (xs.map f).Nodup) (u v : α) (hu : u ∈ xs) (hv : v ∈ xs)
    (eq : f u = f v) : u = v := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hu with eu | hu'
    · subst u
      rcases List.mem_cons.mp hv with ev | hv'
      · exact ev.symm
      · exact False.elim (hn.1 (List.mem_map.mpr ⟨v,hv',eq.symm⟩))
    · rcases List.mem_cons.mp hv with ev | hv'
      · subst v
        exact False.elim (hn.1 (List.mem_map.mpr ⟨u,hu',eq⟩))
      · exact ih hn.2 hu' hv'

private theorem store_gen_inj (st : State) (hw : st.wellFormed) (q r : AUP)
    (hq : q ∈ st.store) (hr : r ∈ st.store) (he : q.generalizer = r.generalizer) :
    q = r :=
  nodup_map_inj AUP.generalizer st.problems hw.2.1 q r
    (List.mem_append_right _ hq) (List.mem_append_right _ hr) he

/-- Composed merge substitutions transport an original disagreement's
generalizer to the current representative under one valid matcher. This
uses the actual composition in Step.mer, rather than merely tracking
abstract key equality. -/
theorem StepsWith.merge_image_transport {st final : State} {n : Nat}
    (h : StepsWith mergePhase st n final) (base : State)
    (bw : base.wellFormed) (bs : base.scoped)
    (orig : AUP) (ho : orig ∈ base.store)
    (sub : ∀ p ∈ st.store, p ∈ base.store)
    (rep : AUP) (hr : rep ∈ st.store) (f : Symbol → Symbol)
    (hf : PermutingMatcher rep.args orig.args [(rep.left,orig.left),(rep.right,orig.right)] f)
    (cv : Conv [] orig.generalizer.ty (st.subst.apply orig.generalizer) (rep.mergeImage orig f)) :
    ∃ last, last ∈ final.store ∧ (∃ g,
      PermutingMatcher last.args orig.args [(last.left,orig.left),(last.right,orig.right)] g ∧
      Conv [] orig.generalizer.ty (final.subst.apply orig.generalizer)
        (last.mergeImage orig g)) := by
  induction h generalizing rep f with
  | refl => exact ⟨rep,hr,f,hf,cv⟩
  | @cons st next final n step phase tailSteps ih =>
    cases step with
    | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | abs q rest a b t s v X wf hp ty l r vty fr xty =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | sol q rest Y b wf hp ty clash fr yty =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | mer q r rest g wf hp mat =>
      have hq : q ∈ st.store := hp.mem_iff.mpr List.mem_cons_self
      have hr' : r ∈ st.store := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
      have bq := sub q hq
      have br := sub r hr'
      have brep := sub rep hr
      have sub' : ∀ p ∈ q :: rest, p ∈ base.store := by
        intro p hm
        apply sub p
        rcases List.mem_cons.mp hm with e | hm
        · exact e ▸ hq
        · exact hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have qw := bw.1 q (List.mem_append_right _ bq)
      have rw := bw.1 r (List.mem_append_right _ br)
      have ow := bw.1 orig (List.mem_append_right _ ho)
      have hqg := no_gen_arg base bw q q bq bq
      let rhs := q.mergeImage r g
      let τ : Substitution := FiniteSubstitution.apply [(r.generalizer,rhs)]
      have hτ := singleton_typed r.generalizer rhs (q.mergeImage_type r g qw rw mat hqg)
      have cv' := cv.substFree τ hτ
      have eq := q.mergeImage_eq r g mat hqg
      have cv'' : Conv [] orig.generalizer.ty
          ((st.subst.comp [(r.generalizer,rhs)]).apply orig.generalizer)
          ((rep.mergeImage orig f).substFree τ) := by
        rw [FiniteSubstitution.comp_apply,Substitution.comp]
        exact cv'
      have cv' := cv''
      dsimp only [rhs] at cv'
      rw [eq] at cv'
      by_cases e : rep = r
      · subst rep
        have comp := PermutingMatcher.compose_pair q r orig g f mat hf
          (store_range_fresh base bs q r bq br)
        have img := AUP.mergeImage_subst_compose q r orig g f qw rw ow mat hf hqg
          (no_gen_arg base bw q r bq br) (no_gen_arg base bw q orig bq ho)
          (no_gen_arg base bw r r br br) (no_gen_arg base bw r orig br ho)
        exact ih sub' q List.mem_cons_self _ comp (cv'.trans img)
      · have hm : rep ∈ q :: rest := by
          rcases List.mem_cons.mp (hp.mem_iff.mp hr) with he | hm
          · exact List.mem_cons.mpr (Or.inl he)
          · rcases List.mem_cons.mp hm with he | hm
            · exact False.elim (e he)
            · exact List.mem_cons_of_mem _ hm
        have ne : r.generalizer ≠ rep.generalizer :=
          fun he => e (store_gen_inj base bw r rep br brep he).symm
        have fixed : (rep.mergeImage orig f).substFree τ = rep.mergeImage orig f := by
          calc
            _ = (rep.mergeImage orig f).substFree Term.free := by
              apply Term.substFree_agrees
              intro v hv
              have he := rep.mergeImage_occurrences orig f hf
                (no_gen_arg base bw rep rep brep brep) v hv
              subst v
              simp [τ,FiniteSubstitution.apply,ne]
            _ = _ := Term.substFree_id _
        rw [fixed] at cv'
        exact ih sub' rep hm f hf cv'

/-- For an actual merge-only derivation starting with unresolved active
generalizers, each original stored generalizer's final substitution
image is equivalent to the canonical retained representative's mapped
call. The representative is unique whenever the final state is saturated. -/
theorem merge_image_exists {mid final : State} {n : Nat}
    (h : StepsWith mergePhase mid n final) (hw : mid.wellFormed) (hs : mid.scoped)
    (ha : mid.activeFixed) (q : AUP) (hq : q ∈ mid.store) :
    ∃ last, last ∈ final.store ∧ (∃ g,
      PermutingMatcher last.args q.args [(last.left,q.left),(last.right,q.right)] g ∧
      Conv [] q.generalizer.ty (final.subst.apply q.generalizer) (last.mergeImage q g)) := by
  have cv := (q.close_call_eta (hw.1 q (List.mem_append_right _ hq))
    (no_gen_arg mid hw q q hq hq)).symm
  rw [← ha q (List.mem_append_right _ hq)] at cv
  have e : q.mergeImage q id = close q.args q.call := by
    simp [AUP.mergeImage,renameFree_id]
  rw [← e] at cv
  exact h.merge_image_transport mid hw hs q hq (fun _ hp => hp) q hq id q.selfMatcher cv

end Papers.higher_order_pattern_anti_unification
