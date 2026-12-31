module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1,
preservation of well-formed states. https://doi.org/10.1007/s10817-016-9383-3
(CC BY 4.0). Independent proofs for the chosen de Bruijn representation.
-/

public import Papers.higher_order_pattern_anti_unification.Instantiation

public section

namespace Papers.higher_order_pattern_anti_unification

private theorem open_neutral_bound (pre post : Context) (v : Symbol) (i : Nat) (a : Ty)
    (h : (pre ++ v.ty :: post)[i]? = some a) :
    Neutral (pre ++ post) (openAt v pre.length (.bound i)) a := by
  by_cases hi : i < pre.length
  · rw [List.getElem?_append_left hi] at h
    simp only [openAt, ite_eq_left hi]
    exact .bound ((List.getElem?_append_left hi).trans h)
  · by_cases he : i = pre.length
    · subst i
      rw [List.getElem?_append_right (by omega)] at h
      simp at h
      subst a
      simp only [openAt, Nat.lt_irrefl, ↓reduceIte]
      exact .free _ _
    · rw [List.getElem?_append_right (by omega)] at h
      have e : i - pre.length = (i - 1 - pre.length) + 1 := by omega
      rw [e, List.getElem?_cons_succ] at h
      simp only [openAt, ite_eq_right hi, ite_eq_right he]
      exact .bound ((List.getElem?_append_right (by omega)).trans h)

/-- Opening a distinguished binder with a free symbol of matching type
preserves the long-normal/neutral judgments. This is the operation in Abs,
not arbitrary substitution of a term for the binder. -/
theorem LongNormal.openFresh {Γ : Context} {t : Term} {a : Ty} (h : LongNormal Γ t a) :
    ∀ (pre post : Context) (v : Symbol), Γ = pre ++ v.ty :: post →
      LongNormal (pre ++ post) (openAt v pre.length t) a :=
  LongNormal.rec
    (motive_1 := fun Γ t a _ => ∀ (pre post : Context) (v : Symbol),
      Γ = pre ++ v.ty :: post → LongNormal (pre ++ post) (openAt v pre.length t) a)
    (motive_2 := fun Γ t a _ => ∀ (pre post : Context) (v : Symbol),
      Γ = pre ++ v.ty :: post → Neutral (pre ++ post) (openAt v pre.length t) a)
    (fun _ ih pre post v h => .base (ih pre post v h))
    (fun _ ih pre post v h => by
      apply LongNormal.lam
      exact ih (_ :: pre) post v (congrArg (List.cons _) h))
    (fun he pre post v h => by subst_vars; exact open_neutral_bound pre post v _ _ he)
    (fun _ _ pre post _ _ => .free (pre ++ post) _)
    (fun _ _ pre post _ _ => .const (pre ++ post) _)
    (fun _ _ ihf ihx pre post v h => .app (ihf pre post v h) (ihx pre post v h))
    h

private theorem nodup_append_singleton (xs : List Symbol) (v : Symbol)
    (nd : xs.Nodup) (fresh : v ∉ xs) : (xs ++ [v]).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hd (fun hm => fresh (List.mem_cons_of_mem _ hm))⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hn, fun e => fresh (e ▸ List.mem_cons_self)⟩

theorem absChild_wellFormed (q : AUP) (v X : Symbol) (a b : Ty) (t s : Term)
    (hq : q.wellFormed) (ty : q.result = .arr a b)
    (hl : q.left = .lam a t) (hr : q.right = .lam a s)
    (vty : v.ty = a) (vfresh : v ∉ q.args)
    (Xty : X.ty = (absChild q v X b t s).metaType) :
    (absChild q v X b t s).wellFormed := by
  refine ⟨Xty, ?_, ?_, ?_⟩
  · change (q.args ++ [v]).Nodup
    exact nodup_append_singleton q.args v hq.2.1 vfresh
  · have h := hq.2.2.1
    rw [hl,ty] at h
    cases h with
    | lam hn =>
      exact hn.openFresh [] [] v (by simp [vty])
  · have h := hq.2.2.2
    rw [hr,ty] at h
    cases h with
    | lam hn =>
      exact hn.openFresh [] [] v (by simp [vty])


theorem nodup_filter_symbol (xs : List Symbol) (p : Symbol → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    cases e : p x with
    | false => simpa [e] using ih hd
    | true =>
      simp only [List.filter_cons, e, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hn (List.mem_filter.mp hm).1, ih hd⟩

theorem solChild_wellFormed (q : AUP) (Y : Symbol) (hq : q.wellFormed)
    (Yty : Y.ty = (solChild q Y).metaType) : (solChild q Y).wellFormed :=
  ⟨Yty, nodup_filter_symbol q.args _ hq.2.1, hq.2.2⟩

theorem Term.typeOf_apps_congr (Γ : Context) (f g : Term) (xs ys : List Term)
    (hf : f.typeOf Γ = g.typeOf Γ)
    (ha : xs.map (Term.typeOf Γ) = ys.map (Term.typeOf Γ)) :
    (f.apps xs).typeOf Γ = (g.apps ys).typeOf Γ := by
  induction xs generalizing ys f g with
  | nil => cases ys <;> simp_all [Term.apps]
  | cons x xs ih =>
    cases ys with
    | nil => simp at ha
    | cons y ys =>
      obtain ⟨hxy,ht⟩ := List.cons.inj ha
      change ((Term.app f x).apps xs).typeOf Γ = ((Term.app g y).apps ys).typeOf Γ
      apply ih
      · simp only [Term.typeOf, hf, hxy]
      · exact ht

theorem dec_body_typed (q : AUP) (cs : List AUP) (h : Term) (ts ss : List Term)
    (hq : q.wellFormed) (hl : q.left = h.apps ts) (hc : DecChildren q ts ss cs) :
    (h.apps (cs.map AUP.call)).typeOf [] = some q.result := by
  have e : (cs.map AUP.call).map (Term.typeOf []) = ts.map (Term.typeOf []) := by
    rw [← hc.lefts, List.map_map, List.map_map]
    apply List.map_congr_left
    intro c hc'
    exact (c.call_typed (hc.typed c hc').1).trans ((hc.typed c hc').2.2.1.hasType.symm)
  rw [Term.typeOf_apps_congr [] h h (cs.map AUP.call) ts rfl e, ← hl]
  exact hq.2.2.1.hasType

theorem dec_image_typed (q : AUP) (cs : List AUP) (h : Term) (ts ss : List Term)
    (hq : q.wellFormed) (hl : q.left = h.apps ts) (hc : DecChildren q ts ss cs) :
    (close q.args (h.apps (cs.map AUP.call))).typeOf [] = some q.generalizer.ty := by
  rw [hq.1]
  exact close_typeOf q.args _ q.result (dec_body_typed q cs h ts ss hq hl hc)

theorem arrowVector_append (xs ys : List Symbol) (a : Ty) :
    arrowVector (xs ++ ys) a = arrowVector xs (arrowVector ys a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [arrowVector, List.foldr_append]

theorem abs_image_typed (q : AUP) (v X : Symbol) (a b : Ty) (t s : Term)
    (hq : q.wellFormed) (ty : q.result = .arr a b)
    (vty : v.ty = a) (Xty : X.ty = (absChild q v X b t s).metaType) :
    (close (q.args ++ [v]) (absChild q v X b t s).call).typeOf [] =
      some q.generalizer.ty := by
  have h := close_typeOf (q.args ++ [v]) (absChild q v X b t s).call b
    ((absChild q v X b t s).call_typed Xty)
  rw [arrowVector_append] at h
  rw [hq.1]
  change _ = some (arrowVector q.args q.result)
  rw [ty, ← vty]
  exact h

theorem sol_image_typed (q : AUP) (Y : Symbol) (hq : q.wellFormed)
    (Yty : Y.ty = (solChild q Y).metaType) :
    (close q.args (solChild q Y).call).typeOf [] = some q.generalizer.ty := by
  rw [hq.1]
  exact close_typeOf q.args _ q.result ((solChild q Y).call_typed Yty)

theorem Term.renameFree_subst (f : Symbol → Symbol) (t : Term) :
    t.renameFree f = t.substFree (fun x => Term.free (f x)) := by
  induction t with
  | bound i | free i | const i => rfl
  | lam a t ih =>
    simp only [Term.renameFree, Term.substFree]
    rw [ih]
    rfl
  | app h x ihh ihx => simp [Term.renameFree, Term.substFree, ihh, ihx]

theorem Term.renameFree_typeOf (Γ : Context) (f : Symbol → Symbol) (t : Term)
    (h : ∀ x, (f x).ty = x.ty) : (t.renameFree f).typeOf Γ = t.typeOf Γ := by
  rw [Term.renameFree_subst]
  exact t.typeOf_substFree Γ _ (fun x => congrArg some (h x))

theorem arrowVector_map (xs : List Symbol) (a : Ty) (f : Symbol → Symbol)
    (ty : ∀ x, (f x).ty = x.ty) :
    arrowVector (xs.map f) a = arrowVector xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change .arr (f x).ty (arrowVector (xs.map f) a) = Ty.arr x.ty (arrowVector xs a)
    rw [ty, ih]

theorem mer_results_equal (q r : AUP) (f : Symbol → Symbol)
    (hq : q.wellFormed) (hr : r.wellFormed)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f) :
    q.result = r.result := by
  have e : q.left.renameFree f = r.left := by
    have he : q.left.renameFree f = r.left ∧ q.right.renameFree f = r.right := by
      simpa [Problem.left, Problem.right] using h.termMatches
    exact he.1
  have he := congrArg (Term.typeOf []) e
  rw [Term.renameFree_typeOf [] f q.left h.preservesType, hq.2.2.1.hasType, hr.2.2.1.hasType] at he
  exact Option.some.inj he

theorem mer_image_typed (q r : AUP) (f : Symbol → Symbol)
    (hq : q.wellFormed) (hr : r.wellFormed)
    (h : PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f) :
    (close r.args (etaExpand q.result ((Term.free q.generalizer).apps
      (q.args.map fun v => etaExpand (f v).ty (.free (f v)))))).typeOf [] =
      some r.generalizer.ty := by
  have ht : (Term.free q.generalizer).typeOf [] = some (arrowVector (q.args.map f) q.result) := by
    rw [arrowVector_map q.args q.result f h.preservesType]
    exact congrArg some hq.1
  have hbody := ((Conv.refl ht).applyEtaSymbols (q.args.map f)).typed.1
  rw [List.map_map] at hbody
  have he := (etaExpand_conv [] q.result _ hbody).typed.1
  rw [hr.1]
  change _ = some (arrowVector r.args r.result)
  rw [← mer_results_equal q r f hq hr h]
  exact close_typeOf r.args _ q.result he

theorem singleton_typed (v : Symbol) (t : Term) (ht : t.typeOf [] = some v.ty) :
    ∀ w : Symbol, (FiniteSubstitution.apply [(v,t)] w).typeOf [] = some w.ty := by
  intro w
  by_cases h : v = w
  · subst w
    simpa [FiniteSubstitution.apply, List.find?_cons] using ht
  · simp [FiniteSubstitution.apply, h, Term.typeOf]

theorem finite_comp_typed (σ τ : FiniteSubstitution)
    (hσ : ∀ v, (σ.apply v).typeOf [] = some v.ty)
    (hτ : ∀ v, (τ.apply v).typeOf [] = some v.ty) :
    ∀ v, ((σ.comp τ).apply v).typeOf [] = some v.ty := by
  intro v
  rw [FiniteSubstitution.comp_apply, Substitution.comp]
  exact ((σ.apply v).typeOf_substFree [] τ.apply hτ).trans (hσ v)


private theorem move_cons {α : Type} (xs ys : List α) (x : α) :
    (xs ++ x :: ys).Perm (x :: (xs ++ ys)) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact (ih.cons a).trans (.swap x a _)

/-- This private factor is exactly the first three existing state
invariants, without the independent substitution and store conditions. -/
private structure ProblemInvariant (ps : List AUP) : Prop where
  typed : ∀ q ∈ ps, q.wellFormed
  unique : (ps.map AUP.generalizer).Nodup
  avoid : ∀ q ∈ ps, ∀ r ∈ ps, q.generalizer ∉ r.variables

private theorem ProblemInvariant.of_state (st : State) (h : st.wellFormed) :
    ProblemInvariant st.problems := ⟨h.1,h.2.1,h.2.2.1⟩

private theorem ProblemInvariant.perm {ps qs : List AUP}
    (h : ProblemInvariant ps) (p : ps.Perm qs) : ProblemInvariant qs :=
  ⟨fun q hq => h.typed q (p.mem_iff.mpr hq),
   (p.map AUP.generalizer).nodup_iff.mp h.unique,
   fun q hq r hr => h.avoid q (p.mem_iff.mpr hq) r (p.mem_iff.mpr hr)⟩

/-- The common finite-collection update lemma: remove a single AUP, keep
all others, and install newly generated AUPs. The premises only concern
the genuinely new AUP variables, not the desired invariant of the result. -/
private theorem ProblemInvariant.replace {old kept added : List AUP} {q : AUP}
    (h : ProblemInvariant old) (p : old.Perm (q :: kept))
    (freshTyped : ∀ r ∈ added, r.wellFormed)
    (freshUnique : (added.map AUP.generalizer).Nodup)
    (freshOld : ∀ r ∈ added, ∀ s ∈ old,
      r.generalizer ≠ s.generalizer ∧ r.generalizer ∉ s.variables)
    (oldFresh : ∀ r ∈ old, ∀ s ∈ added, r.generalizer ∉ s.variables)
    (freshFresh : ∀ r ∈ added, ∀ s ∈ added, r.generalizer ∉ s.variables) :
    ProblemInvariant (added ++ kept) := by
  have hk : ∀ r ∈ kept, r ∈ old := fun r hr =>
    p.mem_iff.mpr (List.mem_cons_of_mem _ hr)
  have hnd := List.nodup_cons.mp ((h.perm p).unique)
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with ha | hk'
    · exact freshTyped r ha
    · exact h.typed r (hk r hk')
  · rw [List.map_append, List.nodup_append]
    refine ⟨freshUnique,hnd.2,?_⟩
    intro a ha b hb
    obtain ⟨r,hr,er⟩ := List.mem_map.mp ha
    obtain ⟨s,hs,es⟩ := List.mem_map.mp hb
    rw [← er, ← es]
    exact (freshOld r hr s (hk s hs)).1
  · intro r hr s hs
    rcases List.mem_append.mp hr with hra | hrk
    · rcases List.mem_append.mp hs with hsa | hsk
      · exact freshFresh r hra s hsa
      · exact (freshOld r hra s (hk s hsk)).2
    · rcases List.mem_append.mp hs with hsa | hsk
      · exact oldFresh r (hk r hrk) s hsa
      · exact h.avoid r (hk r hrk) s (hk s hsk)

private theorem State.member_meta {st : State} {q : AUP} (hq : q ∈ st.problems) :
    q.generalizer ∈ st.symbols := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_self⟩

private theorem State.member_vars {st : State} {q : AUP} {v : Symbol}
    (hq : q ∈ st.problems) (hv : v ∈ q.variables) : v ∈ st.symbols := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ hv⟩

private theorem State.fresh_meta {st : State} {vs : List Symbol} {v : Symbol}
    (h : st.fresh vs) (hv : v ∈ vs) (q : AUP) (hq : q ∈ st.problems) :
    v ≠ q.generalizer ∧ v ∉ q.variables :=
  ⟨fun e => h.2 v hv (e ▸ st.member_meta hq),
   fun e => h.2 v hv (st.member_vars hq e)⟩

private theorem State.pending_mem {st : State} {q : AUP} {rest : List AUP}
    (p : st.pending.Perm (q :: rest)) : q ∈ st.problems :=
  List.mem_append_left _ (p.mem_iff.mpr List.mem_cons_self)

private theorem State.store_mem {st : State} {q r : AUP} {rest : List AUP}
    (p : st.store.Perm (q :: r :: rest)) :
    q ∈ st.problems ∧ r ∈ st.problems :=
  ⟨List.mem_append_right _ (p.mem_iff.mpr List.mem_cons_self),
   List.mem_append_right _ (p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem Step.typedSubstitution {st st' : State} (h : Step st st') :
    ∀ v, (st'.subst.apply v).typeOf [] = some v.ty := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    exact finite_comp_typed _ _ wf.2.2.2.1
      (singleton_typed _ _ (dec_image_typed q cs head ts ss
        (wf.1 q (State.pending_mem hp)) l child))
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    exact finite_comp_typed _ _ wf.2.2.2.1
      (singleton_typed _ _ (abs_image_typed q v X a b t s
        (wf.1 q (State.pending_mem hp)) ty vty xty))
  | sol q rest Y b wf hp ty clash fr yty =>
    exact finite_comp_typed _ _ wf.2.2.2.1
      (singleton_typed _ _ (sol_image_typed q Y (wf.1 q (State.pending_mem hp)) yty))
  | mer q r rest f wf hp mat =>
    have ⟨hq,hr⟩ := State.store_mem hp
    exact finite_comp_typed _ _ wf.2.2.2.1
      (singleton_typed _ _ (mer_image_typed q r f (wf.1 q hq) (wf.1 r hr) mat))


theorem Term.freeOccurrences_apps (h : Term) (xs : List Term) :
    (h.apps xs).freeOccurrences = h.freeOccurrences ++ xs.flatMap Term.freeOccurrences := by
  induction xs generalizing h with
  | nil => simp [Term.apps]
  | cons x xs ih =>
    change ((Term.app h x).apps xs).freeOccurrences = _
    rw [ih]
    simp [Term.freeOccurrences, List.append_assoc]

theorem DecChildren.variables_subset {q c : AUP} {ts ss : List Term}
    {cs : List AUP} (h : DecChildren q ts ss cs) (hc : c ∈ cs)
    (head : Term) (hl : q.left = head.apps ts) (hr : q.right = head.apps ss) :
    ∀ v ∈ c.variables, v ∈ q.variables := by
  intro v hv
  have lt : c.left ∈ ts := h.lefts ▸ List.mem_map.mpr ⟨c,hc,rfl⟩
  have rt : c.right ∈ ss := h.rights ▸ List.mem_map.mpr ⟨c,hc,rfl⟩
  simp only [AUP.variables, List.mem_append] at hv ⊢
  rcases hv with (hm | hm) | hm
  · exact Or.inl (Or.inl (h.args c hc ▸ hm))
  · exact Or.inl (Or.inr (hl ▸ (Term.freeOccurrences_apps head ts).symm ▸
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨c.left,lt,hm⟩)))
  · exact Or.inr (hr ▸ (Term.freeOccurrences_apps head ss).symm ▸
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨c.right,rt,hm⟩))

theorem openAt_freeOccurrences (v : Symbol) (k : Nat) (t : Term) :
    ∀ w ∈ (openAt v k t).freeOccurrences, w = v ∨ w ∈ t.freeOccurrences := by
  induction t generalizing k with
  | bound i =>
    simp only [openAt]
    split
    · simp [Term.freeOccurrences]
    · split <;> simp [Term.freeOccurrences]
  | free w => simp [openAt, Term.freeOccurrences]
  | const c => simp [openAt, Term.freeOccurrences]
  | lam a b ih => exact ih (k+1)
  | app f x ihf ihx =>
    intro w hw
    simp only [openAt, Term.freeOccurrences, List.mem_append] at hw ⊢
    exact hw.elim
      (fun h => (ihf k w h).elim Or.inl (fun h' => Or.inr (Or.inl h')))
      (fun h => (ihx k w h).elim Or.inl (fun h' => Or.inr (Or.inr h')))

theorem absChild_variables (q : AUP) (v X : Symbol) (a b : Ty) (t s : Term)
    (hl : q.left = .lam a t) (hr : q.right = .lam a s) :
    ∀ w ∈ (absChild q v X b t s).variables, w = v ∨ w ∈ q.variables := by
  intro w hw
  simp only [AUP.variables, absChild, List.mem_append, List.mem_singleton,
    hl, hr, Term.freeOccurrences] at hw ⊢
  rcases hw with ((h | h) | h) | h
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inl h
  · exact (openAt_freeOccurrences v 0 t w h).elim Or.inl (fun he => Or.inr (Or.inl (Or.inr he)))
  · exact (openAt_freeOccurrences v 0 s w h).elim Or.inl (fun he => Or.inr (Or.inr he))

theorem solChild_variables (q : AUP) (Y : Symbol) :
    ∀ w ∈ (solChild q Y).variables, w ∈ q.variables := by
  intro w hw
  simp only [AUP.variables, solChild, List.mem_append, List.mem_filter] at hw ⊢
  rcases hw with (h | h) | h
  · exact Or.inl (Or.inl h.1)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem replace_within (st : State) (q : AUP) (kept added : List AUP)
    (h : st.wellFormed) (p : st.problems.Perm (q :: kept))
    (typed : ∀ r ∈ added, r.wellFormed) (fresh : st.fresh (added.map AUP.generalizer))
    (vars : ∀ r ∈ added, ∀ w ∈ r.variables, w ∈ q.variables) :
    ProblemInvariant (added ++ kept) := by
  have qmem := p.mem_iff.mpr (List.mem_cons_self (a := q) (l := kept))
  apply (ProblemInvariant.of_state st h).replace p typed fresh.1
  · intro r hr s hs
    exact st.fresh_meta fresh (List.mem_map.mpr ⟨r,hr,rfl⟩) s hs
  · intro r hr s hs w
    exact h.2.2.1 r hr q qmem (vars s hs _ w)
  · intro r hr s hs w
    exact (st.fresh_meta fresh (List.mem_map.mpr ⟨r,hr,rfl⟩) q qmem).2 (vars s hs _ w)

private theorem replace_abs (st : State) (q : AUP) (kept : List AUP)
    (v X : Symbol) (a b : Ty) (t s : Term)
    (h : st.wellFormed) (p : st.problems.Perm (q :: kept))
    (ty : q.result = .arr a b) (hl : q.left = .lam a t) (hr : q.right = .lam a s)
    (vty : v.ty = a) (fresh : st.fresh [v,X])
    (Xty : X.ty = (absChild q v X b t s).metaType) :
    ProblemInvariant ([absChild q v X b t s] ++ kept) := by
  have qmem := p.mem_iff.mpr (List.mem_cons_self (a := q) (l := kept))
  have vf : v ∉ q.args := fun he =>
    (st.fresh_meta fresh (by simp) q qmem).2
      (List.mem_append_left _ (List.mem_append_left _ he))
  apply (ProblemInvariant.of_state st h).replace p
    (fun r hr' => by
      have e : r = absChild q v X b t s := List.mem_singleton.mp hr'
      subst r
      exact absChild_wellFormed q v X a b t s (h.1 q qmem) ty hl hr vty vf Xty)
    (by simp)
  · intro r hr' z hz
    have e : r = absChild q v X b t s := List.mem_singleton.mp hr'
    subst r
    exact st.fresh_meta fresh (by simp [absChild]) z hz
  · intro r hr' u hu he
    have e : u = absChild q v X b t s := List.mem_singleton.mp hu
    subst u
    rcases absChild_variables q v X a b t s hl hr _ he with eq | hv
    · exact (st.fresh_meta fresh (by simp) r hr').1 eq.symm
    · exact h.2.2.1 r hr' q qmem hv
  · intro r hr' u hu he
    have e₁ : r = absChild q v X b t s := List.mem_singleton.mp hr'
    have e₂ : u = absChild q v X b t s := List.mem_singleton.mp hu
    subst r
    subst u
    rcases absChild_variables q v X a b t s hl hr _ he with eq | hv
    · exact (List.nodup_cons.mp fresh.1).1 (by simp [absChild] at eq; simp [eq])
    · exact (st.fresh_meta fresh (by simp [absChild]) q qmem).2 hv


private theorem Step.problemInvariant {st st' : State} (h : Step st st') :
    ProblemInvariant st'.problems := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    have p := hp.append_right st.store
    have hn := replace_within st q (rest ++ st.store) cs wf p child.typed fr
      (fun c hc => child.variables_subset hc head l r)
    simpa [State.problems, List.append_assoc] using hn
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    have p := hp.append_right st.store
    exact replace_abs st q (rest ++ st.store) v X a b t s wf p ty l r vty fr xty
  | sol q rest Y b wf hp ty clash fr yty =>
    have p := hp.append_right st.store
    have hn := replace_within st q (rest ++ st.store) [solChild q Y] wf p
      (fun r hr => by
        have e := List.mem_singleton.mp hr
        subst r
        exact solChild_wellFormed q Y (wf.1 q (State.pending_mem hp)) yty)
      fr (fun r hr => by
        have e := List.mem_singleton.mp hr
        subst r
        exact solChild_variables q Y)
    exact hn.perm (move_cons rest st.store (solChild q Y)).symm
  | mer q r rest f wf hp mat =>
    have p := (hp.trans (List.Perm.swap r q rest)).append_left st.pending
    have p' := p.trans (move_cons st.pending (q :: rest) r)
    have hn : ProblemInvariant ([] ++ (st.pending ++ q :: rest)) :=
      (ProblemInvariant.of_state st wf).replace p' (by simp) (by simp) (by simp) (by simp) (by simp)
    exact hn

private theorem Step.storeInvariant {st st' : State} (h : Step st st') :
    ∀ q ∈ st'.store, (∃ b, q.result = .base b) ∧
      ∀ v ∈ q.args, v ∈ q.left.freeOccurrences ∨ v ∈ q.right.freeOccurrences := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    exact wf.2.2.2.2
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    exact wf.2.2.2.2
  | sol q rest Y b wf hp ty clash fr yty =>
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · subst r
      refine ⟨⟨b,ty⟩,?_⟩
      intro v hv
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · exact wf.2.2.2.2 r e
  | mer q r rest f wf hp mat =>
    intro u hu
    apply wf.2.2.2.2 u
    apply hp.mem_iff.mpr
    rcases List.mem_cons.mp hu with e | e
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)

/-- Preservation of Definition 1's represented state invariants for
every actual transition. This covers typed/normal AUPs, unique fresh
generalizer symbols, typed accumulated substitutions, and narrowed solved
AUP argument vectors. The additional normal-pattern property of the
accumulated substitution still needs a normalization argument. -/
theorem Step.preservesWellFormed {st st' : State} (h : Step st st') :
    st'.wellFormed :=
  ⟨h.problemInvariant.typed, h.problemInvariant.unique, h.problemInvariant.avoid,
   h.typedSubstitution, h.storeInvariant⟩

end Papers.higher_order_pattern_anti_unification
