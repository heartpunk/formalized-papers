module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1,
the exhaustive applicability of Dec, Abs and Sol, and Mer saturation.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.RulePatterns

public section

namespace Papers.higher_order_pattern_anti_unification

/-- No rule of Definition 1 can advance the state. -/
@[expose] def State.terminal (st : State) : Prop :=
  ∀ next, ¬ Step st next

/-- No pair of stored problems can be selected for a simultaneous merge. -/
@[expose] def State.mergeSaturated (st : State) : Prop :=
  ∀ q r rest f, st.store.Perm (q :: r :: rest) →
    ¬ PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f

theorem State.terminal_mergeSaturated (st : State) (hw : st.wellFormed)
    (ht : st.terminal) : st.mergeSaturated := by
  intro q r rest f hp hm
  exact ht _ (.mer st q r rest f hw hp hm)

theorem State.terminal_of_pending_empty (st : State)
    (hp : st.pending = []) (hm : st.mergeSaturated) : st.terminal := by
  intro next step
  cases step with
  | dec q rest cs h ts ss b wf perm ty rigid l r hc fr =>
    rw [hp] at perm
    have e := perm.length_eq
    exact Nat.noConfusion e
  | abs q rest a b t s v X wf perm ty l r vty fr xty =>
    rw [hp] at perm
    have e := perm.length_eq
    exact Nat.noConfusion e
  | sol q rest Y b wf perm ty cl fr yty =>
    rw [hp] at perm
    have e := perm.length_eq
    exact Nat.noConfusion e
  | mer q r rest f wf perm mat => exact hm q r rest f perm mat

/-- A name of exactly n UTF-8 bytes, using the ASCII character x. -/
@[expose] def freshName : Nat → String
  | 0 => ""
  | n+1 => freshName n ++ "x"

theorem freshName_size (n : Nat) : (freshName n).utf8ByteSize = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [freshName,String.utf8ByteSize_append,ih]
    rfl

/-- Construct a symbol of any type outside a finite forbidden symbol list.
The name byte size is strictly larger than the sum of sizes in that list. -/
@[expose] def freshSymbol (vs : List Symbol) (ty : Ty) : Symbol :=
  ⟨freshName ((vs.map fun v => v.name.utf8ByteSize).sum + 1), ty⟩

theorem freshSymbol_type (vs : List Symbol) (ty : Ty) :
    (freshSymbol vs ty).ty = ty := rfl

theorem freshSymbol_fresh (vs : List Symbol) (ty : Ty) : freshSymbol vs ty ∉ vs := by
  intro h
  have hm : (freshSymbol vs ty).name.utf8ByteSize ∈ vs.map (fun v => v.name.utf8ByteSize) :=
    List.mem_map.mpr ⟨_,h,rfl⟩
  have le_sum : ∀ xs : List Nat, ∀ n ∈ xs, n ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro n hn
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hn with rfl | hmem
      · omega
      · have le := ih n hmem
        omega
  have le := le_sum _ _ hm
  simp [freshSymbol,freshName_size] at le
  omega

/-- Choose pairwise distinct typed symbols avoiding an existing list. -/
@[expose] def freshSymbols (vs : List Symbol) : List Ty → List Symbol
  | [] => []
  | ty :: tys =>
    let v := freshSymbol vs ty
    v :: freshSymbols (v :: vs) tys

theorem freshSymbols_types (vs : List Symbol) (tys : List Ty) :
    (freshSymbols vs tys).map Symbol.ty = tys := by
  induction tys generalizing vs with
  | nil => rfl
  | cons ty tys ih => simp [freshSymbols,freshSymbol_type,ih]

theorem freshSymbols_avoid (vs : List Symbol) (tys : List Ty) :
    ∀ v ∈ freshSymbols vs tys, v ∉ vs := by
  induction tys generalizing vs with
  | nil => simp [freshSymbols]
  | cons ty tys ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact freshSymbol_fresh vs ty
    · exact fun hm => ih _ v hv (List.mem_cons_of_mem _ hm)

theorem freshSymbols_nodup (vs : List Symbol) (tys : List Ty) :
    (freshSymbols vs tys).Nodup := by
  induction tys generalizing vs with
  | nil => exact List.nodup_nil
  | cons ty tys ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _⟩
    intro h
    exact freshSymbols_avoid (freshSymbol vs ty :: vs) tys _ h List.mem_cons_self

theorem freshSymbols_state (st : State) (tys : List Ty) :
    st.fresh (freshSymbols st.symbols tys) :=
  ⟨freshSymbols_nodup _ _,freshSymbols_avoid _ _⟩


/-- A head atom in a neutral term, with no applications or abstractions. -/
inductive HeadAtom (Γ : Context) : Term → Ty → Prop where
  | bound (i : Nat) (a : Ty) : Γ[i]? = some a → HeadAtom Γ (.bound i) a
  | free (v : Symbol) : HeadAtom Γ (.free v) v.ty
  | const (v : Symbol) : HeadAtom Γ (.const v) v.ty

theorem HeadAtom.typeOf {Γ : Context} {h : Term} {ty : Ty}
    (ha : HeadAtom Γ h ty) : h.typeOf Γ = some ty := by
  cases ha <;> first | assumption | rfl

theorem HeadAtom.head_eq {Γ : Context} {h : Term} {ty : Ty}
    (ha : HeadAtom Γ h ty) : h.head = h := by
  cases ha <;> rfl

/-- A neutral spine has a typed atom and one ordered list of typed,
η-long arguments. The head type is the curried arrow chain to its result. -/
theorem Neutral.spine {Γ : Context} {t : Term} {ty : Ty} (hn : Neutral Γ t ty) :
    ∃ (h : Term) (args : List (Term × Ty)),
      t = h.apps (args.map Prod.fst) ∧
      HeadAtom Γ h ((args.map Prod.snd).foldr Ty.arr ty) ∧
      ∀ arg ∈ args, LongNormal Γ arg.1 arg.2 := by
  -- LongNormal and Neutral are mutually inductive.
  exact Neutral.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun Γ t ty _ =>
      ∃ (h : Term) (args : List (Term × Ty)),
        t = h.apps (args.map Prod.fst) ∧
        HeadAtom Γ h ((args.map Prod.snd).foldr Ty.arr ty) ∧
        ∀ arg ∈ args, LongNormal Γ arg.1 arg.2)
    (fun _ _ => True.intro)
    (fun _ _ => True.intro)
    (fun {_Γ} {i} {a} ht => ⟨.bound i,[],rfl,.bound i a ht,by simp⟩)
    (fun _ v => ⟨.free v,[],rfl,.free v,by simp⟩)
    (fun _ v => ⟨.const v,[],rfl,.const v,by simp⟩)
    (fun {_Γ} {_f} {x} {a} {_b} _ hx ih _ => by
      obtain ⟨h,args,e,ha,hargs⟩ := ih
      refine ⟨h,args ++ [(x,a)],?_,?_,?_⟩
      · rw [List.map_append,Term.apps_append,← e]
        rfl
      · simpa [List.map_append,List.foldr_append] using ha
      · intro arg hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hargs arg hm
        · simp at hm
          subst arg
          exact hx)
    hn

theorem Neutral.atom_closed {h : Term} {ty : Ty} (ha : HeadAtom [] h ty) :
    (∃ v, h = .const v) ∨ (∃ v, h = .free v) := by
  cases ha with
  | bound i a e => simp at e
  | free v => exact Or.inr ⟨v,rfl⟩
  | const v => exact Or.inl ⟨v,rfl⟩

/-- At a base result, equality of curried arrow types determines each
argument type, including the length of the entire ordered argument list. -/
theorem foldr_arr_base_inj (as bs : List Ty) (b : String)
    (h : as.foldr Ty.arr (.base b) = bs.foldr Ty.arr (.base b)) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨e,he⟩ := Ty.arr.inj h
      rw [e,ih bs he]


/-- Assemble one child per aligned typed argument pair, with fresh distinct
generalizers. Freshness is constructive, not an allocation oracle. -/
theorem decChildren_exists (vs : List Symbol) (q : AUP)
    (ls rs : List (Term × Ty))
    (he : ls.map Prod.snd = rs.map Prod.snd)
    (hl : ∀ p ∈ ls, LongNormal [] p.1 p.2)
    (hr : ∀ p ∈ rs, LongNormal [] p.1 p.2)
    (nd : q.args.Nodup) :
    ∃ cs, DecChildren q (ls.map Prod.fst) (rs.map Prod.fst) cs ∧
      (cs.map AUP.generalizer).Nodup ∧
      ∀ v ∈ cs.map AUP.generalizer, v ∉ vs := by
  induction ls generalizing vs rs with
  | nil =>
    cases rs with
    | nil => exact ⟨[],⟨rfl,rfl,by simp,by simp⟩,List.nodup_nil,by simp⟩
    | cons p rs => simp at he
  | cons p ls ih =>
    cases rs with
    | nil => simp at he
    | cons r rs =>
      obtain ⟨ety,etail⟩ := List.cons.inj he
      let v := freshSymbol vs (arrowVector q.args p.2)
      let c : AUP := ⟨v,q.args,p.1,r.1,p.2⟩
      obtain ⟨cs,hs,hnd,hfr⟩ := ih (v :: vs) rs etail
        (fun u hu => hl u (by simp [hu])) (fun u hu => hr u (by simp [hu]))
      refine ⟨c :: cs,?_,?_,?_⟩
      · refine ⟨?_,?_,?_,?_⟩
        · simp [c,hs.lefts]
        · simp [c,hs.rights]
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · rfl
          · exact hs.args u hu
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · refine ⟨rfl,nd,hl p (by simp),?_⟩
            change LongNormal [] r.1 p.2
            rw [ety]
            exact hr r (by simp)
          · exact hs.typed u hu
      · apply List.nodup_cons.mpr
        exact ⟨fun hm => hfr v hm List.mem_cons_self,hnd⟩
      · intro u hu
        rcases List.mem_cons.mp hu with e | hm
        · subst u
          exact freshSymbol_fresh vs _
        · exact fun hv => hfr u hm (List.mem_cons_of_mem _ hv)

private theorem select_pending (ps : List AUP) (q : AUP) (hq : q ∈ ps) :
    ∃ rest, ps.Perm (q :: rest) := by
  induction ps with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with e | hq
    · subst p
      exact ⟨ps,.refl _⟩
    · obtain ⟨rest,he⟩ := ih hq
      exact ⟨p :: rest, (List.Perm.cons p he).trans (.swap _ _ _)⟩

theorem LongNormal.arr_inv {Γ : Context} {t : Term} {a b : Ty}
    (h : LongNormal Γ t (.arr a b)) : ∃ u, t = .lam a u ∧ LongNormal (a :: Γ) u b := by
  cases h with
  | lam h => exact ⟨_,rfl,h⟩

theorem LongNormal.base_inv {Γ : Context} {t : Term} {b : String}
    (h : LongNormal Γ t (.base b)) : Neutral Γ t (.base b) := by
  cases h with
  | base h => exact h

/-- The clash test only examines two finite heads and the argument vector. -/
instance (q : AUP) : Decidable (clash q) := by
  by_cases h : q.left.head = q.right.head
  · cases e : q.left.head with
    | free v =>
      by_cases mem : v ∈ q.args
      · refine isFalse ?_
        rintro (bad | ⟨w,hw,_,hn⟩)
        · exact bad h
        · rw [e] at hw
          have eq := Term.free.inj hw
          exact hn (eq ▸ mem)
      · exact isTrue (Or.inr ⟨v,e,h.symm.trans e,mem⟩)
    | bound i | const i | lam _ _ | app _ _ =>
      refine isFalse ?_
      rintro (bad | ⟨w,hw,_,_⟩)
      · exact bad h
      · rw [e] at hw
        contradiction
  · exact isTrue (Or.inl h)

/-- Exactly those pending AUPs whose next rule is Sol. -/
@[expose] def AUP.solReady (q : AUP) : Prop :=
  match q.result with
  | .base _ => clash q
  | .arr _ _ => False

instance (q : AUP) : Decidable q.solReady := by
  unfold AUP.solReady
  split <;> infer_instance

theorem State.pending_progress_three_phases (st : State) (hw : st.wellFormed)
    (q : AUP) (hq : q ∈ st.pending) :
    ∃ next, Step st next ∧ weight next.pending < weight st.pending ∧
      (q.solReady → next.store.length = st.store.length + 1 ∧
        ∀ p ∈ next.pending, p ∈ st.pending) ∧
      (¬ q.solReady → next.store = st.store) := by
  have hq' : q ∈ st.problems := List.mem_append_left _ hq
  have qw := hw.1 q hq'
  obtain ⟨rest,perm⟩ := select_pending st.pending q hq
  have hl := qw.2.2.1
  have hr := qw.2.2.2
  cases e : q.result with
  | arr a b =>
    rw [e] at hl hr
    obtain ⟨t,et,_⟩ := hl.arr_inv
    obtain ⟨s,es,_⟩ := hr.arr_inv
    let v := freshSymbol st.symbols a
    let X := freshSymbol (v :: st.symbols) (arrowVector (q.args ++ [v]) b)
    have fr : st.fresh [v,X] := by
      refine ⟨?_,?_⟩
      · apply List.nodup_cons.mpr
        exact ⟨fun hm => freshSymbol_fresh (v :: st.symbols) _ (List.mem_cons.mpr
          (Or.inl (List.mem_singleton.mp hm).symm)),by simp⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact freshSymbol_fresh _ _
        · have eq : u = X := List.mem_singleton.mp hu
          subst u
          exact fun hm => freshSymbol_fresh (v :: st.symbols) _ (List.mem_cons_of_mem _ hm)
    refine ⟨_,.abs st q rest a b _ _ v X hw perm e et es rfl fr rfl,?_,?_,?_⟩
    · have eq := weight_perm perm
      have lt := abs_weight q a b v X t s et es
      simp only [weight_cons] at eq ⊢
      omega
    · intro hs; simp [AUP.solReady,e] at hs
    · intro; rfl
  | base b =>
    by_cases cl : clash q
    · let Y := freshSymbol st.symbols (solChild q q.generalizer).metaType
      have fr : st.fresh [Y] := ⟨by simp,fun v hv => by
        have e : v = Y := List.mem_singleton.mp hv
        subst v
        exact freshSymbol_fresh _ _⟩
      refine ⟨_,.sol st q rest Y b hw perm e cl fr rfl,?_,?_,?_⟩
      · have eq := weight_perm perm
        have pos := q.weight_pos
        change weight rest < weight st.pending
        simp only [weight_cons] at eq
        omega
      · intro
        refine ⟨rfl,?_⟩
        intro p hp
        exact perm.mem_iff.mpr (List.mem_cons_of_mem _ hp)
      · intro no
        exact False.elim (no (by simp [AUP.solReady,e,cl]))
    · rw [e] at hl hr
      have nl := hl.base_inv
      have nr := hr.base_inv
      obtain ⟨h,ls,el,ha,hls⟩ := nl.spine
      obtain ⟨h',rs,er,ha',hrs⟩ := nr.spine
      have same : q.left.head = q.right.head := by
        by_cases h : q.left.head = q.right.head
        · exact h
        · exact False.elim (cl (Or.inl h))
      rw [el,er,Term.head_apps,Term.head_apps,ha.head_eq,ha'.head_eq] at same
      subst h'
      have rig : RigidHead q.args h := by
        rcases Neutral.atom_closed ha with ⟨v,rfl⟩ | ⟨v,rfl⟩
        · trivial
        · by_cases hm : v ∈ q.args
          · exact hm
          · exact False.elim (cl (Or.inr ⟨v,by rw [el,Term.head_apps]; rfl,
              by rw [er,Term.head_apps]; rfl,hm⟩))
      have types := foldr_arr_base_inj _ _ b (Option.some.inj (ha.typeOf.symm.trans ha'.typeOf))
      obtain ⟨cs,hcs,nd,fr⟩ := decChildren_exists st.symbols q ls rs types hls hrs qw.2.1
      refine ⟨_,.dec st q rest cs h _ _ b hw perm e rig el er hcs ⟨nd,fr⟩,?_,?_,?_⟩
      · have eq := weight_perm perm
        have lt := dec_weight q cs h _ _ el er hcs
        simp only [weight_cons,weight_append] at eq ⊢
        omega
      · intro ready
        exact False.elim (cl (by simpa [AUP.solReady,e] using ready))
      · intro; rfl



/-- Every selected well-formed pending AUP admits an actual step
strictly reducing pending weight. -/
theorem State.pending_progress_decompose (st : State) (hw : st.wellFormed)
    (q : AUP) (hq : q ∈ st.pending) :
    ∃ next, Step st next ∧ weight next.pending < weight st.pending := by
  obtain ⟨next,step,lt,_⟩ := st.pending_progress_three_phases hw q hq
  exact ⟨next,step,lt⟩

theorem State.pending_progress (st : State) (hw : st.wellFormed)
    (q : AUP) (hq : q ∈ st.pending) : ∃ next, Step st next := by
  obtain ⟨next,hs,_⟩ := st.pending_progress_decompose hw q hq
  exact ⟨next,hs⟩

theorem State.terminal_iff (st : State) (hw : st.wellFormed) :
    st.terminal ↔ st.pending = [] ∧ st.mergeSaturated := by
  constructor
  · intro ht
    refine ⟨?_,st.terminal_mergeSaturated hw ht⟩
    cases e : st.pending with
    | nil => rfl
    | cons q qs =>
      obtain ⟨next,hs⟩ := st.pending_progress hw q (by simp [e])
      exact False.elim (ht next hs)
  · rintro ⟨hp,hm⟩
    exact st.terminal_of_pending_empty hp hm


/-- Match the two sides of one candidate merge together. -/
@[expose] def mergeMatcher (q r : AUP) : Option Permutation :=
  matcher q.args r.args [(q.left,r.left),(q.right,r.right)]

/-- Enumerate the ordered pairs of distinct stored AUPs. The represented
state invariant ensures that different positions have different generalizers. -/
@[expose] def State.mergePairs (st : State) : List (AUP × AUP) :=
  st.store.flatMap fun q => (st.store.filter fun r => decide (q ≠ r)).map fun r => (q,r)

/-- The finite, executable test used to select a merge pair. -/
@[expose] def State.findMerge (st : State) : Option (AUP × AUP) :=
  st.mergePairs.find? fun p => (mergeMatcher p.1 p.2).isSome

private theorem store_pair_perm (qs : List AUP) (q r : AUP)
    (hq : q ∈ qs) (hr : r ∈ qs) (ne : q ≠ r) :
    ∃ rest, qs.Perm (q :: r :: rest) := by
  obtain ⟨rest,p⟩ := select_pending qs q hq
  have hm := p.mem_iff.mp hr
  rcases List.mem_cons.mp hm with e | hm
  · exact False.elim (ne e.symm)
  · obtain ⟨rs,pr⟩ := select_pending rest r hm
    exact ⟨rs,p.trans (.cons q pr)⟩

private theorem store_distinct_of_perm (st : State) (hw : st.wellFormed)
    (q r : AUP) (rest : List AUP) (p : st.store.Perm (q :: r :: rest)) : q ≠ r := by
  have nd := hw.2.1
  have hp : st.problems.Perm (st.pending ++ q :: r :: rest) := List.Perm.append_left _ p
  have hm := hp.map AUP.generalizer
  have nd' := hm.nodup_iff.mp nd
  have nd'' := (List.nodup_append.mp (by simpa only [List.map_append] using nd')).2.1
  intro eq
  subst r
  exact (List.nodup_cons.mp nd'').1 List.mem_cons_self

private theorem mergePair_mem (st : State) (q r : AUP) (hq : q ∈ st.store)
    (hr : r ∈ st.store) (ne : q ≠ r) : (q,r) ∈ st.mergePairs :=
  List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [ne]⟩,rfl⟩⟩

private theorem mergePair_components (st : State) (q r : AUP) (h : (q,r) ∈ st.mergePairs) :
    q ∈ st.store ∧ r ∈ st.store ∧ q ≠ r := by
  obtain ⟨q',hq',hm⟩ := List.mem_flatMap.mp h
  obtain ⟨r',hr',e⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨hr,hn⟩ := List.mem_filter.mp hr'
  exact ⟨hq',hr,of_decide_eq_true hn⟩

theorem State.findMerge_some (st : State) (hw : st.wellFormed) (q r : AUP)
    (hf : st.findMerge = some (q,r)) : ∃ next, Step st next := by
  have hm := List.mem_of_find?_eq_some hf
  have ⟨hq,hr,ne⟩ := mergePair_components st q r hm
  have hh := List.find?_some hf
  obtain ⟨rest,perm⟩ := store_pair_perm st.store q r hq hr ne
  cases e : mergeMatcher q r with
  | none => simp [e] at hh
  | some π => exact ⟨_,.mer st q r rest π.apply hw perm (matcher_sound _ _ _ _ e)⟩

theorem State.findMerge_none (st : State) (hw : st.wellFormed)
    (hf : st.findMerge = none) : st.mergeSaturated := by
  intro q r rest f hp hm
  have hq : q ∈ st.store := hp.mem_iff.mpr List.mem_cons_self
  have hr : r ∈ st.store := hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpair := mergePair_mem st q r hq hr (store_distinct_of_perm st hw q r rest hp)
  have htrim := (hw.2.2.2.2 q hq).2
  have present : ∀ v ∈ q.args, v ∈ occurrences (Problem.left [(q.left,
    r.left),(q.right,r.right)]) := by
    intro v hv
    have h := htrim v hv
    simpa [occurrences,Problem.left] using h
  obtain ⟨π,e,_⟩ := matcher_complete q.args r.args _ f present hm
  have hnot := List.find?_eq_none.mp hf (q,r) hpair
  change ¬ (mergeMatcher q r).isSome = true at hnot
  rw [show mergeMatcher q r = some π from e] at hnot
  contradiction

/-- Constructively find an applicable step or establish that no step
exists, using the finite matcher for the stored merge candidates. -/
theorem State.progress_or_terminal (st : State) (hw : st.wellFormed) :
    (∃ next, Step st next) ∨ st.terminal := by
  cases e : st.pending with
  | nil =>
    cases hm : st.findMerge with
    | none => exact Or.inr (st.terminal_of_pending_empty e (st.findMerge_none hw hm))
    | some p => exact Or.inl (st.findMerge_some hw p.1 p.2 hm)
  | cons q qs =>
    exact Or.inl (st.pending_progress hw q (by simp [e]))

/-- The decreasing measure and constructive progress prove existence of a
finite saturated derivation, without assuming a terminal state in advance. -/
theorem State.terminal_reachable (st : State) (hw : st.wellFormed) :
    ∃ n final, Steps st n final ∧ final.terminal := by
  induction st using step_terminates.induction with
  | h st ih =>
    rcases st.progress_or_terminal hw with ⟨next,hs⟩ | ht
    · obtain ⟨n,final,hsteps,hterm⟩ := ih next hs (hs.preservesWellFormed)
      exact ⟨n+1,final,.cons hs hsteps,hterm⟩
    · exact ⟨0,st,.refl _,ht⟩


/-- Every well-typed fresh initial AUP has a saturated derivation whose
result has a normal pattern representative generalizing both inputs. -/
theorem normal_generalization_exists (X : Symbol) (a : Ty) (t s : Term)
    (Xty : X.ty = a) (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (ft : X ∉ t.freeOccurrences) (fs : X ∉ s.freeOccurrences) :
    ∃ n final p, Steps (initialState X a t s) n final ∧ final.pending = [] ∧
      final.mergeSaturated ∧ Pattern [] p a ∧
      Conv [] a (final.subst.apply X) p ∧ Generalizes a p t ∧ Generalizes a p s := by
  have hw := initialState_wellFormed X a t s Xty ht hs ft fs
  obtain ⟨n,final,hsteps,hterm⟩ := (initialState X a t s).terminal_reachable hw
  obtain ⟨hp,hm⟩ := (final.terminal_iff (hsteps.preservesWellFormed hw)).mp hterm
  obtain ⟨p,hp',hc,hl,hr⟩ := theorem_two X a t s Xty ht hs ft fs final n hsteps
  exact ⟨n,final,p,hsteps,hp,hm,hp',hc,hl,hr⟩

end Papers.higher_order_pattern_anti_unification
