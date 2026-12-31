module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemmas 2–3.
Executable reference scheduler for Dec, Abs and Sol, checked against
actual rule derivations. Not the paper's indexed linear-time executor.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.BatchedMerge

public section
namespace Papers.higher_order_pattern_anti_unification

/-- Largest UTF-8 name size of a finite forbidden symbol list. -/
@[expose] def maxNameBytes : List Symbol → Nat
  | [] => 0
  | v :: vs => max v.name.utf8ByteSize (maxNameBytes vs)

theorem nameBytes_le_max (vs : List Symbol) (v : Symbol) (hv : v ∈ vs) :
    v.name.utf8ByteSize ≤ maxNameBytes vs := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Executable reference fresh name, one byte longer than the maximum
forbidden name. This avoids the exponential name growth of repeatedly
using the sum-based existence witness, but is not a constant-word
indexed allocator. -/
@[expose] def freshReference (vs : List Symbol) (ty : Ty) : Symbol :=
  ⟨freshName (maxNameBytes vs + 1),ty⟩

theorem freshReference_fresh (vs : List Symbol) (ty : Ty) : freshReference vs ty ∉ vs := by
  intro hm
  have le := nameBytes_le_max vs (freshReference vs ty) hm
  simp only [freshReference,freshName_size] at le
  omega

/-- Pair each spine argument with its computed closed type, failing
on an ill-typed argument. -/
@[expose] def typedArguments : List Term → Option (List (Term × Ty))
  | [] => some []
  | t :: ts => do
    let a ← t.typeOf []
    let ps ← typedArguments ts
    return (t,a) :: ps

theorem typedArguments_known (ps : List (Term × Ty)) (h : ∀ p ∈ ps, LongNormal [] p.1 p.2) :
    typedArguments (ps.map Prod.fst) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,a⟩ := p
    simp only [List.map_cons,typedArguments,(h _ List.mem_cons_self).hasType]
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

/-- Construct fresh corresponding Dec children from two typed argument
vectors. Type alignment is supplied by the paired neutral spines;
the reference function fails only on unequal lengths. -/
@[expose] def computeChildren (vs : List Symbol) (q : AUP) :
    List (Term × Ty) → List (Term × Ty) → Option (List AUP)
  | [],[] => some []
  | (l,a) :: ls,(r,_) :: rs => do
    let v := freshReference vs (arrowVector q.args a)
    let cs ← computeChildren (v :: vs) q ls rs
    return ⟨v,q.args,l,r,a⟩ :: cs
  | _,_ => none

theorem computeChildren_correct (vs : List Symbol) (q : AUP)
    (ls rs : List (Term × Ty)) (he : ls.map Prod.snd = rs.map Prod.snd)
    (hl : ∀ p ∈ ls, LongNormal [] p.1 p.2) (hr : ∀ p ∈ rs, LongNormal [] p.1 p.2)
    (nd : q.args.Nodup) :
    ∃ cs, computeChildren vs q ls rs = some cs ∧
      DecChildren q (ls.map Prod.fst) (rs.map Prod.fst) cs ∧
      (cs.map AUP.generalizer).Nodup ∧
      ∀ v ∈ cs.map AUP.generalizer, v ∉ vs := by
  induction ls generalizing vs rs with
  | nil =>
    cases rs with
    | nil => exact ⟨[],rfl,⟨rfl,rfl,by simp,by simp⟩,List.nodup_nil,by simp⟩
    | cons p rs => simp at he
  | cons p ls ih =>
    cases rs with
    | nil => simp at he
    | cons r rs =>
      obtain ⟨ety,etail⟩ := List.cons.inj he
      let v := freshReference vs (arrowVector q.args p.2)
      let c : AUP := ⟨v,q.args,p.1,r.1,p.2⟩
      obtain ⟨cs,run,hs,hnd,hfr⟩ := ih (v :: vs) rs etail
        (fun u hu => hl u (by simp [hu])) (fun u hu => hr u (by simp [hu]))
      refine ⟨c :: cs,?_,?_,?_,?_⟩
      · cases p; cases r
        unfold computeChildren
        dsimp only [v] at run
        dsimp only
        rw [run]
        rfl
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
          exact freshReference_fresh vs _
        · exact fun hv => hfr u hm (List.mem_cons_of_mem _ hv)

/-- Execute the one rule selected by the type and clash of a pending
AUP, using its supplied remaining list. No search over other AUPs is
performed by this operation. -/
@[expose] def stepSelected (st : State) (q : AUP) (rest : List AUP) : Option State :=
  match q.result with
  | .arr a b =>
    match q.left,q.right with
    | .lam _ t,.lam _ s =>
      let v := freshReference st.symbols a
      let X := freshReference (v :: st.symbols) (arrowVector (q.args ++ [v]) b)
      let child := absChild q v X b t s
      some ⟨child :: rest,st.store,st.subst.comp [(q.generalizer,close (q.args ++ [v]) child.call)]⟩
    | _,_ => none
  | .base _ =>
    if clash q then
      let Y := freshReference st.symbols (solChild q q.generalizer).metaType
      let child := solChild q Y
      some ⟨rest,child :: st.store,st.subst.comp [(q.generalizer,close q.args child.call)]⟩
    else do
      let ls ← typedArguments q.left.spineArgs
      let rs ← typedArguments q.right.spineArgs
      let cs ← computeChildren st.symbols q ls rs
      return ⟨cs ++ rest,st.store,
        st.subst.comp [(q.generalizer,close q.args (q.left.head.apps (cs.map AUP.call)))]⟩

/-- Every well-formed selected pending problem executes successfully
and is certified by the actual rule and phase invariants. -/
theorem stepSelected_correct (st : State) (q : AUP) (rest : List AUP)
    (hw : st.wellFormed) (perm : st.pending.Perm (q :: rest)) :
    ∃ next, stepSelected st q rest = some next ∧ Step st next ∧
      weight next.pending < weight st.pending ∧
      (q.solReady → solPhase st next ∧ ∀ p ∈ next.pending, p ∈ st.pending) ∧
      (¬ q.solReady → decAbsPhase st next) := by
  have hq : q ∈ st.pending := perm.mem_iff.mpr List.mem_cons_self
  have qw := hw.1 q (List.mem_append_left _ hq)
  have hl := qw.2.2.1
  have hr := qw.2.2.2
  cases e : q.result with
  | arr a b =>
    rw [e] at hl hr
    obtain ⟨t,et,_⟩ := hl.arr_inv
    obtain ⟨s,es,_⟩ := hr.arr_inv
    let v := freshReference st.symbols a
    let X := freshReference (v :: st.symbols) (arrowVector (q.args ++ [v]) b)
    have fr : st.fresh [v,X] := by
      refine ⟨?_,?_⟩
      · apply List.nodup_cons.mpr
        exact ⟨fun hm => freshReference_fresh (v :: st.symbols) _ (List.mem_cons.mpr
          (Or.inl (List.mem_singleton.mp hm).symm)),by simp⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact freshReference_fresh _ _
        · have eq : u = X := List.mem_singleton.mp hu
          subst u
          exact fun hm => freshReference_fresh (v :: st.symbols) _ (List.mem_cons_of_mem _ hm)
    let next : State := ⟨absChild q v X b t s :: rest,st.store,
      st.subst.comp [(q.generalizer,close (q.args ++ [v]) (absChild q v X b t s).call)]⟩
    have hstep : Step st next := .abs st q rest a b t s v X hw perm e et es rfl fr rfl
    have lt : weight next.pending < weight st.pending := by
      have eq := weight_perm perm
      have lt := abs_weight q a b v X t s et es
      simp only [next,weight_cons] at eq ⊢
      omega
    refine ⟨next,?_,hstep,lt,?_,fun _ => ⟨lt,rfl⟩⟩
    · unfold stepSelected
      rw [e,et,es]
    · intro ready
      simp [AUP.solReady,e] at ready
  | base b =>
    by_cases cl : clash q
    · let Y := freshReference st.symbols (solChild q q.generalizer).metaType
      have fr : st.fresh [Y] := ⟨by simp,fun v hv => by
        have e : v = Y := List.mem_singleton.mp hv
        subst v
        exact freshReference_fresh _ _⟩
      let next : State := ⟨rest,solChild q Y :: st.store,
        st.subst.comp [(q.generalizer,close q.args (solChild q Y).call)]⟩
      have step : Step st next := .sol st q rest Y b hw perm e cl fr rfl
      have lt : weight next.pending < weight st.pending := by
        have eq := weight_perm perm
        have pos := q.weight_pos
        change weight rest < weight st.pending
        simp only [weight_cons] at eq
        omega
      refine ⟨next,?_,step,lt,?_,?_⟩
      · unfold stepSelected
        rw [e,ite_eq_left cl]
      · intro
        exact ⟨⟨rfl,lt⟩,fun p hp => perm.mem_iff.mpr (List.mem_cons_of_mem _ hp)⟩
      · intro no
        exact False.elim (no (by simp [AUP.solReady,e,cl]))
    · rw [e] at hl hr
      obtain ⟨head,ls,el,ha,hls⟩ := hl.base_inv.spine
      obtain ⟨head',rs,er,ha',hrs⟩ := hr.base_inv.spine
      have same : q.left.head = q.right.head := by
        by_cases h : q.left.head = q.right.head
        · exact h
        · exact False.elim (cl (Or.inl h))
      rw [el,er,Term.head_apps,Term.head_apps,ha.head_eq,ha'.head_eq] at same
      subst head'
      have rig : RigidHead q.args head := by
        rcases Neutral.atom_closed ha with ⟨v,rfl⟩ | ⟨v,rfl⟩
        · trivial
        · by_cases hm : v ∈ q.args
          · exact hm
          · exact False.elim (cl (Or.inr ⟨v,by rw [el,Term.head_apps]; rfl,
              by rw [er,Term.head_apps]; rfl,hm⟩))
      have types := foldr_arr_base_inj _ _ b (Option.some.inj (ha.typeOf.symm.trans ha'.typeOf))
      obtain ⟨cs,run,child,nd,fr⟩ := computeChildren_correct st.symbols q ls rs types hls hrs qw.2.1
      let next : State := ⟨cs ++ rest,st.store,
        st.subst.comp [(q.generalizer,close q.args (head.apps (cs.map AUP.call)))]⟩
      have step : Step st next := .dec st q rest cs head _ _ b hw perm e rig el er child ⟨nd,fr⟩
      have lt : weight next.pending < weight st.pending := by
        have eq := weight_perm perm
        have lt := dec_weight q cs head _ _ el er child
        simp only [next,weight_cons,weight_append] at eq ⊢
        omega
      refine ⟨next,?_,step,lt,?_,fun _ => ⟨lt,rfl⟩⟩
      · have ea : q.left.spineArgs = ls.map Prod.fst := by
          rw [el,Term.spineArgs_apps,ha.spineArgs_nil,List.nil_append]
        have eb : q.right.spineArgs = rs.map Prod.fst := by
          rw [er,Term.spineArgs_apps,ha'.spineArgs_nil,List.nil_append]
        have eh : q.left.head = head := by rw [el,Term.head_apps,ha.head_eq]
        unfold stepSelected
        rw [e,ite_eq_right cl,ea,eb,eh,typedArguments_known ls hls,typedArguments_known rs hrs]
        change (computeChildren st.symbols q ls rs).bind _ = _
        rw [run]
        rfl
      · intro ready
        exact False.elim (cl (by simpa [AUP.solReady,e] using ready))

/-- Select the first pending problem satisfying a decidable phase test,
preserving the remaining order. -/
@[expose] def choosePending (test : AUP → Bool) : List AUP → Option (AUP × List AUP)
  | [] => none
  | q :: qs =>
    if test q then some (q,qs)
    else (choosePending test qs).map (fun p => (p.1,q :: p.2))

theorem choosePending_some (test : AUP → Bool) (qs : List AUP) (q : AUP) (rest : List AUP)
    (h : choosePending test qs = some (q,rest)) :
    test q = true ∧ qs.Perm (q :: rest) := by
  induction qs generalizing q rest with
  | nil => cases h
  | cons p ps ih =>
    by_cases e : test p = true
    · simp only [choosePending,e,ite_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨e,.refl _⟩
    · rw [choosePending,ite_eq_right e] at h
      cases run : choosePending test ps with
      | none => rw [run] at h; cases h
      | some pair =>
        rw [run] at h
        obtain ⟨a,b⟩ := pair
        have he := Option.some.inj h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨ht,hp⟩ := ih a b run
        exact ⟨ht,(List.Perm.cons p hp).trans (.swap _ _ _)⟩

theorem choosePending_none (test : AUP → Bool) (qs : List AUP)
    (h : choosePending test qs = none) : ∀ q ∈ qs, test q = false := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons p ps ih =>
    by_cases e : test p = true
    · rw [choosePending,ite_eq_left e] at h
      cases h
    · rw [choosePending,ite_eq_right e] at h
      cases run : choosePending test ps with
      | some pair => rw [run] at h; cases h
      | none =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · cases ee : test q
          · rfl
          · exact False.elim (e ee)
        · exact ih run q hq

/-- Non-Sol-ready AUPs are the pending Dec/Abs work. -/
@[expose] def firstPhaseTest (q : AUP) : Bool := decide (¬ q.solReady)

/-- Reference executable first phase. Fuel is initialized to the input
weight, which decreases strictly at every chosen rule. -/
@[expose] def runDecAbs (st : State) : Nat → Option State
  | 0 => if (choosePending firstPhaseTest st.pending).isNone then some st else none
  | n+1 =>
    match choosePending firstPhaseTest st.pending with
    | none => some st
    | some (q,rest) => do
      let next ← stepSelected st q rest
      runDecAbs next n

theorem pending_nonempty_weight (st : State) (q : AUP) (hq : q ∈ st.pending) :
    0 < weight st.pending := by
  have aux (xs : List AUP) : q ∈ xs → 0 < weight xs := by
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      rw [weight_cons]
      rcases List.mem_cons.mp h with e | h
      · subst x
        have := q.weight_pos
        omega
      · have := ih h
        omega
  exact aux st.pending hq

theorem runDecAbs_correct (st : State) (fuel : Nat) (hw : st.wellFormed)
    (bound : weight st.pending ≤ fuel) :
    ∃ final n, runDecAbs st fuel = some final ∧ StepsWith decAbsPhase st n final ∧
      ∀ q ∈ final.pending, q.solReady := by
  induction fuel generalizing st with
  | zero =>
    cases pick : choosePending firstPhaseTest st.pending with
    | none =>
      refine ⟨st,0,?_,.refl _,?_⟩
      · simp [runDecAbs,pick]
      · intro q hq
        have h := choosePending_none _ _ pick q hq
        by_cases r : q.solReady
        · exact r
        · simp [firstPhaseTest,r] at h
    | some pair =>
      obtain ⟨q,rest⟩ := pair
      have hp := (choosePending_some _ _ _ _ pick).2
      have pos := pending_nonempty_weight st q (hp.mem_iff.mpr List.mem_cons_self)
      exact False.elim (Nat.not_lt_of_ge bound pos)
  | succ fuel ih =>
    cases pick : choosePending firstPhaseTest st.pending with
    | none =>
      refine ⟨st,0,?_,.refl _,?_⟩
      · simp [runDecAbs,pick]
      · intro q hq
        have h := choosePending_none _ _ pick q hq
        by_cases r : q.solReady
        · exact r
        · simp [firstPhaseTest,r] at h
    | some pair =>
      obtain ⟨q,rest⟩ := pair
      obtain ⟨selected,perm⟩ := choosePending_some _ _ _ _ pick
      obtain ⟨next,run,step,lt,_,dec⟩ := stepSelected_correct st q rest hw perm
      have b : weight next.pending ≤ fuel := by omega
      obtain ⟨final,n,done,tail,ready⟩ := ih next step.preservesWellFormed b
      have phase := dec (of_decide_eq_true selected)
      refine ⟨final,n+1,?_,.cons step phase tail,ready⟩
      rw [runDecAbs,pick]
      dsimp only
      rw [run]
      exact done

/-- Reference executable second phase. Every pending item is ready
for Sol, so consume the head of the represented list directly. -/
@[expose] def runSol (st : State) : Nat → Option State
  | 0 => if st.pending.isEmpty then some st else none
  | n+1 =>
    match st.pending with
    | [] => some st
    | q :: rest => do
      let next ← stepSelected st q rest
      runSol next n

theorem runSol_correct (st : State) (fuel : Nat) (hw : st.wellFormed)
    (ready : ∀ q ∈ st.pending, q.solReady) (bound : weight st.pending ≤ fuel) :
    ∃ final n, runSol st fuel = some final ∧ StepsWith solPhase st n final ∧
      final.pending = [] := by
  induction fuel generalizing st with
  | zero =>
    cases e : st.pending with
    | nil => exact ⟨st,0,by simp [runSol,e],.refl _,e⟩
    | cons q rest =>
      have hq : q ∈ st.pending := e ▸ List.mem_cons_self
      have pos := pending_nonempty_weight st q hq
      exact False.elim (Nat.not_lt_of_ge bound pos)
  | succ fuel ih =>
    cases e : st.pending with
    | nil => exact ⟨st,0,by simp [runSol,e],.refl _,e⟩
    | cons q rest =>
      have hq : q ∈ st.pending := e ▸ List.mem_cons_self
      obtain ⟨next,run,step,lt,sol,_⟩ :=
        stepSelected_correct st q rest hw (e ▸ List.Perm.refl _)
      obtain ⟨phase,sub⟩ := sol (ready q hq)
      have b : weight next.pending ≤ fuel := by omega
      obtain ⟨final,n,done,tail,ef⟩ := ih next step.preservesWellFormed
        (fun r hr => ready r (sub r hr)) b
      refine ⟨final,n+1,?_,.cons step phase tail,ef⟩
      rw [runSol,e]
      dsimp only
      rw [run]
      exact done

/-- Execute the three actual phases from a single AUP using bounded
reference recursion and the proved finite-key batch merger. -/
@[expose] def antiUnifyReferenceState (q : AUP) : Option State := do
  let st : State := ⟨[q],[],[]⟩
  let mid ← runDecAbs st (weight st.pending)
  let solved ← runSol mid (weight mid.pending)
  solved.mergeBatched

theorem antiUnifyReferenceState_correct (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.variables) :
    ∃ final n, antiUnifyReferenceState q = some final ∧ Steps ⟨[q],[],[]⟩ n final ∧
      final.terminal := by
  let st : State := ⟨[q],[],[]⟩
  have hw := singleton_initial_wellFormed q qw fresh
  have sc : st.scoped := by
    intro r hr v hv _
    change r ∈ [q] ++ [] at hr
    rw [List.append_nil,List.mem_singleton] at hr
    subst r
    simpa [st,State.opened,State.problems] using hv
  obtain ⟨mid,n,run,da,ready⟩ := runDecAbs_correct st (weight st.pending) hw (Nat.le_refl _)
  obtain ⟨solved,m,runs,sol,empty⟩ := runSol_correct mid (weight mid.pending)
    (da.steps.preservesWellFormed hw) ready (Nat.le_refl _)
  have before := da.steps.append sol.steps
  obtain ⟨final,runm,mer,terminal,_⟩ := solved.mergeBatched_correct
    (before.preservesWellFormed hw) (before.preservesScoped sc) empty
  refine ⟨final,_,?_,before.append mer.steps,terminal⟩
  unfold antiUnifyReferenceState
  change (runDecAbs st (weight st.pending)).bind _ = _
  rw [run]
  change (runSol mid (weight mid.pending)).bind _ = _
  rw [runs]
  exact runm

/-- Apply a recorded Mer update to one term. -/
@[expose] def MerLink.update (l : MerLink) (t : Term) : Term :=
  t.substFree (FiniteSubstitution.apply
    [(l.source.generalizer, l.target.mergeImage l.source l.perm.apply)])

/-- Request only one image from a deferred batch. This avoids rebuilding
the final store and updating every other image after each Mer step. -/
@[expose] def MerPlan.image (p : MerPlan) (st : State) (v : Symbol) : Term :=
  p.links.foldr MerLink.update (st.subst.apply v)

theorem MerPlan.image_eq (p : MerPlan) (st : State) (v : Symbol) :
    p.image st v = (MerPlan.expand st p).subst.apply v := by
  unfold MerPlan.image MerPlan.expand
  simp only
  induction p.links with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldr_cons, List.foldr_cons, MerLink.apply, FiniteSubstitution.comp_apply, ih]
    rfl

/-- Build the Mer plan after the actual first two phases, then request
the sole image required by normalization. -/
@[expose] def antiUnifyImage (q : AUP) : Option Term := do
  let st : State := ⟨[q],[],[]⟩
  let mid ← runDecAbs st (weight st.pending)
  let solved ← runSol mid (weight mid.pending)
  let plan ← solved.merPlan
  return plan.image solved q.generalizer

theorem antiUnifyImage_eq (q : AUP) :
    antiUnifyImage q = (antiUnifyReferenceState q).map (fun s => s.subst.apply q.generalizer) := by
  simp [antiUnifyImage, antiUnifyReferenceState, State.mergeBatched,
    MerPlan.image_eq, Function.comp_def]
  congr 1
  funext mid
  congr 1
  funext solved
  cases solved.merPlan <;> rfl

/-- Fully executable reference anti-unifier. The returned normal
representative is obtained by typed normalization of the actual final
substitution image. This is not the linear-time DAG implementation. -/
@[expose] def antiUnifyReference (q : AUP) : Option Term := do
  let t ← antiUnifyImage q
  if h : t.typeOf [] = some q.metaType then
    some (normalize (Typed.ofType [] t q.metaType h))
  else none

/-- The executable reference algorithm returns an actual least general
Miller pattern of the closed input pair. -/
theorem antiUnifyReference_correct (q : AUP) (qw : q.wellFormed)
    (fresh : q.generalizer ∉ q.variables) :
    ∃ p, antiUnifyReference q = some p ∧ Pattern [] p q.metaType ∧
      Generalizes q.metaType p (close q.args q.left) ∧
      Generalizes q.metaType p (close q.args q.right) ∧
      ∀ u, Pattern [] u q.metaType → Generalizes q.metaType u (close q.args q.left) →
        Generalizes q.metaType u (close q.args q.right) → Generalizes q.metaType u p := by
  obtain ⟨final,n,run,steps,terminal⟩ := antiUnifyReferenceState_correct q qw fresh
  obtain ⟨p,hp,conv,hl,hr,least⟩ := terminal_run_least q qw fresh final n steps terminal
  have eq := (Typed.ofType [] (final.subst.apply q.generalizer)
    q.metaType conv.typed.1).normalize_correct
  have same := eq.1.unique_of_conv hp.1 (eq.2.symm.trans conv)
  refine ⟨p,?_,hp,hl,hr,least⟩
  unfold antiUnifyReference
  rw [antiUnifyImage_eq, run]
  change (if h : (final.subst.apply q.generalizer).typeOf [] = some q.metaType then
    some (normalize (Typed.ofType [] (final.subst.apply q.generalizer) q.metaType h)) else none) = _
  rw [dite_eq_left conv.typed.1,same]

end Papers.higher_order_pattern_anti_unification
