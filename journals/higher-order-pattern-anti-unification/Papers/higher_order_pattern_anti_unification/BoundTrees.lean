module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Theorem 3.
Canonical bound-coordinate view of an actual decomposition witness.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.CoordinateChange

public section

namespace Papers.higher_order_pattern_anti_unification

mutual
  /-- Decomposition tree in typed bound coordinates. Every leaf uses an
  actual saturated-store representative embedded in the node's binder
  context. Sol's filtering appears as that embedding, not a fourth
  syntactic constructor in the output tree. -/
  inductive BoundTree (final : State) : Context → Ty → Term → Term → Term → Prop where
    | leaf (Γ : Context) (q : AUP) (ρ : BinderMap) (b : String) :
        q ∈ final.store → q.result = .base b →
        ρ.typed (binderTypes q.args) Γ → ρ.injOn (binderTypes q.args) →
        BoundTree final Γ (.base b)
          ((abstractAll q.args q.left).renameBound ρ)
          ((abstractAll q.args q.right).renameBound ρ)
          ((abstractAll q.args q.call).renameBound ρ)
    | lam {Γ : Context} {a b : Ty} {t s p : Term} :
        BoundTree final (a :: Γ) b t s p →
        BoundTree final Γ (.arr a b) (.lam a t) (.lam a s) (.lam a p)
    | dec (Γ : Context) (b : String) (h : Term) (as : List Ty)
        (ts ss ps : List Term) :
        HeadAtom Γ h (as.foldr Ty.arr (.base b)) → Rigid h →
        BoundTreeList final Γ as ts ss ps →
        BoundTree final Γ (.base b) (h.apps ts) (h.apps ss) (h.apps ps)
  /-- Corresponding typed argument subtrees in a rigid application spine. -/
  inductive BoundTreeList (final : State) :
      Context → List Ty → List Term → List Term → List Term → Prop where
    | nil (Γ : Context) : BoundTreeList final Γ [] [] [] []
    | cons {Γ : Context} {a : Ty} {as : List Ty} {t s p : Term} {ts ss ps : List Term} :
        BoundTree final Γ a t s p → BoundTreeList final Γ as ts ss ps →
        BoundTreeList final Γ (a :: as) (t :: ts) (s :: ss) (p :: ps)
end

theorem BinderMap.typed_comp (ρ τ : BinderMap) (Γ Δ Ξ : Context)
    (hr : ρ.typed Γ Δ) (ht : τ.typed Δ Ξ) : BinderMap.typed (τ ∘ ρ) Γ Ξ :=
  fun i a h => ht _ _ (hr i a h)

theorem BinderMap.injOn_comp (ρ τ : BinderMap) (Γ Δ : Context)
    (hr : ρ.typed Γ Δ) (hi : ρ.injOn Γ) (hj : τ.injOn Δ) :
    BinderMap.injOn (τ ∘ ρ) Γ := by
  intro i hi' j hj' he
  have hiTy := hr i Γ[i] (List.getElem?_eq_getElem hi')
  have hjTy := hr j Γ[j] (List.getElem?_eq_getElem hj')
  exact hi i hi' j hj' (hj _ (List.getElem?_eq_some_iff.mp hiTy).1 _
    (List.getElem?_eq_some_iff.mp hjTy).1 he)

theorem HeadAtom.renameBound {Γ : Context} {t : Term} {a : Ty}
    (h : HeadAtom Γ t a) (Δ : Context) (ρ : BinderMap) (hr : ρ.typed Γ Δ) :
    HeadAtom Δ (t.renameBound ρ) a := by
  cases h with
  | bound i a he => exact .bound _ _ (hr i a he)
  | const v => exact .const _
  | free v => exact .free _

theorem BoundTree.rename {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (h : BoundTree final Γ a t s p) :
    ∀ (Δ : Context) (ρ : BinderMap), ρ.typed Γ Δ → ρ.injOn Γ →
      BoundTree final Δ a (t.renameBound ρ) (s.renameBound ρ) (p.renameBound ρ) :=
  BoundTree.rec
    (motive_1 := fun Γ a t s p _ => ∀ Δ ρ, ρ.typed Γ Δ → ρ.injOn Γ →
      BoundTree final Δ a (t.renameBound ρ) (s.renameBound ρ) (p.renameBound ρ))
    (motive_2 := fun Γ as ts ss ps _ => ∀ Δ ρ, ρ.typed Γ Δ → ρ.injOn Γ →
      BoundTreeList final Δ as (ts.map (Term.renameBound ρ)) (ss.map (Term.renameBound ρ))
        (ps.map (Term.renameBound ρ)))
    (fun Γ q τ b hq ty ht hi Δ ρ hr hj => by
      simp only [Term.renameBound_comp]
      exact .leaf Δ q (ρ ∘ τ) b hq ty (BinderMap.typed_comp τ ρ _ _ _ ht hr)
        (BinderMap.injOn_comp τ ρ _ _ ht hi hj))
    (fun _ ih Δ ρ hr hi => .lam (ih _ ρ.lift (ρ.lift_typed _ Δ _ hr) (ρ.lift_injOn _ _ hi)))
    (fun Γ b head as ts ss ps ha rigid _ ih Δ ρ hr hi => by
      simp only [Term.renameBound_apps]
      exact .dec Δ b _ as _ _ _ (ha.renameBound Δ ρ hr) (rigid.renameBound ρ) (ih Δ ρ hr hi))
    (fun Γ Δ ρ hr hi => .nil _)
    (fun _ _ ih ihs Δ ρ hr hi => .cons (ih Δ ρ hr hi) (ihs Δ ρ hr hi))
    h

/-- Long-normal typed spine construction, including all child argument
types and a neutral atom as the head. -/
theorem neutral_spine (Γ : Context) (f : Term) (as : List Ty) (xs : List Term) (b : Ty)
    (hn : Neutral Γ f (as.foldr Ty.arr b))
    (hargs : ∀ i : Nat, ∀ hi : i < as.length,
      ∃ hx : i < xs.length, LongNormal Γ xs[i] as[i])
    (len : as.length = xs.length) : Neutral Γ (f.apps xs) b := by
  induction as generalizing f xs with
  | nil =>
    cases xs with
    | nil => exact hn
    | cons x xs => exact Nat.noConfusion len
  | cons a as ih =>
    cases xs with
    | nil => exact Nat.noConfusion len
    | cons x xs =>
      obtain ⟨_,hx⟩ := hargs 0 (by simp)
      apply ih (.app f x) xs (.app hn hx)
      · intro i hi
        obtain ⟨h',hp⟩ := hargs (i+1) (by simpa using hi)
        exact ⟨Nat.lt_of_succ_lt_succ h',hp⟩
      · exact Nat.succ.inj len

/-- All three terms of a bound-coordinate tree are η-long normal. -/
theorem BoundTree.normal {final : State} {Γ : Context} {a : Ty} {l r p : Term}
    (h : BoundTree final Γ a l r p) (hw : final.wellFormed) :
    LongNormal Γ l a ∧ LongNormal Γ r a ∧ LongNormal Γ p a := by
  exact BoundTree.rec
    (motive_1 := fun Γ a l r p _ => LongNormal Γ l a ∧ LongNormal Γ r a ∧ LongNormal Γ p a)
    (motive_2 := fun Γ as ts ss ps _ =>
      as.length = ts.length ∧ as.length = ss.length ∧ as.length = ps.length ∧
      ∀ i, ∀ hi : i < as.length, ∃ ht : i < ts.length, ∃ hs : i < ss.length, ∃ hp : i < ps.length,
        LongNormal Γ ts[i] as[i] ∧ LongNormal Γ ss[i] as[i] ∧ LongNormal Γ ps[i] as[i])
    (fun Γ q ρ b hq ty ht hi => by
      have qw := hw.1 q (List.mem_append_right _ hq)
      have fresh : q.generalizer ∉ q.args := by
        intro hm
        exact hw.2.2.1 q (List.mem_append_right _ hq) q (List.mem_append_right _ hq)
          (List.mem_append_left _ (List.mem_append_left _ hm))
      have hl := (qw.2.2.1.abstractAll q.args).renameBound Γ ρ ht
      have hr := (qw.2.2.2.abstractAll q.args).renameBound Γ ρ ht
      have hp := (abstractedCall_pattern q.args q fresh qw.2.1
        (fun _ h => h) qw.1).1.renameBound Γ ρ ht
      rw [ty] at hl hr hp
      exact ⟨hl,hr,hp⟩)
    (fun _ ih => ⟨.lam ih.1,.lam ih.2.1,.lam ih.2.2⟩)
    (fun Γ b head as ts ss ps ha rigid _ ih => by
      have h := ha.neutral
      have ⟨lt,ls,lp,all⟩ := ih
      exact ⟨.base (neutral_spine Γ head as ts (.base b) h
        (fun i hi => by obtain ⟨ht,_,_,hn,_,_⟩ := all i hi; exact ⟨ht,hn⟩) lt),
        .base (neutral_spine Γ head as ss (.base b) h
          (fun i hi => by obtain ⟨_,hs,_,_,hn,_⟩ := all i hi; exact ⟨hs,hn⟩) ls),
        .base (neutral_spine Γ head as ps (.base b) h
          (fun i hi => by obtain ⟨_,_,hp,_,_,hn⟩ := all i hi; exact ⟨hp,hn⟩) lp)⟩)
    (fun Γ => by simp)
    (fun {Γ} {a} {as} {t} {s} {p} {ts} {ss} {ps} _ _ ih ihs => by
      obtain ⟨ht,hs,hp,all⟩ := ihs
      refine ⟨by simp [ht],by simp [hs],by simp [hp],?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨by simp,by simp,by simp,ih⟩
      | succ i =>
        obtain ⟨lt,ls,lp,h1,h2,h3⟩ := all i (Nat.lt_of_succ_lt_succ hi)
        exact ⟨by simpa using lt,by simpa using ls,by simpa using lp,h1,h2,h3⟩)
    h


theorem BinderMap.subvector_agree (vs ws : List Symbol) (nd : ws.Nodup) (i : Nat)
    (hi : i < (binderTypes ws).length) :
    BinderMap.ofNameMap ws vs id i = BinderMap.bindArgs id (ws.map (binderIndex vs)) i := by
  have hi' : i < ws.reverse.length := by simpa [binderTypes] using hi
  let v := ws.reverse[i]
  have e : ws.reverse[i]? = some v := List.getElem?_eq_getElem hi'
  have hv : v ∈ ws := List.mem_reverse.mp (List.mem_of_getElem? e)
  have eq := binderIndex_of_lookup ws nd i v e
  rw [← eq,BinderMap.ofNameMap_index ws vs id v hv,binderSubvector_index vs ws v hv]
  rfl

theorem rigid_abstractedAtom (vs : List Symbol) (h : Term)
    (hr : RigidHead vs h) (a : Ty) (ht : h.typeOf [] = some a) :
    HeadAtom (binderTypes vs) (abstractAll vs h) a := by
  cases h with
  | const v =>
    rw [abstractAll_const]
    have eq : v.ty = a := Option.some.inj ht
    subst a
    exact .const _
  | free v =>
    have hm : v ∈ vs := hr
    rw [abstractAll_free_bound vs v hm]
    have eq : v.ty = a := Option.some.inj ht
    subst a
    exact .bound _ _ (binderIndex_typed vs v hm)
  | bound _ | lam _ _ | app _ _ => exact False.elim hr

private theorem stored_bound_tree (mid final : State) (mw : mid.wellFormed) (ms : mid.scoped)
    (sub : ∀ r ∈ final.store, r ∈ mid.store)
    (q r : AUP) (f : Symbol → Symbol) (hq : q ∈ mid.store) (hr : r ∈ final.store)
    (hf : PermutingMatcher r.args q.args [(r.left,q.left),(r.right,q.right)] f) :
    BoundTree final (binderTypes q.args) q.result
      (abstractAll q.args q.left) (abstractAll q.args q.right)
      (abstractAll q.args (r.call.renameFree f)) := by
  have hr' := sub r hr
  have qw := mw.1 q (List.mem_append_right _ hq)
  have rw := mw.1 r (List.mem_append_right _ hr')
  have fres := store_range_fresh mid ms r q hr' hq
  let ρ := BinderMap.ofNameMap r.args q.args f
  have ht := BinderMap.ofNameMap_typed r.args q.args f hf.mapsInto hf.preservesType
  have hi := BinderMap.ofNameMap_injective r.args q.args f rw.2.1 hf.mapsInto hf.injectiveOn
  obtain ⟨b,hb⟩ := (mw.2.2.2.2 r hr').1
  have ty := mer_results_equal r q f rw qw hf
  have qty : q.result = .base b := ty.symm.trans hb
  have e : r.left.renameFree f = q.left ∧ r.right.renameFree f = q.right := by
    simpa [Problem.left,Problem.right] using hf.termMatches
  have hl := abstractAll_ofNameMap r.args q.args r.left r.result rw.2.2.1.hasType
    f hf.mapsInto hf.preservesType hf.fixesOutside (fun v hv => fres v (List.mem_append_left _ hv))
  have hr'' := abstractAll_ofNameMap r.args q.args r.right r.result rw.2.2.2.hasType
    f hf.mapsInto hf.preservesType hf.fixesOutside (fun v hv => fres v (List.mem_append_right _ hv))
  rw [e.1] at hl
  rw [e.2] at hr''
  have hcall := abstractAll_ofNameMap r.args q.args r.call r.result (r.call_typed rw.1)
    f hf.mapsInto hf.preservesType hf.fixesOutside (by
      intro v hv no
      rcases (r.call_occurrences v).mp hv with e | hm
      · subst v
        exact fun hv => mw.2.2.1 r (List.mem_append_right _ hr') q
          (List.mem_append_right _ hq) (List.mem_append_left _ (List.mem_append_left _ hv))
      · exact False.elim (no hm))
  have h := BoundTree.leaf (final := final) (binderTypes q.args) r ρ b hr hb ht hi
  rw [qty,hl,hr'',hcall]
  exact h

/-- Interpret an actual named decomposition tree in bound coordinates.
Sol becomes an injective embedding from its trimmed binder vector
into the parent's full vector. -/
theorem DecompTree.toBoundTree {mid final : State} {q : AUP} {p : Term}
    (h : DecompTree mid final q p) (mw : mid.wellFormed) (ms : mid.scoped)
    (fw : final.wellFormed) (sub : ∀ r ∈ final.store, r ∈ mid.store) :
    q.wellFormed → BoundTree final (binderTypes q.args) q.result
      (abstractAll q.args q.left) (abstractAll q.args q.right) p := by
  exact DecompTree.rec
    (motive_1 := fun q p _ => q.wellFormed → BoundTree final (binderTypes q.args) q.result
      (abstractAll q.args q.left) (abstractAll q.args q.right) p)
    (motive_2 := fun qs ps _ => ∀ vs : List Symbol, (∀ c ∈ qs, c.args = vs) →
      (∀ c ∈ qs, c.wellFormed) →
      BoundTreeList final (binderTypes vs) (qs.map AUP.result)
        (qs.map fun c => abstractAll vs c.left) (qs.map fun c => abstractAll vs c.right) ps)
    (fun q r f hq hr hf _ => stored_bound_tree mid final mw ms sub q r f hq hr hf)
    (fun q cs head ts ss ps b ty rigid l r child _ ih qw => by
      have ht := dec_body_typed q cs head ts ss qw l child
      rw [ty] at ht
      have ha : (cs.map AUP.call).map (Term.typeOf []) = (cs.map AUP.result).map some := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro c hc
        exact c.call_typed (child.typed c hc).1
      have hhead := apps_head_type [] head _ _ (.base b) ha ht
      have h := BoundTree.dec (final := final) (binderTypes q.args) b (abstractAll q.args head) _
        _ _ ps (rigid_abstractedAtom q.args head rigid _ hhead)
        (rigid_abstractedHead q.args head rigid _ hhead).2.1
        (ih q.args child.args child.typed)
      rw [l,r,ty,abstractAll_apps,abstractAll_apps,← child.lefts,← child.rights,
        List.map_map,List.map_map]
      exact h)
    (fun q a b t s v X p ty l r vty fresh cw tree ih qw => by
      have ft : v ∉ t.freeOccurrences := fun hm => fresh (List.mem_append_left _
        (List.mem_append_right _ (by simpa [l,Term.freeOccurrences] using hm)))
      have fs : v ∉ s.freeOccurrences := fun hm => fresh (List.mem_append_right _
        (by simpa [r,Term.freeOccurrences] using hm))
      have ha := ih cw
      change BoundTree final (binderTypes (q.args ++ [v])) b
        (abstractAll (q.args ++ [v]) (openAt v 0 t))
        (abstractAll (q.args ++ [v]) (openAt v 0 s)) p at ha
      have e : binderTypes (q.args ++ [v]) = v.ty :: binderTypes q.args := by
        simp [binderTypes,List.map_append,List.reverse_append]
      rw [e] at ha
      rw [ty,l,r,← vty,abstractAll_open_lam q.args v t ft,abstractAll_open_lam q.args v s fs]
      exact .lam ha)
    (fun q Y p b ty cl cw tree ih qw => by
      let c := solChild q Y
      have sub' : ∀ v ∈ c.args, v ∈ q.args := fun _ hv => (List.mem_filter.mp hv).1
      have ht := BinderMap.ofNameMap_typed c.args q.args id (fun v hv => sub' v hv) (fun _ => rfl)
      have hi := BinderMap.ofNameMap_injective c.args q.args id cw.2.1
        (fun v hv => sub' v hv) (fun x _ y _ he => he)
      have h' := (ih cw).rename (binderTypes q.args) _ ht hi
      have hl := abstractAll_subvector q.args c.args q.left q.result qw.2.2.1.hasType sub'
        (fun v hv hm => List.mem_filter.mpr ⟨hm,decide_eq_true (Or.inl hv)⟩)
      have hr := abstractAll_subvector q.args c.args q.right q.result qw.2.2.2.hasType sub'
        (fun v hv hm => List.mem_filter.mpr ⟨hm,decide_eq_true (Or.inr hv)⟩)
      have hnorm := (ih cw).normal fw
      change LongNormal (binderTypes c.args) (abstractAll c.args q.left) c.result ∧
        LongNormal (binderTypes c.args) (abstractAll c.args q.right) c.result ∧
        LongNormal (binderTypes c.args) p c.result at hnorm
      have eq (t : Term) (ht : LongNormal (binderTypes c.args) t c.result) :
          t.renameBound (BinderMap.ofNameMap c.args q.args id) =
            t.renameBound (BinderMap.bindArgs id (c.args.map (binderIndex q.args))) :=
        ht.renameBound_agree _ _ (BinderMap.subvector_agree q.args c.args cw.2.1)
      change BoundTree final (binderTypes q.args) q.result
        ((abstractAll c.args q.left).renameBound (BinderMap.ofNameMap c.args q.args id))
        ((abstractAll c.args q.right).renameBound (BinderMap.ofNameMap c.args q.args id))
        (p.renameBound (BinderMap.ofNameMap c.args q.args id)) at h'
      rw [eq _ hnorm.1,eq _ hnorm.2.1,eq _ hnorm.2.2,hl,hr] at h'
      exact h')
    (fun vs _ _ => .nil _)
    (fun {q} {p} {qs} {ps} _ _ ih ihs vs same wf => by
      have hq := ih (wf q List.mem_cons_self)
      have ht := ihs vs (fun c hc => same c (List.mem_cons_of_mem _ hc))
        (fun c hc => wf c (List.mem_cons_of_mem _ hc))
      rw [same q List.mem_cons_self] at hq
      exact .cons hq ht)
    h

end Papers.higher_order_pattern_anti_unification
