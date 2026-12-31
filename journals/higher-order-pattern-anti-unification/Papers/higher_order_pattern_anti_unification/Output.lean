module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, output of Mer.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Totality, common instantiation and leastness for the compact executor. -/
public import Papers.higher_order_pattern_anti_unification.ReferenceBridge

public section
namespace Papers.higher_order_pattern_anti_unification.Compact

/-- A call has the type of the left input at its disagreement. -/
@[expose] def Accepts (B : Batch) (limit : Nat) (d : Side) (σ : Substitution)
    (r : Hole) (p : Term) :=
  ∃ b, LongNormal r.ctx r.left (.base b) ∧ Pattern r.ctx p (.base b) ∧
    Conv r.ctx (.base b) (p.substFree σ) (choose d r.left r.right) ∧ Oriented B limit r p

/-- Positionwise compatibility between a frame frontier and emitted calls. -/
@[expose] def Matches (B : Batch) (limit : Nat) (d : Side) (σ : Substitution) :
    List Hole → List Term → Prop
  | [], [] => True
  | r :: rs, p :: ps => Accepts B limit d σ r p ∧ Matches B limit d σ rs ps
  | _, _ => False

theorem expand_spec (B : Batch) (d : Side) (σ : Substitution) (limit : Nat)
    (rs : List Hole) (slots : List (Option Template))
    (len : slots.length = rs.length)
    (valid : ∀ (j : Nat) (r : Hole), rs[j]? = some r → ∃ c : Template, slots[j]? = some (some c) ∧
      Accepts B limit d σ r (c.call limit r)) :
    ∃ cs, expand limit rs slots = some cs ∧ Matches B limit d σ rs cs := by
  induction rs generalizing slots with
  | nil =>
    cases slots with
    | nil => exact ⟨[],rfl,True.intro⟩
    | cons _ _ => cases len
  | cons r rs ih =>
    obtain ⟨c,hc,ok⟩ := valid 0 r (by simp)
    cases slots with
    | nil => cases len
    | cons d ds =>
      have e : d = some c := Option.some.inj hc
      subst d
      obtain ⟨cs,run,m⟩ := ih ds (Nat.succ.inj len) (fun j q h => valid (j+1) q h)
      refine ⟨_,?_,show Matches B limit d σ _ (c.call limit r :: cs) from ⟨ok,m⟩⟩
      rw [expand, run]
      rfl

theorem batch_calls {a : Ty} {t s : Term} (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (d : Side) (limit : Nat) :
    let b := batch t s
    ∃ v cs, ∃ θ : FiniteSubstitution, b.templates = some v ∧
      expand limit b.holes v.toList = some cs ∧
      (∀ x, (θ.apply x).typeOf [] = some x.ty) ∧ Matches b limit d θ.apply b.holes cs := by
  obtain ⟨v,run,sz,links⟩ := templates_spec ht hs
  let σ := (instances (batch t s) v d limit).apply
  have sc : ∀ q ∈ (batch t s).holes, q.scoped := fun q h => (hole_info ht hs _ h).1
  have len : v.toList.length = (batch t s).holes.length := by simpa using sz
  have ok (j : Nat) (r : Hole) (hr : (batch t s).holes[j]? = some r) :
      ∃ c : Template, v.toList[j]? = some (some c) ∧
        Accepts (batch t s) limit d σ r (c.call limit r) := by
    obtain ⟨c,hc,link⟩ := links j (List.getElem?_eq_some_iff.mp hr).1
    have hit : some c ∈ v.toList := List.mem_iff_getElem?.mpr ⟨j, by simpa using hc⟩
    have cv := (link.instance sc d limit).2 _ hr σ (instances_apply _ _ _ _ _ hit)
    have orient := link.oriented sc limit r hr
    obtain ⟨_,r',_,he,_,_,hl,_,_,pat⟩ := link
    have e := Option.some.inj (he.symm.trans hr)
    subst r'
    exact ⟨c,by simpa using hc,c.result,hl,pat limit,cv,orient⟩
  obtain ⟨cs,e,m⟩ := expand_spec (batch t s) d σ limit _ _ len ok
  exact ⟨v,cs,_,run,e,instances_typed _ _ _ _ sc sz links,m⟩

/-- Filling a prefix of compatible calls leaves precisely the suffix.
The predicate records the typing and shape required at the root. -/
@[expose] def Delivers (B : Batch) (limit : Nat) (d : Side) (σ : Substitution)
    (f : Frame) (P : Term → Prop) : Prop :=
  ∀ rest calls, Matches B limit d σ (f.pending rest) calls →
    ∃ p tail, f.plug calls = some (p,tail) ∧ P p ∧ Matches B limit d σ rest tail

/-- Intermediate type of a partially filled rigid spine. -/
@[expose] def Fixed (d : Side) (σ θ : Substitution) (Γ : Context) (a : Ty)
    (l r w p : Term) :=
  Neutral Γ p a ∧ Rigid p ∧ PatternShape Γ p ∧
    Conv Γ a (p.substFree σ) (choose d l r) ∧ Conv Γ a (w.substFree θ) p

/-- The computed pattern gives the chosen instance under one substitution. -/
@[expose] def Gives (d : Side) (σ θ : Substitution) (Γ : Context) (a : Ty)
    (l r w p : Term) :=
  Pattern Γ p a ∧ Conv Γ a (p.substFree σ) (choose d l r) ∧ Conv Γ a (w.substFree θ) p

variable {B : Batch} {limit : Nat} {d : Side} {σ θ : Substitution}

theorem delivers_app {Γ : Context} {a b : Ty} {f x : Frame} {l r t s y z : Term}
    (hf : Delivers B limit d σ f (Fixed d σ θ Γ (.arr a b) l r y))
    (hx : Delivers B limit d σ x (Gives d σ θ Γ a t s z)) :
    Delivers B limit d σ (.app f x) (Fixed d σ θ Γ b (.app l t) (.app r s) (.app y z)) := by
  intro rest calls m
  obtain ⟨u,mid,run,⟨n,r,sh,cv,eu⟩,mx⟩ := hf (x.pending rest) calls m
  obtain ⟨v,tail,res,⟨⟨vty,vs⟩,cw,ev⟩,mt⟩ := hx rest mid mx
  refine ⟨.app u v,tail,?_,⟨.app n vty,.app r,.app r sh vs,?_,?_⟩,mt⟩
  · simp [Frame.plug,run,res]
  · have e := (cv.appLeft cw.typed.1).trans (Conv.appRight cv.typed.2 cw)
    cases d <;> exact e
  · exact (eu.appLeft ev.typed.1).trans (Conv.appRight eu.typed.2 ev)

theorem delivers_hole (Γ : Context) (t s : Term) (b : String)
    (h : LongNormal Γ t (.base b)) (v : Term)
    (go : ∀ u, Oriented B limit ⟨Γ,t,s⟩ u → Conv Γ (.base b) (v.substFree θ) u) :
    Delivers B limit d σ (.hole ⟨Γ,t,s⟩) (Gives d σ θ Γ (.base b) t s v) := by
  intro rest calls m
  cases calls with
  | nil => cases m
  | cons p tail =>
    obtain ⟨⟨k,hd,pat,cv,orient⟩,mt⟩ := m
    have e : k = b := Ty.base.inj (Option.some.inj (hd.hasType.symm.trans h.hasType))
    subst k
    exact ⟨_,_,rfl,⟨pat,cv,go p orient⟩,mt⟩

/-- Reassemble the rigid structure around every compatible set of calls. -/
theorem visit_pattern (B : Batch) (limit : Nat)
    (d : Side) (σ : Substitution) (typed : ∀ v, (σ v).typeOf [] = some v.ty)
    {final : State} {Γ : Context} {a : Ty} {t s p : Term}
    (tree : BoundTree final Γ a t s p) (hw : final.wellFormed) (cl : final.storeClashes) :
    let θ := (back B limit final).apply
    ∀ n, t.nodeSize ≤ n → Delivers B limit d σ (visit n Γ t s).1 (Gives d σ θ Γ a t s p) := by
  let θ := (back B limit final).apply
  have closed := back_typed B limit final
  exact BoundTree.rec
    (motive_1 := fun Γ a t s p _ => ∀ n, t.nodeSize ≤ n →
      Delivers B limit d σ (visit n Γ t s).1 (Gives d σ θ Γ a t s p))
    (motive_2 := fun Γ as ts ss ps _ => ∀ n, (ts.map Term.nodeSize).sum ≤ n →
      ∀ b f l r w, Delivers B limit d σ f (Fixed d σ θ Γ (as.foldr Ty.arr (.base b)) l r w) →
        Delivers B limit d σ (branches (visit n Γ) f ts ss).1
          (Fixed d σ θ Γ (.base b) (l.apps ts) (r.apps ss) (w.apps ps)))
    (fun Γ q ρ b hq ty ht hi n size => by
      have tr := BoundTree.leaf Γ q ρ b hq ty ht hi
      have clash := boundTree_leaf_clash final hw cl Γ q ρ b hq ty ht hi
      obtain ⟨l,r,_⟩ := tr.normal hw
      let v := (abstractAll q.args q.call).renameBound ρ
      have aux (x y : Term) (hl : LongNormal Γ x (.base b)) (hr : LongNormal Γ y (.base b))
          (cx : boundClash x y) (le : x.nodeSize ≤ n)
          (go : ∀ u, Oriented B limit ⟨Γ,x,y⟩ u → Conv Γ (.base b) (v.substFree θ) u) :
          Delivers B limit d σ (visit n Γ x y).1 (Gives d σ θ Γ (.base b) x y v) := by
        obtain ⟨_,_,rfl,ha,_⟩ := hl.base_inv.spine
        obtain ⟨_,_,rfl,ka,_⟩ := hr.base_inv.spine
        have eq := common_clash cx
        rw [Term.head_apps,Term.head_apps,ha.head_eq,ka.head_eq] at eq
        cases n with
        | zero => exact False.elim ((Nat.not_lt_of_ge le) (Term.nodeSize_pos _))
        | succ n =>
          simp only [visit,inspect_atom ha,inspect_atom ka,dispatch,eq,
            Bool.false_eq_true,↓reduceIte]
          exact delivers_hole _ _ _ _ hl _ go
      exact aux _ _ l r clash size (fun u => back_leaf B limit final hw q hq b ty Γ ρ ht hi u))
    (fun {Γ a b t s p} _ ih n size => by
      cases n with
      | zero => exact False.elim ((Nat.not_lt_of_ge size) (Term.nodeSize_pos _))
      | succ n =>
        rw [Term.nodeSize] at size
        simp only [visit,inspect,dispatch]
        intro rest calls m
        obtain ⟨u,tail,run,⟨⟨ty,sh⟩,cv,ec⟩,mt⟩ := ih n (by omega) rest calls m
        refine ⟨.lam a u,tail,by simp [Frame.plug,run],⟨⟨.lam ty,.lam sh⟩,?_,?_⟩,mt⟩
        · rw [Term.substFree,Substitution.lift_closed σ typed]
          cases d <;> exact cv.lam
        · rw [Term.substFree,Substitution.lift_closed θ closed]
          exact ec.lam)
    (fun Γ b h as ts ss ps ha rig _ ih n size => by
      cases n with
      | zero => exact False.elim ((Nat.not_lt_of_ge size) (Term.nodeSize_pos _))
      | succ n =>
        rw [Term.nodeSize_apps] at size
        have hh := h.nodeSize_pos
        simp only [visit, inspect_atom ha, dispatch, common_rigid ha rig, ↓reduceIte]
        have fixed : Delivers B limit d σ (.atom h)
            (Fixed d σ θ Γ (as.foldr Ty.arr (.base b)) h h h) := by
          intro rest calls m
          have freeze (τ : Substitution) {x a} (hx : HeadAtom Γ x a) (r : Rigid x) :
              x.substFree τ = x := by
            cases hx <;> first | rfl | cases r
          have e := freeze σ ha rig
          have c : choose d h h = h := by cases d <;> rfl
          refine ⟨_,_,rfl,⟨ha.neutral,rig,?_,by rw [e,c]; exact .refl ha.typeOf,
            by rw [freeze θ ha rig]; exact .refl ha.typeOf⟩,m⟩
          have aux {x d} (hx : HeadAtom Γ x d) (r : Rigid x) : PatternShape Γ x := by
            cases hx with
            | bound _ _ _ => exact .bound _ _
            | const _ => exact .const _ _
            | free _ => cases r
          exact aux ha rig
        intro rest calls m
        obtain ⟨u,tail,run,⟨ty,_,sh,cv,ec⟩,mt⟩ := ih n (by omega) b _ _ _ _ fixed rest calls m
        exact ⟨u,tail,run,⟨⟨.base ty,sh⟩,cv,ec⟩,mt⟩)
    (fun _ _ _ _ _ _ _ _ fixed => fixed)
    (fun {Γ a as t s p ts ss ps} _ _ ih jh n size b f l r w fixed => by
      simp only [List.map_cons, List.sum_cons] at size
      exact jh n (by omega) b _ _ _ _ (delivers_app fixed (ih n (by omega))))
    tree

/-- One finite, closed substitution recovers the chosen side at all holes. -/
theorem materialize_side {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) (d : Side) :
    ∃ p, materialize t s = some p ∧ Pattern [] p a ∧ Generalizes a p (choose d t s) ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨_,_,_,final,refp,_,_,hw,scope,cl,sat,tree,_⟩ := compile_inputs ht hs
  obtain ⟨v,cs,θ,run,exp,typed,m⟩ := batch_calls ht hs d
    (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences))
  rw [batch_holes] at m
  let limit := maxNameBytes (t.freeOccurrences ++ s.freeOccurrences)
  let β := back (batch t s) limit final
  have ready : Delivers (batch t s) limit d θ.apply (compile t s).1
      (Gives d θ.apply β.apply [] a t s refp) := by
    simp only [compile,measure_spec]
    exact visit_pattern (batch t s) limit d θ.apply typed tree hw cl _ (Nat.le_refl _)
  obtain ⟨p,tail,plug,⟨pat,cv,backCv⟩,mt⟩ := ready [] cs m
  cases tail with
  | cons _ _ => cases mt
  | nil =>
    have e : (batch t s).frame.plug cs = some (p,[]) := plug
    exact ⟨p,by simp [materialize,solve,Solution.decode,run,exp,e],pat,⟨θ,typed,cv⟩,
      fun u hu hl hr =>
      generalizes_trans (tree.least hw scope cl sat hu hl hr)
        ⟨β,back_typed _ _ _,backCv⟩⟩

/-- Leastness for the actual two-input executor, by specialization of the reference tree. -/
theorem materialize_least {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    ∃ p, materialize t s = some p ∧ Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨p,e,h,l,least⟩ := materialize_side ht hs .left
  obtain ⟨u,f,_,r,_⟩ := materialize_side ht hs .right
  have eq := Option.some.inj (f.symm.trans e)
  subst u
  exact ⟨p,e,h,l,r,least⟩

theorem materialize_generalizes {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    ∃ p, materialize t s = some p ∧ Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s := by
  obtain ⟨p,e,h,l,r,_⟩ := materialize_least ht hs
  exact ⟨p,e,h,l,r⟩

theorem materialize_pattern {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    ∃ p, materialize t s = some p ∧ Pattern [] p a := by
  obtain ⟨p,e,h,_⟩ := materialize_generalizes ht hs
  exact ⟨p,e,h⟩

/-- The actual shared result decodes to a least general pattern. -/
theorem solve_least {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a) :
    ∃ (v : Solution) (p : Term), solve t s = some v ∧
      v.decode (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences)) = some p ∧
      Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨p,h,rest⟩ := materialize_least ht hs
  cases e : solve t s with
  | none => simp [materialize,e] at h
  | some v => exact ⟨v,p,rfl,by simpa [materialize,e] using h,rest⟩

end Papers.higher_order_pattern_anti_unification.Compact
