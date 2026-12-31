module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1
and Theorem 3. Calls under their actual enclosing binder vector.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.ComposedMerge

public section

namespace Papers.higher_order_pattern_anti_unification

theorem LongNormal.bindLams {Γ : Context} {t : Term} {a : Ty} (vs : List Symbol)
    (h : LongNormal (binderTypes vs ++ Γ) t a) :
    LongNormal Γ (bindLams vs t) (arrowVector vs a) := by
  induction vs generalizing Γ with
  | nil => exact h
  | cons v vs ih =>
    have h' : LongNormal (binderTypes vs ++ v.ty :: Γ) t a := by
      simpa [binderTypes_cons,List.append_assoc] using h
    exact .lam (ih h')

theorem bindLams_append (vs ws : List Symbol) (t : Term) :
    bindLams (vs ++ ws) t = bindLams vs (bindLams ws t) := by
  simp [bindLams,List.foldr_append]

theorem Term.peel_bindLams (vs : List Symbol) (t : Term) :
    (bindLams vs t).peelLams vs.length = t := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

theorem BinderMap.bindArgs_lookup (ρ : BinderMap) (is : List Nat) (k : Nat)
    (h : k < is.length) : ρ.bindArgs is k = is.reverse[k]'(by simpa using h) := by
  induction is generalizing ρ k with
  | nil => simp at h
  | cons i is ih =>
    change (ρ.extend i).bindArgs is k = (i :: is).reverse[k]'_
    by_cases lt : k < is.length
    · rw [ih _ _ lt]
      simp only [List.reverse_cons]
      exact (List.getElem_append_left (by simpa using lt)).symm
    · have eq : k = is.length := by simp at h; omega
      subst k
      have aux : ∀ (l : List Nat) (ρ : BinderMap) (k : Nat),
          ρ.bindArgs l (l.length+k) = ρ k := by
        intro l
        induction l with
        | nil => intro ρ k; simp [BinderMap.bindArgs]
        | cons x l ih =>
          intro ρ k
          change (ρ.extend x).bindArgs l (l.length+1+k) = ρ k
          have e : l.length+1+k = l.length+(k+1) := by omega
          rw [e,ih]
          rfl
      have e := aux is (ρ.extend i) 0
      simpa [List.reverse_cons,List.getElem_append_right, BinderMap.extend] using e

/-- Supplying the full binder vector back to a closed call yields the
identity on its valid body indices. -/
theorem BinderMap.bindArgs_full_identity (vs : List Symbol) (nd : vs.Nodup) :
    ∀ i, i < (binderTypes vs).length →
      (BinderMap.bindArgs id (vs.map (binderIndex vs))) i = i := by
  intro i hi
  have lt : i < vs.length := by simpa [binderTypes] using hi
  rw [BinderMap.bindArgs_lookup id _ i (by simpa using lt)]
  simp only [← List.map_reverse,List.getElem_map]
  let v : Symbol := vs.reverse[i]'(by simpa using lt)
  have hv : v ∈ vs := List.mem_reverse.mp (List.getElem_mem _)
  have e := binderIndex_lookup vs v hv
  have ei : vs.reverse[i]? = some v := List.getElem?_eq_getElem (by simpa using lt)
  have inj : (vs.reverse).Nodup := (List.reverse_perm vs).nodup_iff.mpr nd
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp e).1 inj).mp (e.trans ei.symm)

/-- The bound-coordinate view of a named AUP call. -/
theorem abstractedCall_eq (vs : List Symbol) (q : AUP)
    (fresh : q.generalizer ∉ vs) (sub : ∀ w ∈ q.args, w ∈ vs) :
    abstractAll vs q.call = etaExpand q.result
      ((Term.free q.generalizer).apps
        (q.args.map fun w => etaExpand w.ty (.bound (binderIndex vs w)))) := by
  unfold AUP.call
  rw [abstractAll_etaExpand,abstractAll_apps,abstractAll_free_rigid vs _ fresh,List.map_map]
  congr 2
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,abstractAll_etaExpand,abstractAll_free_bound vs w (sub w hw)]

/-- Substituting a typed closed image into a normalized call in bound
coordinates gives its normalized peeled body in the requested enclosing
binder vector. The embedding is derived from the actual argument names. -/
theorem abstractedCall_instance (vs : List Symbol) (q : AUP)
    (fresh : q.generalizer ∉ vs) (sub : ∀ w ∈ q.args, w ∈ vs)
    (qw : q.wellFormed) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty)
    (p : Term) (hp : LongNormal (binderTypes q.args) p q.result)
    (cv : Conv [] q.generalizer.ty (σ q.generalizer) (bindLams q.args p)) :
    LongNormal (binderTypes vs)
      (p.renameBound (BinderMap.bindArgs id (q.args.map (binderIndex vs)))) q.result ∧
    Conv (binderTypes vs) q.result ((abstractAll vs q.call).substFree σ)
      (p.renameBound (BinderMap.bindArgs id (q.args.map (binderIndex vs)))) := by
  let args := q.args.map fun w => etaExpand w.ty (.bound (binderIndex vs w))
  let raw := (Term.free q.generalizer).apps args
  have ha := binderArguments vs q.args sub
  have ht : raw.typeOf (binderTypes vs) = some q.result := by
    exact (neutralBinderApps vs q.args (.free q.generalizer) q.result
      (by rw [← show q.generalizer.ty = arrowVector q.args q.result
        from qw.1]; exact .free _ _) sub).hasType
  have hσ' : ∀ v, (σ v).typeOf (binderTypes vs) = some v.ty :=
    fun v => ((Conv.refl (hσ v)).weakenClosed _).typed.1
  have c1 := (etaExpand_conv (binderTypes vs) q.result raw ht).substFree σ hσ'
  have argsFixed : args.map (Term.substFree σ) = args := ha.substFree_fixed σ
  unfold raw at c1
  rw [Term.substFree_apps,Term.substFree,argsFixed] at c1
  have c2 := (cv.weakenClosed (binderTypes vs)).apps_fixed args q.result c1.typed.2
  have closed : LongNormal [] (bindLams q.args p) (arrowVector q.args q.result) :=
    LongNormal.bindLams q.args (by simpa using hp)
  obtain ⟨hn,c3⟩ := long_apply_renamed ha [] id (bindLams q.args p) _ q.result closed
    (by intro i a h; simp at h) (by simpa [Term.renameBound_id] using c2.typed.2)
  simp only [List.length_map,Term.peel_bindLams] at hn
  simp only [Term.renameBound_id,List.length_map,Term.peel_bindLams] at c3
  rw [abstractedCall_eq vs q fresh sub]
  exact ⟨hn,c1.trans (c2.trans c3)⟩


theorem LongNormal.bindLams_inv {Γ : Context} {t : Term} {a : Ty} (vs : List Symbol)
    (h : LongNormal Γ (Papers.higher_order_pattern_anti_unification.bindLams vs t)
      (arrowVector vs a)) :
    LongNormal (binderTypes vs ++ Γ) t a := by
  induction vs generalizing Γ with
  | nil => exact h
  | cons v vs ih =>
    have h' : LongNormal Γ (.lam v.ty (Papers.higher_order_pattern_anti_unification.bindLams
      vs t)) (.arr v.ty (arrowVector vs a)) := h
    cases h' with
    | lam hbody =>
      have hb := ih hbody
      simpa [binderTypes_cons,List.append_assoc] using hb

theorem bindLams_substFree (vs : List Symbol) (t : Term) (σ : Substitution)
    (hσ : ∀ v, (σ v).typeOf [] = some v.ty) :
    (bindLams vs t).substFree σ = bindLams vs (t.substFree σ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change Term.lam v.ty ((bindLams vs t).substFree σ.lift) = _
    rw [Substitution.lift_closed σ hσ,ih]
    rfl

theorem Conv.bindLams {Γ : Context} {t u : Term} {a : Ty} (vs : List Symbol)
    (h : Conv (binderTypes vs ++ Γ) a t u) :
    Conv Γ (arrowVector vs a) (bindLams vs t) (bindLams vs u) := by
  induction vs generalizing Γ with
  | nil => exact h
  | cons v vs ih =>
    have h' : Conv (binderTypes vs ++ v.ty :: Γ) a t u := by
      simpa [binderTypes_cons,List.append_assoc] using h
    exact (ih h').lam

/-- Factor an actual finite derivation's substitution into the old
accumulator followed by the finite composition of its singleton deltas.
The equality is extensional, not equality of redundant association lists. -/
theorem Steps.subst_factor {st final : State} {n : Nat} (h : Steps st n final) :
    ∃ τ : FiniteSubstitution, (∀ v, (τ.apply v).typeOf [] = some v.ty) ∧
      final.subst.apply = st.subst.apply.comp τ.apply := by
  induction h with
  | refl st =>
    refine ⟨[],fun _ => rfl,?_⟩
    funext v
    exact (Term.substFree_id _).symm
  | cons h _ ih =>
    obtain ⟨v,rhs,eq,hp⟩ := h.deltaPattern
    obtain ⟨τ,ht,he⟩ := ih
    let θ : FiniteSubstitution := [(v,rhs)]
    refine ⟨θ.comp τ,finite_comp_typed θ τ (singleton_typed _ _ hp.1.hasType) ht,?_⟩
    rw [he,eq,FiniteSubstitution.comp_apply,FiniteSubstitution.comp_apply]
    funext v
    exact (Term.substFree_comp _ _ _).symm

/-- Merge-only sequences can only delete stored problems, never add them. -/
theorem StepsWith.merge_store_subset {st final : State} {n : Nat}
    (h : StepsWith mergePhase st n final) : ∀ q ∈ final.store, q ∈ st.store := by
  induction h with
  | refl => exact fun _ h => h
  | cons hs phase rest ih =>
    intro q hq
    have hm := ih q hq
    cases hs with
    | dec p rest cs head ts ss b wf hp ty hr hl hright hc fr =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | abs p rest a b u v x X wf hp ty hu hv xty fr Xty =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | sol p rest Y b wf hp ty cl fr yty =>
      rw [phase.1] at hp
      exact False.elim (Nat.noConfusion hp.length_eq)
    | mer p r rest f wf hp mat =>
      apply hp.mem_iff.mpr
      rcases List.mem_cons.mp hm with e | hm
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

end Papers.higher_order_pattern_anti_unification
