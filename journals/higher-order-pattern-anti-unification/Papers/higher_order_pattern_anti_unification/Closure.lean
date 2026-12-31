module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 4.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent Lean representation of closure by first free occurrence.
-/

public import Papers.higher_order_pattern_anti_unification.Matcher

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Convert a free variable into a binder at depth k. Existing bound
indices that cross the inserted binder are raised. -/
@[expose] def abstractFree (v : Symbol) (k : Nat) : Term → Term
  | .bound i => .bound (if i < k then i else i + 1)
  | .free w => if v = w then .bound k else .free w
  | .const c => .const c
  | .lam a b => .lam a (abstractFree v (k + 1) b)
  | .app t u => .app (abstractFree v k t) (abstractFree v k u)

/-- Abstract the selected free symbols and bind them by lambdas in the given order. -/
@[expose] def close (vs : List Symbol) (t : Term) : Term :=
  vs.foldr (fun v b => .lam v.ty (abstractFree v 0 b)) t


/-- A variable remaining free after abstraction must originally have been free. -/
theorem freeOccurrences_abstract_subset (v : Symbol) (k : Nat) (t : Term) :
    ∀ w ∈ (abstractFree v k t).freeOccurrences, w ∈ t.freeOccurrences := by
  induction t generalizing k with
  | bound i => simp [abstractFree, Term.freeOccurrences]
  | const c => simp [abstractFree, Term.freeOccurrences]
  | free u =>
    by_cases h : v = u <;> simp [abstractFree, Term.freeOccurrences, h]
  | lam a b ih => simpa [abstractFree, Term.freeOccurrences] using ih (k + 1)
  | app f x ihf ihx =>
    intro w hw
    simp only [abstractFree, Term.freeOccurrences, List.mem_append] at hw ⊢
    exact hw.elim (fun h => Or.inl (ihf k w h)) (fun h => Or.inr (ihx k w h))

theorem freeOccurrences_close_subset (vs : List Symbol) (t : Term) :
    ∀ w ∈ (close vs t).freeOccurrences, w ∈ t.freeOccurrences := by
  induction vs with
  | nil => simp [close]
  | cons v vs ih =>
    intro w hw
    exact ih w (freeOccurrences_abstract_subset v 0 (close vs t) w hw)

/-- Abstracting after a renaming agrees with renaming after abstraction if
the image of the binder does not collide with other free occurrences. -/
theorem abstract_rename (f : Symbol → Symbol) (v : Symbol) (k : Nat) (t : Term)
    (fresh : ∀ w ∈ t.freeOccurrences, f v = f w → v = w) :
    abstractFree (f v) k (t.renameFree f) =
      (abstractFree v k t).renameFree f := by
  induction t generalizing k with
  | bound i => rfl
  | const c => rfl
  | free w =>
    by_cases e : v = w
    · subst w
      simp [abstractFree, Term.renameFree]
    · have ne : f v ≠ f w := fun h => e (fresh w (by simp [Term.freeOccurrences]) h)
      simp [abstractFree, Term.renameFree, e, ne]
  | lam a b ih =>
    simp only [abstractFree, Term.renameFree]
    rw [ih (k + 1) fresh]
  | app a b iha ihb =>
    simp only [abstractFree, Term.renameFree]
    rw [iha k (fun w hw => fresh w (List.mem_append_left _ hw)),
        ihb k (fun w hw => fresh w (List.mem_append_right _ hw))]

/-- The closure of renamed terms in a corresponding binder order is equal
to the renaming of the original closure. This carefully accounts for
the source free occurrences, not merely the binder lists. -/
theorem close_rename (f : Symbol → Symbol) (vs : List Symbol) (t : Term)
    (ty : ∀ v ∈ vs, (f v).ty = v.ty)
    (fresh : ∀ v ∈ vs, ∀ w ∈ t.freeOccurrences, f v = f w → v = w) :
    close (vs.map f) (t.renameFree f) = (close vs t).renameFree f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, close, List.foldr_cons, Term.renameFree]
    rw [show List.foldr (fun v b => Term.lam v.ty (abstractFree v 0 b)) (t.renameFree f)
        (vs.map f) = (close vs t).renameFree f from ih
          (fun u hu => ty u (List.mem_cons_of_mem _ hu))
          (fun u hu => fresh u (List.mem_cons_of_mem _ hu))]
    rw [ty v (by simp)]
    rw [abstract_rename f v 0 (close vs t)
      (fun w hw => fresh v (by simp) w (freeOccurrences_close_subset vs t w hw))]
    rfl


theorem freeOccurrences_abstract_iff (v w : Symbol) (k : Nat) (t : Term) :
    w ∈ (abstractFree v k t).freeOccurrences ↔
      w ∈ t.freeOccurrences ∧ w ≠ v := by
  induction t generalizing k with
  | bound i => simp [abstractFree, Term.freeOccurrences]
  | const c => simp [abstractFree, Term.freeOccurrences]
  | free u =>
    by_cases h : v = u
    · subst u
      simp [abstractFree, Term.freeOccurrences]
    · simp [abstractFree, Term.freeOccurrences, h]
      intro e
      exact fun hw => h (hw.symm.trans e)
  | lam a b ih => exact ih (k + 1)
  | app f x ihf ihx =>
    simp only [abstractFree, Term.freeOccurrences, List.mem_append, ihf, ihx]
    exact ⟨fun h => h.elim (fun h => ⟨Or.inl h.1, h.2⟩)
      (fun h => ⟨Or.inr h.1, h.2⟩),
      fun h => h.1.elim (fun e => Or.inl ⟨e, h.2⟩) (fun e => Or.inr ⟨e, h.2⟩)⟩

theorem freeOccurrences_close_iff (vs : List Symbol) (t : Term) (w : Symbol) :
    w ∈ (close vs t).freeOccurrences ↔ w ∈ t.freeOccurrences ∧ w ∉ vs := by
  induction vs with
  | nil => simp [close]
  | cons v vs ih =>
    change w ∈ (abstractFree v 0 (close vs t)).freeOccurrences ↔ _
    rw [freeOccurrences_abstract_iff, ih]
    simp only [List.mem_cons, not_or]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

theorem mem_selectedOrder (D : List Symbol) (ts : List Term) (v : Symbol) :
    v ∈ selectedOrder D ts ↔ v ∈ occurrences ts ∧ v ∈ D := by
  simp [selectedOrder, List.mem_filter]

/-- First occurrence order commutes with an injective map on the values
actually occurring in the list. -/
theorem eraseDups_map_on (f : Symbol → Symbol) :
    (xs : List Symbol) →
    (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) →
    (xs.map f).eraseDups = xs.eraseDups.map f
  | [], _ => rfl
  | x :: xs, inj => by
    simp only [List.map_cons, List.eraseDups_cons]
    congr 1
    rw [List.filter_map]
    have eqfilter : xs.filter ((fun b => !b == f x) ∘ f) =
        xs.filter (fun b => !b == x) := by
      apply List.filter_congr
      intro b hb
      simp only [Function.comp_apply]
      by_cases h : b = x
      · subst b
        simp
      · have h' : f b ≠ f x := fun e => h
          (inj b (List.mem_cons_of_mem _ hb) x (by simp) e)
        rw [beq_eq_false_iff_ne.mpr h', beq_eq_false_iff_ne.mpr h]
    rw [eqfilter]
    apply eraseDups_map_on
    intro a ha b hb e
    exact inj a (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1)
      b (List.mem_cons_of_mem _ (List.mem_filter.mp hb).1) e
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)


/-- Freshness necessary for the paper's closing construction: no source
occurrence left rigid is a selected range variable. In the Mer rule the
selected symbols stand for globally fresh opened binders. -/
@[expose] def RangeFresh (D R : List Symbol) (t : Term) : Prop :=
  ∀ w ∈ t.freeOccurrences, w ∉ D → w ∉ R

theorem selectedOrder_match (D R : List Symbol) (t s : Term) (f : Symbol → Symbol)
    (h : PermutingMatcher D R [(t,s)] f) (fresh : RangeFresh D R t) :
    selectedOrder R [s] = (selectedOrder D [t]).map f := by
  have he : s = t.renameFree f := by
    simpa [Problem.left, Problem.right] using h.termMatches.symm
  simp only [selectedOrder, occurrences, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [he, freeOccurrences_rename, List.filter_map]
  have eqfilter : t.freeOccurrences.filter ((fun x => decide (x ∈ R)) ∘ f) =
      t.freeOccurrences.filter (fun x => decide (x ∈ D)) := by
    apply List.filter_congr
    intro x hx
    simp only [Function.comp_apply]
    by_cases hd : x ∈ D
    · simp [hd, h.mapsInto x hd]
    · have hn := fresh x hx hd
      rw [h.fixesOutside x hd]
      simp [hd, hn]
  rw [eqfilter]
  apply eraseDups_map_on
  intro a ha b hb e
  exact h.injectiveOn a (of_decide_eq_true (List.mem_filter.mp ha).2)
    b (of_decide_eq_true (List.mem_filter.mp hb).2) e

theorem renameFree_id (t : Term) : t.renameFree id = t := by
  induction t <;> simp [Term.renameFree, *]

/-- The forward implication of Lemma 4 with an explicit freshness premise,
on the domain of its occurrence hypothesis. The equality is literal equality
of the de Bruijn closure representations. -/
theorem fresh_closure_of_matcher (D R : List Symbol) (t s : Term) (f : Symbol → Symbol)
    (present : ∀ x ∈ D, x ∈ t.freeOccurrences)
    (h : PermutingMatcher D R [(t,s)] f) (fresh : RangeFresh D R t) :
    close (selectedOrder D [t]) t = close (selectedOrder R [s]) s := by
  have he : s = t.renameFree f := by
    simpa [Problem.left, Problem.right] using h.termMatches.symm
  have c := close_rename f (selectedOrder D [t]) t
    (fun v _ => h.preservesType v)
    (by
      intro v hv w hw eq
      have vd := ((mem_selectedOrder D [t] v).mp hv).2
      by_cases wd : w ∈ D
      · exact h.injectiveOn v vd w wd eq
      · have wr := fresh w hw wd
        exact False.elim (wr ((h.fixesOutside w wd) ▸ eq ▸ h.mapsInto v vd)))
  rw [selectedOrder_match D R t s f h fresh, he, c]
  have e : (close (selectedOrder D [t]) t).renameFree f =
      (close (selectedOrder D [t]) t).renameFree id := by
    apply renameFree_agrees
    intro v hv
    obtain ⟨ho, hs⟩ := (freeOccurrences_close_iff _ _ _).mp hv
    apply h.fixesOutside
    intro hd
    exact hs ((mem_selectedOrder D [t] v).mpr
      ⟨by simpa [occurrences] using present v hd, hd⟩)
  rw [e, renameFree_id]


/-- Replace one inserted binder by a free symbol, undoing its index shift. -/
@[expose] def openAt (v : Symbol) (k : Nat) : Term → Term
  | .bound i => if i < k then .bound i else if i = k then .free v else .bound (i - 1)
  | .free w => .free w
  | .const c => .const c
  | .lam a b => .lam a (openAt v (k + 1) b)
  | .app t u => .app (openAt v k t) (openAt v k u)

theorem open_abstract (v : Symbol) (k : Nat) (t : Term) :
    openAt v k (abstractFree v k t) = t := by
  induction t generalizing k with
  | bound i =>
    by_cases h : i < k
    · simp [abstractFree, openAt, h]
    · have h' : ¬ i + 1 < k := by omega
      have h'' : i + 1 ≠ k := by omega
      simp [abstractFree, openAt, h, h', h'']
  | free w =>
    by_cases h : v = w
    · subst w
      simp [abstractFree, openAt]
    · simp [abstractFree, openAt, h]
  | const c => rfl
  | lam a b ih => simp [abstractFree, openAt, ih]
  | app f x ihf ihx => simp [abstractFree, openAt, ihf, ihx]

theorem close_injective (vs : List Symbol) (t s : Term)
    (h : close vs t = close vs s) : t = s := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    change Term.lam v.ty (abstractFree v 0 (close vs t)) =
      Term.lam v.ty (abstractFree v 0 (close vs s)) at h
    have e := (Term.lam.inj h).2
    have e' := congrArg (openAt v 0) e
    rw [open_abstract, open_abstract] at e'
    exact ih e'

/-- A term's leading lambda types. -/
@[expose] def Term.leadingTypes : Term → List Ty
  | .lam a b => a :: b.leadingTypes
  | _ => []

/-- Argument types from the curried arrow chain, in application order. -/
@[expose] def Ty.leadingArgs : Ty → List Ty
  | .arr a b => a :: b.leadingArgs
  | .base _ => []

theorem neutral_no_lambda {Γ : Context} {t : Term} {a : Ty} (h : Neutral Γ t a) :
    t.leadingTypes = [] := by cases h <;> rfl

theorem long_leadingTypes {Γ : Context} {t : Term} {a : Ty} (h : LongNormal Γ t a) :
    t.leadingTypes = a.leadingArgs := by
  induction h using LongNormal.rec (motive_2 := fun _ _ _ _ => True) with
  | base h _ => exact neutral_no_lambda h
  | lam h ih => simp [Term.leadingTypes, Ty.leadingArgs, ih]
  | bound | free | const | app => trivial

theorem abstract_leadingTypes (v : Symbol) (k : Nat) (t : Term) :
    (abstractFree v k t).leadingTypes = t.leadingTypes := by
  induction t generalizing k with
  | bound i => rfl
  | free w => by_cases h : v = w <;> simp [abstractFree, Term.leadingTypes, h]
  | const c => rfl
  | lam a b ih => simp [abstractFree, Term.leadingTypes, ih]
  | app f x => rfl

theorem close_leadingTypes (vs : List Symbol) (t : Term) :
    (close vs t).leadingTypes = vs.map Symbol.ty ++ t.leadingTypes := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change v.ty :: (abstractFree v 0 (close vs t)).leadingTypes = _
    rw [abstract_leadingTypes, ih]
    rfl

theorem close_types_equal (xs ys : List Symbol) (t s : Term) (a : Ty)
    (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (e : close xs t = close ys s) :
    xs.map Symbol.ty = ys.map Symbol.ty := by
  have he := congrArg Term.leadingTypes e
  rw [close_leadingTypes, close_leadingTypes, long_leadingTypes ht, long_leadingTypes hs] at he
  exact List.append_cancel_right he


theorem eraseDups_nodup : (xs : List Symbol) → xs.eraseDups.Nodup
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · intro h
      have h' := List.mem_filter.mp (List.mem_eraseDups.mp h)
      simpa using h'.2
    · exact eraseDups_nodup _
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Align two lists positionally, fixing symbols outside the first list.
The proofs below establish the permutation when their types agree and
both lists have no repeated symbols. -/
@[expose] def align : List Symbol → List Symbol → Symbol → Symbol
  | x :: xs, y :: ys, v => if v = x then y else align xs ys v
  | _, _, v => v

theorem align_outside (xs ys : List Symbol) (v : Symbol) (h : v ∉ xs) :
    align xs ys v = v := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hx : v ≠ x := fun e => h (e ▸ List.mem_cons_self)
      have hs : v ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
      simp [align, hx, ih ys hs]

theorem align_map (xs ys : List Symbol) (nd : xs.Nodup)
    (types : xs.map Symbol.ty = ys.map Symbol.ty) :
    xs.map (align xs ys) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at types
    | cons y ys =>
      have et := (List.cons.inj types).2
      obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, align, ↓reduceIte]
      congr 1
      calc
        _ = xs.map (align xs ys) := by
          apply List.map_congr_left
          intro v hv
          have ne : v ≠ x := fun e => hn (e ▸ hv)
          rw [ite_eq_right_iff]
          exact fun h => False.elim (ne h)
        _ = ys := ih ys hnd et

theorem align_types (xs ys : List Symbol) (nd : xs.Nodup)
    (types : xs.map Symbol.ty = ys.map Symbol.ty) (v : Symbol) :
    (align xs ys v).ty = v.ty := by
  by_cases hv : v ∈ xs
  · have e := congrArg (List.map Symbol.ty) (align_map xs ys nd types)
    rw [List.map_map, ← types] at e
    exact List.map_inj_left.mp e v hv
  · simp [align_outside xs ys v hv]

theorem injOn_of_nodup_map (f : Symbol → Symbol) (xs : List Symbol)
    (nd : (xs.map f).Nodup) : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
    intro a ha b hb e
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · exact hb.symm
      · exact False.elim (hn (List.mem_map.mpr ⟨b, hb, e.symm⟩))
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact False.elim (hn (List.mem_map.mpr ⟨a, ha, e⟩))
      · exact ih hnd a ha b hb e

/-- Converse of the fresh closure implication. The two terms are in long
normal form with the same type, and every selected variable occurs in its
respective term. A positional permutation is constructed, not postulated. -/
theorem matcher_of_fresh_closure (D R : List Symbol) (t s : Term) (a : Ty)
    (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (presentD : ∀ x ∈ D, x ∈ t.freeOccurrences)
    (presentR : ∀ y ∈ R, y ∈ s.freeOccurrences)
    (fresh : RangeFresh D R t)
    (e : close (selectedOrder D [t]) t = close (selectedOrder R [s]) s) :
    ∃ f, PermutingMatcher D R [(t,s)] f := by
  let xs := selectedOrder D [t]
  let ys := selectedOrder R [s]
  let f := align xs ys
  have dx : ∀ x, x ∈ xs ↔ x ∈ D := by
    intro x
    rw [show xs = selectedOrder D [t] from rfl, mem_selectedOrder]
    simp only [occurrences, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨And.right, fun h => ⟨presentD x h, h⟩⟩
  have ry : ∀ y, y ∈ ys ↔ y ∈ R := by
    intro y
    rw [show ys = selectedOrder R [s] from rfl, mem_selectedOrder]
    simp only [occurrences, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨And.right, fun h => ⟨presentR y h, h⟩⟩
  have ndx : xs.Nodup := eraseDups_nodup _
  have ndy : ys.Nodup := eraseDups_nodup _
  have types : xs.map Symbol.ty = ys.map Symbol.ty := close_types_equal xs ys t s a ht hs e
  have m : xs.map f = ys := align_map xs ys ndx types
  have hty : ∀ v, (f v).ty = v.ty := align_types xs ys ndx types
  have hfix : ∀ v, v ∉ D → f v = v :=
    fun v hv => align_outside xs ys v (fun hx => hv ((dx v).mp hx))
  have hmap : ∀ x ∈ D, f x ∈ R := by
    intro x hx
    apply (ry _).mp
    rw [← m]
    exact List.mem_map.mpr ⟨x, (dx x).mpr hx, rfl⟩
  have honto : ∀ y ∈ R, ∃ x ∈ D, f x = y := by
    intro y hy
    have h := (ry y).mpr hy
    rw [← m] at h
    obtain ⟨x, hx, e⟩ := List.mem_map.mp h
    exact ⟨x, (dx x).mp hx, e⟩
  have hinj : ∀ x ∈ D, ∀ y ∈ D, f x = f y → x = y := by
    intro x hx y hy
    apply injOn_of_nodup_map f xs (m ▸ ndy) x ((dx x).mpr hx) y ((dx y).mpr hy)
  refine ⟨f, hmap, honto, hinj, hty, hfix, ?_⟩
  have c := close_rename f xs t (fun v _ => hty v) (by
    intro v hv w hw eq
    have vd := (dx v).mp hv
    by_cases wd : w ∈ D
    · exact hinj v vd w wd eq
    · have wr := fresh w hw wd
      exact False.elim (wr ((hfix w wd) ▸ eq ▸ hmap v vd)))
  have fixclose : (close xs t).renameFree f = close xs t := by
    calc
      _ = (close xs t).renameFree id := by
        apply renameFree_agrees
        intro v hv
        have no := ((freeOccurrences_close_iff _ _ _).mp hv).2
        exact hfix v (fun vd => no ((dx v).mpr vd))
      _ = _ := renameFree_id _
  have c' : close ys (t.renameFree f) = close ys s := by
    rw [← m, c, fixclose, m]
    exact e
  have e' := close_injective ys _ _ c'
  simp [Problem.left, Problem.right, e']

/-- Lemma 4, functional content for η-long terms of a common type and
with the freshness premise required by the closing argument. -/
theorem fresh_closure_iff (D R : List Symbol) (t s : Term) (a : Ty)
    (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (presentD : ∀ x ∈ D, x ∈ t.freeOccurrences)
    (presentR : ∀ y ∈ R, y ∈ s.freeOccurrences)
    (fresh : RangeFresh D R t) :
    (∃ f, PermutingMatcher D R [(t,s)] f) ↔
      close (selectedOrder D [t]) t = close (selectedOrder R [s]) s :=
  ⟨fun ⟨f,h⟩ => fresh_closure_of_matcher D R t s f presentD h fresh,
    matcher_of_fresh_closure D R t s a ht hs presentD presentR fresh⟩


/-- A rigid pairing constructor encodes the two sides of an AUP for joint
classification. It is internal to the matcher, not an input-language
operator whose semantics are being inferred. -/
@[expose] def paired (a : Ty) (t u : Term) : Term :=
  .app (.app (.const ⟨"pair", .arr a (.arr a (.base "pair"))⟩) t) u

theorem paired_normal {a : Ty} {t u : Term}
    (ht : LongNormal [] t a) (hu : LongNormal [] u a) :
    LongNormal [] (paired a t u) (.base "pair") :=
  .base (.app (.app (.const [] _) ht) hu)

theorem paired_occurrences (a : Ty) (t u : Term) :
    (paired a t u).freeOccurrences = t.freeOccurrences ++ u.freeOccurrences := by
  simp [paired, Term.freeOccurrences]

theorem paired_matcher_iff (D R : List Symbol) (a : Ty)
    (t₁ t₂ s₁ s₂ : Term) (f : Symbol → Symbol) :
    PermutingMatcher D R [(t₁,s₁),(t₂,s₂)] f ↔
      PermutingMatcher D R [(paired a t₁ t₂, paired a s₁ s₂)] f := by
  constructor
  · intro h
    refine ⟨h.mapsInto, h.onto, h.injectiveOn, h.preservesType, h.fixesOutside, ?_⟩
    have e : t₁.renameFree f = s₁ ∧ t₂.renameFree f = s₂ := by
      simpa [Problem.left, Problem.right] using h.termMatches
    simp [Problem.left, Problem.right, paired, Term.renameFree, e.1, e.2]
  · intro h
    refine ⟨h.mapsInto, h.onto, h.injectiveOn, h.preservesType, h.fixesOutside, ?_⟩
    have e : t₁.renameFree f = s₁ ∧ t₂.renameFree f = s₂ := by
      simpa [Problem.left, Problem.right, paired, Term.renameFree] using h.termMatches
    simp [Problem.left, Problem.right, e.1, e.2]

/-- The two complete AUP columns use one simultaneous permutation, not
two independently chosen matches. -/
theorem fresh_pair_closure_iff (D R : List Symbol) (a : Ty)
    (t₁ t₂ s₁ s₂ : Term)
    (ht₁ : LongNormal [] t₁ a) (ht₂ : LongNormal [] t₂ a)
    (hs₁ : LongNormal [] s₁ a) (hs₂ : LongNormal [] s₂ a)
    (presentD : ∀ x ∈ D, x ∈ t₁.freeOccurrences ++ t₂.freeOccurrences)
    (presentR : ∀ y ∈ R, y ∈ s₁.freeOccurrences ++ s₂.freeOccurrences)
    (fresh : ∀ w ∈ t₁.freeOccurrences ++ t₂.freeOccurrences, w ∉ D → w ∉ R) :
    (∃ f, PermutingMatcher D R [(t₁,s₁),(t₂,s₂)] f) ↔
      close (selectedOrder D [paired a t₁ t₂]) (paired a t₁ t₂) =
        close (selectedOrder R [paired a s₁ s₂]) (paired a s₁ s₂) := by
  have h := fresh_closure_iff D R (paired a t₁ t₂) (paired a s₁ s₂) (.base "pair")
    (paired_normal ht₁ ht₂) (paired_normal hs₁ hs₂)
    (fun x hx => by rw [paired_occurrences]; exact presentD x hx)
    (fun y hy => by rw [paired_occurrences]; exact presentR y hy)
    (by intro w hw; rw [paired_occurrences] at hw; exact fresh w hw)
  exact Iff.trans
    ⟨fun ⟨f,hf⟩ => ⟨f,(paired_matcher_iff D R a t₁ t₂ s₁ s₂ f).mp hf⟩,
     fun ⟨f,hf⟩ => ⟨f,(paired_matcher_iff D R a t₁ t₂ s₁ s₂ f).mpr hf⟩⟩ h

end Papers.higher_order_pattern_anti_unification
