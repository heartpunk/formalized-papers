module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted study of Ádám Kurucz, Péter Bereczky and Dániel
Horpácsi, Unification and anti-unification in applicative matching logic
(2026), doi:10.1016/j.jlamp.2026.101128. Article CC BY 4.0.
See README.md for artifact revisions and scope.
-/

public import Papers.applicative_matching.Terms

@[expose] public section

namespace Papers.applicative_matching

/-! ## Definitions 9–14. Extensional equality and quantification over unifiers. -/

/-- A substitution whose right sides are terms. -/
def termSub (σ : Sub) : Prop := ∀ e ∈ σ, term e.2

/-- The effect of two lists agrees on every term. -/
def sameEffect (σ η : Sub) : Prop := ∀ t, term t → inst σ t = inst η t

/-- The printed comparison uses right-side composition only. -/
def mostGeneral (σ : Sub) (p q : Pat) : Prop :=
  termSub σ ∧ inst σ p = inst σ q ∧
    ∀ η, termSub η → inst η p = inst η q →
      ∃ θ, termSub θ ∧ sameEffect (compose σ θ) η

/-- An explicit variable outside all left sides. -/
def outside (σ : Sub) : Nat := (σ.map Prod.fst).sum + 1

theorem freshDomain (σ : Sub) : outside σ ∉ σ.map Prod.fst := by
  have bound (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons b l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega
  intro h
  have := bound _ _ h
  unfold outside at this
  omega

theorem unbound (σ : Sub) (x : Nat) (h : x ∉ σ.map Prod.fst) :
    inst σ (.var x) = .var x := by
  induction σ with
  | nil => rfl
  | cons e σ ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    change inst σ (replace e.1 e.2 (.var x)) = _
    rw [replace, ite_eq_right (Ne.symm h.1)]
    exact ih h.2

/-- Any unifiable pair lacks a most general unifier under the literal Definitions 9–14.
Append a binding for a fresh variable to the candidate itself. -/
theorem noPrintedMGU (σ : Sub) (p q : Pat) : ¬ mostGeneral σ p q := by
  rintro ⟨hs, u, fac⟩
  let x := outside σ
  let η : Sub := σ ++ [(x, .sym 0)]
  have he : termSub η := by
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact hs _ h
    · obtain rfl := List.mem_singleton.mp h
      exact True.intro
  have ue : inst η p = inst η q := by
    unfold inst at u
    simp only [inst, η, List.foldl_append, u]
  obtain ⟨θ, _, eq⟩ := fac η he ue
  have h := eq (.var x) True.intro
  have key : x ∉ (compose σ θ).map Prod.fst := by
    simpa [compose, List.map_map, Function.comp_def, x] using freshDomain σ
  rw [unbound _ _ key] at h
  have hσ := unbound σ x (freshDomain σ)
  unfold inst at hσ
  simp [inst, η, hσ, replace] at h

/-! ## Table 2. Failure and repeated elimination. -/

/-- Syntactic occurrence of a free element variable in the fragment. -/
def occurs (x : Nat) : Pat → Prop
  | .var y => x = y
  | .sym _ | .bot => False
  | .app f a | .imp f a => occurs x f ∨ occurs x a

/-- Table 2 on the selected head. A result of none is terminal failure.
Unlike the semantic symmetry in Move, printed Orient excludes a variable on the left. -/
inductive Decision : Problem → Option Problem → Prop where
  /-- Table 2 left symbol clash with a distinct nonvariable. -/
  | clashL (f t l) (ne : t ≠ .sym f) (nv : ∀ x, t ≠ .var x) :
      Decision ((.sym f, t) :: l) none
  /-- Table 2 right symbol clash with a distinct nonvariable. -/
  | clashR (f t l) (ne : t ≠ .sym f) (nv : ∀ x, t ≠ .var x) :
      Decision ((t, .sym f) :: l) none
  /-- Insert the second pair last, making it the head of the list. -/
  | dec (f t g u l) : Decision ((.app f t, .app g u) :: l) (some ((t, u) :: (f, g) :: l))
  /-- A reflexive pair can be removed. -/
  | drop (p l) : Decision ((p, p) :: l) (some l)
  /-- Orient only a nonvariable against a variable. -/
  | orient (t x l) (nv : ∀ y, t ≠ .var y) :
      Decision ((t, .var x) :: l) (some ((.var x, t) :: l))
  /-- Literal occurs check includes the bare variable. -/
  | fail (x t l) (h : occurs x t) : Decision ((.var x, t) :: l) none
  /-- Literal elimination need not change the problem. -/
  | elim (x t l) (h : ¬ occurs x t) :
      Decision ((.var x, t) :: l) (some ((.var x, t) :: rewriteAll x t l))

/-- Structural test for the two complementary Table 2 occurrence conditions. -/
@[instance_reducible] def testOccurs (x : Nat) : (p : Pat) → Decidable (occurs x p)
  | .var y => inferInstanceAs (Decidable (x = y))
  | .sym _ | .bot => isFalse id
  | .app f t | .imp f t => by
    letI := testOccurs x f
    letI := testOccurs x t
    exact inferInstanceAs (Decidable (occurs x f ∨ occurs x t))

/-- Choose one of the possibly overlapping printed rules for any pair of terms.
For example, this particular choice fails on x = x. -/
def selectRule (p q : Pat) (l : Problem) (hp : term p) (hq : term q) :
    {r : Option Problem // Decision ((p, q) :: l) r} := by
  cases p with
  | var x =>
    match testOccurs x q with
    | .isTrue h => exact ⟨_, .fail x q l h⟩
    | .isFalse h => exact ⟨_, .elim x q l h⟩
  | sym f =>
    cases q with
    | var x => exact ⟨_, .orient _ x l (by intro _ h; cases h)⟩
    | sym g =>
      by_cases e : f = g
      · subst g; exact ⟨_, .drop _ l⟩
      · exact ⟨_, .clashL _ _ l (fun h => e (Pat.sym.inj h.symm)) (by intro _ h; cases h)⟩
    | app => exact ⟨_, .clashL _ _ l (by intro h; cases h) (by intro _ h; cases h)⟩
    | bot | imp => exact False.elim hq
  | app f t =>
    cases q with
    | var x => exact ⟨_, .orient _ x l (by intro _ h; cases h)⟩
    | sym g => exact ⟨_, .clashR _ _ l (by intro h; cases h) (by intro _ h; cases h)⟩
    | app g u => exact ⟨_, .dec f t g u l⟩
    | bot | imp => exact False.elim hq
  | bot | imp => exact False.elim hp

/-- The §4.4 stopping premise for a nonfailure problem, allowing any pair to be selected. -/
def terminal (l : Problem) : Prop :=
  ∀ k, List.Perm l k → ∀ r, ¬ Decision k r

theorem terminalIff (l : Problem) (terms : ∀ e ∈ l, term e.1 ∧ term e.2) :
    terminal l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons e l =>
      obtain ⟨u, v⟩ := terms e List.mem_cons_self
      exact False.elim (h _ (.refl _) _ (selectRule _ _ l u v).property)
  · rintro rfl k hk r step
    have len := hk.length_eq
    cases step <;> cases len

theorem conflicting (x : Nat) :
    let l : Problem := [(.var x, .var x)]
    Decision l none ∧ Decision l (some []) ∧
      ∀ {D : Type} (m : Model D), ∃ z, den m (.var x) z ∧ den m (.var x) z :=
  ⟨.fail _ _ _ rfl, .drop _ _, fun m => ⟨m.root x, rfl, rfl⟩⟩

/-- Any number of repetitions of the same printed elimination step. -/
theorem repeats (x c : Nat) :
    let l : Problem := [(.var x, .sym c)]
    Decision l (some l) :=
  .elim _ _ _ (fun h => h)

/-! ## Semantic counterparts of the journal lemmas. -/

variable {D : Type}

/-- Lemma 6 for a fixed predicate truth value. -/
theorem extract (P : Prop) (p q : Matches D) :
    (fun z => P ∧ p z) = (fun z => P ∧ q z) ↔ (P → p = q) := by
  constructor
  · intro h hp
    simpa [hp] using h
  · intro h
    funext z
    exact propext (and_congr_right fun hp => by rw [h hp])

/-- Lemma 7 in denotational form. -/
theorem intersect (m : Model D) (p q : Pat) (hp : Functional m p) (hq : Functional m q)
    (z : D) : (den m p z ∧ den m q z) ↔ den m p z ∧ den m p = den m q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  rw [ha, hb]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, e⟩
    exact ⟨h, Eq.mp (congrFun e z) h⟩

/-- Lemma 12. The candidate valuations are the assignments to the quantified variables.
The closed side has one fixed interpretation across those assignments. -/
theorem matching {V : Type} (φ : V → Matches D) (ψ : Matches D)
    (hφ : ∀ v, ∃ x, φ v = fun z => z = x) (hψ : ∃ x, ψ = fun z => z = x) :
    (∃ v, ψ = φ v) ↔ ∀ z, ψ z → ∃ v, φ v z := by
  constructor
  · rintro ⟨v, rfl⟩ z hz
    exact ⟨v, hz⟩
  · intro h
    obtain ⟨x, rfl⟩ := hψ
    obtain ⟨v, hv⟩ := h x rfl
    obtain ⟨y, hy⟩ := hφ v
    rw [hy] at hv
    exact ⟨v, by rw [hy, show x = y from hv]⟩


/-- Changing an element valuation keeps the interpretation of the signature fixed. -/
def revalue (m : Model D) (v : Nat → D) : Model D := (v, m.symbol, m.apply)

/-- Semantic equality at every valuation for a fixed interpretation. -/
def agrees (m : Model D) (p q : Pat) : Prop :=
  ∀ v, den (revalue m v) p = den (revalue m v) q

/-- Evaluate a replacement by updating the model with the singleton it denotes. -/
theorem updateDen (m : Model D) (v : Nat → D) (x : Nat) (p t : Pat) (a : D)
    (ht : den (revalue m v) t = fun z => z = a) :
    den (revalue m v) (replace x t p) =
      den (revalue m (fun y => if x = y then a else v y)) p := by
  induction p with
  | var y =>
    by_cases h : x = y
    · simp only [replace, h, ↓reduceIte, den, Model.root, revalue]
      exact ht
    · simp only [replace, h, ↓reduceIte, den, Model.root, revalue]
  | sym | bot => rfl
  | app f b ihf ihb | imp f b ihf ihb =>
    simp only [replace, den, ihf, ihb]
    <;> rfl

/-- Lemma 14 for the binder-free pattern language. One functionality premise suffices. -/
theorem replaceAgrees (m : Model D) (x : Nat) {p q t u : Pat}
    (hp : agrees m p q) (ht : agrees m t u)
    (hf : ∀ v, Functional (revalue m v) t) :
    agrees m (replace x t p) (replace x u q) := by
  intro v
  obtain ⟨a, ha⟩ := hf v
  rw [updateDen m v x p t a ha, updateDen m v x q u a ((ht v).symm.trans ha)]
  exact hp _

/-- Theorem 6 for lists sharing their variables, applied left to right per Definition 9. -/
theorem eqcon (m : Model D) (s : List (Nat × Pat × Pat)) (p : Pat)
    (h : ∀ e ∈ s, agrees m e.2.1 e.2.2 ∧ ∀ v, Functional (revalue m v) e.2.1) :
    agrees m (inst (s.map fun e => (e.1, e.2.1)) p)
      (inst (s.map fun e => (e.1, e.2.2)) p) := by
  suffices aux : ∀ l : List (Nat × Pat × Pat),
      (∀ e ∈ l, agrees m e.2.1 e.2.2 ∧ ∀ v, Functional (revalue m v) e.2.1) →
      ∀ u w, agrees m u w →
        agrees m (inst (l.map fun e => (e.1, e.2.1)) u)
          (inst (l.map fun e => (e.1, e.2.2)) w) from aux s h p p (fun _ => rfl)
  intro l
  induction l with
  | nil => exact fun _ _ _ hw => hw
  | cons e l ih =>
    intro he u w hw
    obtain ⟨ht, hf⟩ := he e List.mem_cons_self
    exact ih (fun k hk => he k (List.mem_cons_of_mem _ hk)) _ _
      (replaceAgrees m e.1 hw ht hf)


namespace Example3

/-- Successor constructor. -/
def succ (p : Pat) : Pat := .app (.sym 1) p

/-- Curried list constructor. -/
def cons (p q : Pat) : Pat := .app (.app (.sym 2) p) q

/-- Example 3 left input. Variables 0, 1, 2 encode x, y, z. -/
def lhs := cons (.var 0) (cons (succ (.sym 0))
  (cons (succ (succ (succ (.var 2)))) (.sym 3)))

/-- Example 3 right input. -/
def rhs := cons (succ (.var 1)) (cons (succ (.var 2))
  (cons (succ (.var 0)) (.sym 3)))

/-- Ground substitution printed immediately after Figure 5. -/
def answer : Sub := [(0, succ (succ (.sym 0))), (1, succ (.sym 0)), (2, .sym 0)]

theorem unifies : inst answer lhs = inst answer rhs := by
  simp [inst, answer, lhs, rhs, cons, succ, replace]

theorem equalities (a : Algebra D) (hinj : Pairing a) :
    value a lhs = value a rhs ↔ holds a.model answer := by
  have j (x y u v : D) : a.join x y = a.join u v ↔ x = u ∧ y = v :=
    ⟨hinj _ _ _ _, fun ⟨e, f⟩ => by rw [e, f]⟩
  have binding (x : Nat) (t : Pat) (l : Sub) :
      holds a.model ((x, t) :: l) ↔ den a.model (.var x) = den a.model t ∧ holds a.model l := by
    simp [holds]
  rw [answer, binding, binding, binding]
  repeat rw [termEquality a (p := .var _) True.intro (by simp [succ, term])]
  have empty : holds a.model [] := by simp [holds]
  simp only [lhs, rhs, succ, cons, value, j, eq_self, true_and, and_true, empty]
  constructor
  · rintro ⟨xy, oz, zx⟩
    rw [← oz] at zx
    exact ⟨zx.symm, (hinj _ _ _ _ (xy.symm.trans zx.symm)).2, oz.symm⟩
  · rintro ⟨hx, hy, hz⟩
    rw [hx, hy, hz]
    exact ⟨rfl, rfl, rfl⟩

theorem example3 (a : Algebra D) (hinj : Pairing a) (z : D) :
    (den a.model lhs z ∧ den a.model rhs z) ↔ den a.model lhs z ∧ holds a.model answer := by
  rw [← equalities a hinj, denTerm a lhs (by simp [lhs, cons, succ, term]),
    denTerm a rhs (by simp [rhs, cons, succ, term])]
  exact (singletonConjunction _ _ z).1

end Example3

/-- Definition 20 on a nonfailure list. -/
def solvedForm (l : Problem) : Prop :=
  ∀ e ∈ l, ∃ x, e.1 = .var x ∧ ∀ k ∈ l, ¬ occurs x k.2

theorem unsolvedLoop (f x c : Nat) :
    let p := Pat.sym f
    let q : Problem := [(.var x, .sym c), (p, p)]
    Decision [(.app p (.var x), .app p (.sym c))] (some q) ∧
      ¬ solvedForm q ∧ Decision q (some q) := by
  intro p q
  refine ⟨.dec _ _ _ _ _, ?_, .elim _ _ _ (fun h => h)⟩
  intro h
  obtain ⟨_, he, _⟩ := h (p, p) (by simp [q])
  cases he

/-- Definition 25 on named templates. Vary exactly the free variables of the template,
including any originally free input variables which Delete1 has inserted. -/
def printed (m : Model D) (p : Pat) (s : List (Nat × Pat × Pat)) (z : D) : Prop :=
  ∃ v : Nat → D, (∀ i, ¬ occurs i p → v i = m.root i) ∧ den (revalue m v) p z ∧
    (holds (revalue m v) (s.map fun e => (e.1, e.2.1)) ∨
     holds (revalue m v) (s.map fun e => (e.1, e.2.2)))

/-- Delete1 on the last residual. -/
def deleteLast (x : Nat) (t u : Pat) : Pat × List (Nat × Pat × Pat) :=
  (replace x u t, [])

/-- Definition 25 applied before and after the literal Table 3 step. -/
theorem deleteQuantifiers (m : Model D) (x y : Nat) (fresh : x ≠ y) (z : D) :
    let post := deleteLast x (.var x) (.var y)
    (printed m (.var x) [(x, .var y, .var y)] z ↔ z = m.root y) ∧
      printed m post.1 post.2 z ∧
      (predAUP m (.fixed post.1) z ↔ z = m.root y) := by
  have e : deleteLast x (.var x) (.var y) = (.var y, []) := by
    simp [deleteLast, replace]
  rw [e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨v, hv, hz, h | h⟩ <;>
      exact (show z = v y from Eq.mp (congrFun (h _ List.mem_cons_self) z) hz).trans
        (hv y (Ne.symm fresh))
  · intro hz
    let v := fun i => if i = x then z else m.root i
    have hx : v x = z := by simp [v]
    have hy : v y = z := by simp [v, hz]
    refine ⟨v, fun i hi => ite_eq_right (show i ≠ x from hi), hx.symm, Or.inl ?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    change (fun w => w = v x) = (fun w => w = v y)
    rw [hx, hy]
  · exact ⟨fun i => if i = y then z else m.root i,
      fun i hi => ite_eq_right (show i ≠ y from hi),
      (show z = (if y = y then z else m.root y) by simp), Or.inl (by simp [holds])⟩
  · simp [exactMeaning, viable, keys, project, den]

/-- A semantic counterexample to the printed Lemma 13 and Theorem 5 equivalences.
Variables 0 and 1 are distinct. The result also contrasts residual-only binding. -/
theorem literalFailure :
    let post := deleteLast 0 (.var 0) (.var 1)
    ¬ printed counter (.var 0) [(0, .var 1, .var 1)] Point.b ∧
      printed counter post.1 post.2 Point.b ∧
      ¬ (den counter (.var 1) Point.b ∨ den counter (.var 1) Point.b) ∧
      ¬ predAUP counter (.fixed post.1) Point.b := by
  obtain ⟨h, k, r⟩ := deleteQuantifiers counter 0 1 (by decide) Point.b
  have ne : Point.b ≠ counter.root 1 := by change Point.b ≠ Point.a; decide
  exact ⟨fun i => ne (h.mp i), k, fun i => i.elim ne ne, fun i => ne (r.mp i)⟩

/-- The substitution order of the later Coq EqCon goal. -/
def fromRight (s : Sub) (p : Pat) := s.foldr (fun e t => replace e.1 e.2 t) p

theorem orderDiffers :
    let s : Sub := [(0, .var 1), (1, .sym 0)]
    inst s (.var 0) = .sym 0 ∧ fromRight s (.var 0) = .var 1 := by
  exact ⟨rfl, rfl⟩

theorem eqconRight (m : Model D) (s : List (Nat × Pat × Pat)) (p : Pat)
    (h : ∀ e ∈ s, agrees m e.2.1 e.2.2 ∧ ∀ v, Functional (revalue m v) e.2.1) :
    agrees m (fromRight (s.map fun e => (e.1, e.2.1)) p)
      (fromRight (s.map fun e => (e.1, e.2.2)) p) := by
  have rev (l : Sub) : inst l.reverse p = fromRight l p := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      unfold inst at ih
      simp only [inst, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih]
      rfl
  simpa only [List.map_reverse, rev] using
    eqcon m s.reverse p (fun e he => h e (List.mem_reverse.mp he))

/-- The printed composition is not well-defined on extensional equivalence classes. -/
theorem compositionFailure :
    let i : Sub := [(0, .var 0)]
    let t : Sub := [(0, .sym 0)]
    sameEffect [] i ∧ ¬ sameEffect (compose [] t) (compose i t) := by
  constructor
  · intro p hp
    clear hp
    change p = replace 0 (.var 0) p
    induction p with
    | var y =>
      simp only [replace]
      split
      · subst y; rfl
      · rfl
    | bot | sym => rfl
    | app f a ihf iha | imp f a ihf iha => rw [replace, ← ihf, ← iha]
  · intro h
    have he := h (.var 0) True.intro
    change Pat.var 0 = .sym 0 at he
    cases he

end Papers.applicative_matching
