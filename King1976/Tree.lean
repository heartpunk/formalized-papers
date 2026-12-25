module

public import King1976.Basic

@[expose] public section

/-!
# King's branching rule and feasible traces

Adapted from KingCheck.lean in heartpunk/formalized-papers issue #18
(Claude Opus 5.6 via @jtheory). Forks carry both possible outcomes.
The reverse translation takes a path-condition decision procedure explicitly.
-/

namespace King1976.Tree

/-- Evidence that an input reaching this branch produces the given answer. -/
def Possible (s : SymConfig) (c : Cond) (answer : Bool) : Prop :=
  ∃ i, s.pc.eval i = true ∧ (c.toPC s.store).eval i = answer

/-- King's IF rule (§2, p. 387), applied to the tree in §4. Here a forced test leaves pc unchanged, otherwise fork. -/
inductive KStep (p : Program) (s : SymConfig) : SymConfig → Prop
  | assign {x e n} : p s.label = some (.assign x e n) →
      KStep p s ⟨write s.store x (e.toSym s.store), s.pc, n⟩
  | onlyThen {c a b} : p s.label = some (.branch c a b) →
      (∀ i, s.pc.eval i = true → (c.toPC s.store).eval i = true) → KStep p s ⟨s.store, s.pc, a⟩
  | onlyElse {c a b} : p s.label = some (.branch c a b) →
      (∀ i, s.pc.eval i = true → (c.toPC s.store).eval i = false) → KStep p s ⟨s.store, s.pc, b⟩
  | forkThen {c a b} : p s.label = some (.branch c a b) →
      Possible s c true → Possible s c false →
      KStep p s ⟨s.store, .and s.pc (c.toPC s.store), a⟩
  | forkElse {c a b} : p s.label = some (.branch c a b) →
      Possible s c true → Possible s c false →
      KStep p s ⟨s.store, .and s.pc (.not (c.toPC s.store)), b⟩

def Sat (s : SymConfig) : Prop := ∃ i, s.pc.eval i = true

/-- "pc never becomes identically false", derived from the rule. -/
theorem sat_step {p s t} (h : KStep p s t) (hs : Sat s) : Sat t := by
  cases h with
  | assign | onlyThen | onlyElse => exact hs
  | forkThen _ yes _ =>
    obtain ⟨i, hpc, hc⟩ := yes
    exact ⟨i, by simp [PathCondition.eval, hpc, hc]⟩
  | forkElse _ _ no =>
    obtain ⟨i, hpc, hc⟩ := no
    exact ⟨i, by simp [PathCondition.eval, hpc, hc]⟩

/-- No satisfiability premise here, unlike `King1976.Leaf`. -/
inductive KLeaf (p : Program) : SymConfig → List SymConfig → SymConfig → Prop
  | halt {s} : p s.label = some .halt → KLeaf p s [] s
  | step {s t xs z} : KStep p s t → KLeaf p t xs z → KLeaf p s (t :: xs) z

theorem leaf_sat {p s xs z} (h : KLeaf p s xs z) : Sat s → Sat z := by
  induction h with
  | halt => exact id
  | step e _ ih => exact fun hs => ih (sat_step e hs)

/-- King §4, property 1, for his own tree. -/
theorem property_one {p l xs z} (h : KLeaf p (.init l) xs z) : Sat z :=
  leaf_sat h ⟨fun _ => 0, rfl⟩

def Same (s t : SymConfig) : Prop :=
  s.store = t.store ∧ s.label = t.label ∧ ∀ i, s.pc.eval i = t.pc.eval i

theorem to_raw {p s s' t} (h : KStep p s t) (q : Same s s') :
    ∃ t' ∈ symbolicStep p s', Same t t' := by
  obtain ⟨σ, pc, l⟩ := s
  obtain ⟨σ', pc', l'⟩ := s'
  obtain ⟨h1, h2, h3⟩ := q
  dsimp at h1 h2 h3
  subst h1 h2
  cases h with
  | assign hp =>
    refine ⟨_, (by simp only [symbolicStep, hp]; exact .head _), ?_⟩
    exact ⟨rfl, rfl, h3⟩
  | onlyThen hp f =>
    refine ⟨_, (by simp only [symbolicStep, hp]; exact .head _), ?_⟩
    refine ⟨rfl, rfl, fun i => ?_⟩
    have := f i
    simp only [PathCondition.eval, ← h3]
    cases h : pc.eval i <;> simp_all
  | onlyElse hp f =>
    refine ⟨_, (by simp only [symbolicStep, hp]; exact .tail _ (.head _)), ?_⟩
    refine ⟨rfl, rfl, fun i => ?_⟩
    have := f i
    simp only [PathCondition.eval, ← h3]
    cases h : pc.eval i <;> simp_all
  | forkThen hp =>
    refine ⟨_, (by simp only [symbolicStep, hp]; exact .head _), ?_⟩
    exact ⟨rfl, rfl, fun i => by simp only [PathCondition.eval, h3]⟩
  | forkElse hp =>
    refine ⟨_, (by simp only [symbolicStep, hp]; exact .tail _ (.head _)), ?_⟩
    exact ⟨rfl, rfl, fun i => by simp only [PathCondition.eval, h3]⟩

/-- Only the reverse translation needs to classify a guard with an unknown
opposite outcome. This is an interface, with no decidability assertion. -/
abbrev DecidesPC := ∀ pc : PathCondition, Decidable (∃ i, pc.eval i = true)

theorem of_raw (dec : DecidesPC) {p s s' t'} (h : t' ∈ symbolicStep p s') (q : Same s s') (ok : Sat t') :
    ∃ t, KStep p s t ∧ Same t t' := by
  obtain ⟨σ, pc, l⟩ := s
  obtain ⟨σ', pc', l'⟩ := s'
  obtain ⟨h1, h2, h3⟩ := q
  dsimp at h1 h2 h3
  subst h1 h2
  obtain ⟨j, hj⟩ := ok
  cases hp : p l with
  | none => simp [symbolicStep, hp] at h
  | some a =>
    cases a with
    | halt => simp [symbolicStep, hp] at h
    | assign x e n =>
      simp only [symbolicStep, hp, List.mem_singleton] at h
      subst h
      exact ⟨_, .assign hp, rfl, rfl, h3⟩
    | branch c a b =>
      simp only [symbolicStep, hp, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp hj
        cases dec (.and pc (.not (c.toPC σ))) with
        | isTrue opposite =>
          obtain ⟨i, hi⟩ := opposite
          simp [PathCondition.eval] at hi
          exact ⟨_, .forkThen hp ⟨j, (h3 j).trans u, v⟩ ⟨i, hi⟩, rfl, rfl,
            fun k => by simp only [PathCondition.eval, h3]⟩
        | isFalse no =>
          have f : ∀ i, pc.eval i = true → (c.toPC σ).eval i = true := by
            intro i hi
            cases he : (c.toPC σ).eval i with
            | true => rfl
            | false => exact False.elim (no ⟨i, by simp [PathCondition.eval, hi, he]⟩)
          refine ⟨_, .onlyThen hp f, rfl, rfl, fun i => ?_⟩
          have := f i
          simp only [PathCondition.eval, ← h3]
          cases h : pc.eval i <;> simp_all
      · obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp hj
        change (!(c.toPC σ).eval j) = true at v
        simp at v
        cases dec (.and pc (c.toPC σ)) with
        | isTrue opposite =>
          obtain ⟨i, hi⟩ := opposite
          exact ⟨_, .forkElse hp ⟨i, Bool.and_eq_true_iff.mp hi⟩ ⟨j, (h3 j).trans u, v⟩,
            rfl, rfl, fun k => by simp only [PathCondition.eval, h3]⟩
        | isFalse no =>
          have g : ∀ i, pc.eval i = true → (c.toPC σ).eval i = false := by
            intro i hi
            cases he : (c.toPC σ).eval i with
            | false => rfl
            | true => exact False.elim (no ⟨i, by simp [PathCondition.eval, hi, he]⟩)
          refine ⟨_, .onlyElse hp g, rfl, rfl, fun i => ?_⟩
          have := g i
          simp only [PathCondition.eval, ← h3]
          cases h : pc.eval i <;> simp_all

/-- Observe each symbolic store and label together with the entire truth
function of its condition. Mapping this over traces keeps repeated states. -/
def observe (s : SymConfig) : SymStore × Label × (InputAssignment → Bool) :=
  (s.store, s.label, fun i => s.pc.eval i)

theorem Same.observe_eq {s t} (q : Same s t) : observe s = observe t := by
  unfold observe
  rw [q.1, q.2.1, funext q.2.2]

/-- Every feasible-start tree path has a matching raw path, state by state. -/
theorem leaf_to {p s xs z} (h : KLeaf p s xs z) : ∀ {s'}, Same s s' → Sat s →
    ∃ xs' z', Leaf p s' xs' z' ∧ Same z z' ∧ xs.map observe = xs'.map observe := by
  induction h with
  | halt hp =>
    rintro s' q ⟨i, hi⟩
    exact ⟨[], s', .halt (q.2.1 ▸ hp) ⟨i, (q.2.2 i).symm.trans hi⟩, q, rfl⟩
  | step e _ ih =>
    intro s' q ok
    obtain ⟨t', m, q'⟩ := to_raw e q
    obtain ⟨xs', z', l, r, n⟩ := ih q' (sat_step e ok)
    exact ⟨_, z', .step m l, r, by simp only [List.map_cons, q'.observe_eq, n]⟩

/-- Given a satisfiability decision procedure, reconstruct each branching decision. -/
theorem leaf_of (dec : DecidesPC) {p s' xs' z'} (h : Leaf p s' xs' z') : ∀ {s}, Same s s' →
    ∃ xs z, KLeaf p s xs z ∧ Same z z' ∧ xs.map observe = xs'.map observe := by
  induction h with
  | halt hp _ => exact fun {s} q => ⟨[], s, .halt (q.2.1.symm ▸ hp), q, rfl⟩
  | step m tail ih =>
    intro s q
    obtain ⟨i, hi⟩ : ∃ i, _ := tail.witness
    obtain ⟨t, e, q'⟩ := of_raw dec m q ⟨i, (tail.realize i hi.2).1⟩
    obtain ⟨xs, z, l, r, n⟩ := ih q'
    exact ⟨_, z, .step e l, r, by simp only [List.map_cons, q'.observe_eq, n]⟩

/-- Unconditional reverse correspondence by excluded middle on satisfiability.
This specialization supplies no executable test for polynomial constraints. -/
theorem leaf_of_classical {p s' xs' z'} (h : Leaf p s' xs' z') : ∀ {s}, Same s s' →
    ∃ xs z, KLeaf p s xs z ∧ Same z z' ∧ xs.map observe = xs'.map observe :=
  leaf_of (fun _ => Classical.propDecidable _) h

/-- Property 1 with a concrete execution of the entire original tree trace. -/
theorem witness {p l xs z} (h : KLeaf p (.init l) xs z) :
    ∃ i, Run p ⟨i, l⟩ (xs.map (instantiate i)) (instantiate i z) ∧ z.pc.eval i = true := by
  obtain ⟨i, hi⟩ := property_one h
  obtain ⟨ys, w, raw, q, tr⟩ := leaf_to h (s' := .init l)
    ⟨rfl, rfl, fun _ => rfl⟩ ⟨fun _ => 0, rfl⟩
  have run := (raw.realize i ((q.2.2 i).symm.trans hi)).2
  let project : SymStore × Label × (InputAssignment → Bool) → ConcreteConfig :=
    fun x => ⟨x.1.evalAt i, x.2.1⟩
  have he : xs.map (instantiate i) = ys.map (instantiate i) := by
    have eq := congrArg (List.map project) tr
    rw [List.map_map, List.map_map] at eq
    exact eq
  have hz : instantiate i z = instantiate i w := congrArg project q.observe_eq
  refine ⟨i, ?_, hi⟩
  rw [he, hz]
  exact run

/-! King's POWER (Fig. 4): X=0, Y=1, Z=2, J=3. -/
def power : Program := fun l => match l with
  | 1 => some (.assign 2 (.lit 1) 2)
  | 2 => some (.assign 3 (.lit 1) 3)
  | 3 => some (.branch (.not (.lt (.var 1) (.var 3))) 4 6)
  | 4 => some (.assign 2 (.mul (.var 2) (.var 0)) 5)
  | 5 => some (.assign 3 (.add (.var 3) (.lit 1)) 3)
  | 6 => some .halt
  | _ => none

/-- The Y = 1 leaf returns X, for every X. -/
theorem power_one : ∃ xs z, KLeaf power (.init 1) xs z ∧
    (∀ i, z.pc.eval i = true ↔ i 1 = 1) ∧ ∀ i, (z.store 2).eval i = i 0 := by
  refine ⟨_, _, .step (.assign rfl) (.step (.assign rfl) (.step
    (.forkThen rfl ⟨fun _ => 1, by decide⟩ ⟨fun _ => 0, by decide⟩)
    (.step (.assign rfl) (.step (.assign rfl) (.step
      (.forkElse rfl ⟨fun _ => 2, by decide⟩ ⟨fun _ => 1, by decide⟩)
      (.halt rfl)))))), ?_, ?_⟩
  · intro i
    have key : ∀ y : Int, ((true && !decide (y < 1)) && !(!decide (y < 1 + 1))) = true ↔ y = 1 := by
      intro y
      constructor
      · intro h
        simp only [Bool.true_and, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at h
        exact Int.le_antisymm (Int.le_of_lt_add_one h.2) (Int.le_of_not_gt h.1)
      · rintro rfl
        decide
    exact key (i 1)
  · intro i
    exact Int.one_mul (i 0)
end King1976.Tree
