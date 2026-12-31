module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted study of Ádám Kurucz, Péter Bereczky and Dániel
Horpácsi, Unification and anti-unification in applicative matching logic
(2026), doi:10.1016/j.jlamp.2026.101128. Article CC BY 4.0.
See README.md for artifact revisions and scope.
-/
public import Papers.applicative_matching.Main

@[expose] public section

namespace Papers.applicative_matching

/-- A pair is a canonical name for a shared hole. -/
abbrev Key := Pat × Pat

/-- Template after an arbitrary number of decomposition and deletion steps. -/
inductive Shape where
  /-- A residual pair. Equal keys deliberately share the same variable. -/
  | hole (k : Key)
  /-- A pattern inserted by deletion. -/
  | fixed (p : Pat)
  /-- An application introduced by decomposition. -/
  | app (f a : Shape)
  deriving DecidableEq, Repr

/-- One global branch choice for the entire constraint block. -/
def pick (right : Bool) (k : Key) : Pat := if right then k.2 else k.1

/-- Reconstruct a projected input. -/
def project (right : Bool) : Shape → Pat
  | .hole k => pick right k
  | .fixed p => p
  | .app f t => .app (project right f) (project right t)

/-- Normalized Plotkin recursion, with deletion of identical residuals. -/
def generalize : Pat → Pat → Shape
  | .app f a, .app g b => .app (generalize f g) (generalize a b)
  | p, q => if p = q then .fixed p else .hole (p, q)
termination_by p _ => sizeOf p

theorem projection (p q : Pat) (r : Bool) :
    project r (generalize p q) = pick r (p, q) := by
  induction p generalizing q <;> cases q <;> cases r <;>
    simp [generalize, project, pick, *] <;> split <;> simp_all [project, pick]

/-- No further simultaneous application decomposition or identical-pair deletion. -/
def Normal : Shape → Prop
  | .fixed _ => True
  | .hole (p, q) => p ≠ q ∧ ¬ ∃ f a g b, p = .app f a ∧ q = .app g b
  | .app f t => Normal f ∧ Normal t

theorem normal (p q : Pat) : Normal (generalize p q) := by
  induction p generalizing q <;> cases q <;> simp [generalize, Normal, *] <;>
    split <;> simp_all [Normal]

/-- Keys in occurrence order. Repetitions denote shared variables. -/
def keys : Shape → List Key
  | .hole k => [k]
  | .fixed _ => []
  | .app f t => keys f ++ keys t

variable {D : Type} (m : Model D)

/-- Interpret the template given sets for its holes. -/
def fill (ρ : Key → Matches D) : Shape → Matches D
  | .hole k => ρ k
  | .fixed p => den m p
  | .app f a => fun z => ∃ u v, fill ρ f u ∧ fill ρ a v ∧ m.apply u v z

/-- Element assignment with the selected equality constraints. Only used keys matter. -/
def binds (s : Shape) (r : Bool) (ρ : Key → Matches D) : Prop :=
  ∀ k ∈ keys s, (∃ a, ρ k = fun z => z = a) ∧ ρ k = den m (pick r k)

/-- One existential block, a global disjunction, and the template membership test. -/
def predAUP (s : Shape) (z : D) : Prop :=
  ∃ ρ, fill m ρ s z ∧ (binds m s false ρ ∨ binds m s true ρ)

/-- Each projected right side actually denotes an element at this valuation. -/
def viable (s : Shape) (r : Bool) : Prop :=
  ∀ k ∈ keys s, Functional m (pick r k)

theorem fillEq (s : Shape) (r : Bool) (ρ : Key → Matches D) (h : binds m s r ρ) :
    fill m ρ s = den m (project r s) := by
  induction s with
  | hole k => exact (h k List.mem_cons_self).2
  | fixed => rfl
  | app f t ihf iht =>
    have a : binds m f r ρ := fun k hk => h k (List.mem_append_left _ hk)
    have b : binds m t r ρ := fun k hk => h k (List.mem_append_right _ hk)
    simp only [fill, project, den, ihf a, iht b]

/-- Exact branch semantics even for empty or multivalued residuals. -/
theorem branchEq (s : Shape) (r : Bool) (z : D) :
    (∃ ρ, fill m ρ s z ∧ binds m s r ρ) ↔
      den m (project r s) z ∧ viable m s r := by
  constructor
  · rintro ⟨ρ, hz, h⟩
    rw [fillEq m s r ρ h] at hz
    refine ⟨hz, fun k hk => ?_⟩
    obtain ⟨⟨a, ha⟩, eq⟩ := h k hk
    exact ⟨a, eq.symm.trans ha⟩
  · rintro ⟨hz, h⟩
    let ρ := fun k => den m (pick r k)
    have hb : binds m s r ρ := fun k hk => ⟨h k hk, rfl⟩
    exact ⟨ρ, by rw [fillEq m s r ρ hb]; exact hz, hb⟩

theorem exactMeaning (s : Shape) (z : D) :
    predAUP m s z ↔ (den m (project false s) z ∧ viable m s false) ∨
      (den m (project true s) z ∧ viable m s true) := by
  rw [← branchEq, ← branchEq]
  constructor
  · rintro ⟨ρ, h, h' | h'⟩
    · exact .inl ⟨ρ, h, h'⟩
    · exact .inr ⟨ρ, h, h'⟩
  · rintro (⟨ρ, h, h'⟩ | ⟨ρ, h, h'⟩)
    · exact ⟨ρ, h, .inl h'⟩
    · exact ⟨ρ, h, .inr h'⟩

/-- Denotation of the actual output in every relational model, with both guards visible. -/
theorem output (p q : Pat) (z : D) :
    predAUP m (generalize p q) z ↔
      (den m p z ∧ viable m (generalize p q) false) ∨
      (den m q z ∧ viable m (generalize p q) true) := by
  rw [exactMeaning, projection, projection]
  rfl

/-- Two data elements and the distinguished definedness element. -/
inductive Point where
  /-- First ordinary value. -/
  | a
  /-- Second ordinary value. -/
  | b
  /-- Definedness operator. -/
  | d
  deriving DecidableEq

open Point

/-- Symbols 0 and 1 denote the two data elements together. Symbol 2 denotes d.
Symbol 3 denotes the singleton used for the binder example. -/
def witness (v : Nat → Point) : Model Point :=
  (v, fun n z => if n = 2 then z = d else if n = 3 then z = a else z ≠ d,
    fun x _ z => x = d ∨ z = a)

/-- A particular valuation for the closed counterexamples. -/
def counter := witness (fun _ => a)

/-- Definedness as application of symbol 2 to the input predicate. -/
def defined (v : Nat → Point) (p : Matches Point) (z : Point) : Prop :=
  ∃ u x, (witness v).symbol 2 u ∧ p x ∧ (witness v).apply u x z

theorem definedIff (v : Nat → Point) (p : Matches Point) (z : Point) :
    defined v p z ↔ ∃ x, p x := by
  constructor
  · rintro ⟨_, x, _, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨d, x, rfl, hx, Or.inl rfl⟩

/-- AxDefinedness at every valuation and every variable. -/
theorem axDefined (v : Nat → Point) (i : Nat) (z : Point) :
    den (witness v) (.app (.sym 2) (.var i)) z :=
  (definedIff v (den (witness v) (.var i)) z).mpr ⟨v i, rfl⟩

/-- HARP equality is the totality of the pointwise biconditional. -/
def equalAt (v : Nat → Point) (p q : Matches Point) (z : Point) : Prop :=
  ¬ defined v (fun x => ¬ (p x ↔ q x)) z

/-- Without any decision procedure, the negative definition gives double
negation separately at each point. -/
theorem equalAtDoubleNeg (v : Nat → Point) (p q : Matches Point) (z : Point) :
    equalAt v p q z ↔ ∀ x, ¬¬ (p x ↔ q x) := by
  rw [equalAt, definedIff]
  exact ⟨fun h x ne => h ⟨x, ne⟩, fun h ⟨x, ne⟩ => h x ne⟩

/-- Pointwise decisions suffice to recover equality of the two denotations. -/
theorem equalAtDecidable (v : Nat → Point) (p q : Matches Point) (z : Point)
    [DecidablePred p] [DecidablePred q] : equalAt v p q z ↔ p = q := by
  rw [equalAtDoubleNeg]
  constructor
  · intro h
    funext x
    exact propext (Decidable.of_not_not (h x))
  · rintro rfl x ne
    exact ne Iff.rfl

/-- Search all three possible witnesses without extracting from an existential. -/
@[instance_reducible] def pointExists (p : Matches Point) (test : DecidablePred p) :
    Decidable (∃ x, p x) :=
  match test a, test b, test d with
  | .isTrue h, _, _ => .isTrue ⟨a, h⟩
  | _, .isTrue h, _ => .isTrue ⟨b, h⟩
  | _, _, .isTrue h => .isTrue ⟨d, h⟩
  | .isFalse ha, .isFalse hb, .isFalse hd =>
    .isFalse fun ⟨x, hx⟩ => by cases x <;> contradiction

/-- Decide membership for every pattern of the fragment in the witness model. -/
@[instance_reducible] def witnessMembership (v : Nat → Point) :
    (p : Pat) → DecidablePred (den (witness v) p)
  | .var i, z => inferInstanceAs (Decidable (z = v i))
  | .sym n, z => by
    change Decidable (if n = 2 then z = d else if n = 3 then z = a else z ≠ d)
    split
    · infer_instance
    · split <;> infer_instance
  | .bot, _ => isFalse id
  | .imp p q, z => by
    letI := witnessMembership v p z
    letI := witnessMembership v q z
    exact inferInstanceAs (Decidable (den (witness v) p z → den (witness v) q z))
  | .app f t, z => by
    apply pointExists
    intro x
    apply pointExists
    intro y
    letI := witnessMembership v f x
    letI := witnessMembership v t y
    exact inferInstanceAs
      (Decidable (den (witness v) f x ∧ den (witness v) t y ∧ (x = d ∨ z = a)))

theorem equalAtWitness (v : Nat → Point) (p q : Pat) (z : Point) :
    equalAt v (den (witness v) p) (den (witness v) q) z ↔
      den (witness v) p = den (witness v) q := by
  letI := witnessMembership v p
  letI := witnessMembership v q
  exact equalAtDecidable _ _ _ _

/-- The unrestricted corollary for arbitrary predicates uses classical logic. -/
theorem equalAtIff (v : Nat → Point) (p q : Matches Point) (z : Point) :
    equalAt v p q z ↔ p = q := by
  classical
  exact equalAtDecidable _ _ _ _

theorem many : ¬ Functional counter (.sym 0) := by
  rintro ⟨x, h⟩
  have ha : a = x := Eq.mp (congrFun h a) (show a ≠ d by decide)
  have hb : b = x := Eq.mp (congrFun h b) (show b ≠ d by decide)
  exact Point.noConfusion (ha.trans hb.symm)

theorem initialFailure :
    (den counter (.sym 0) a ∨ den counter .bot a) ∧
    ¬ predAUP counter (.hole (.sym 0, .bot)) a := by
  refine ⟨Or.inl (show a ≠ d by decide), ?_⟩
  rw [exactMeaning]
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact many (h _ List.mem_cons_self)
  · exact h

theorem deleteFailure :
    predAUP counter (.fixed (.sym 0)) a ∧
    ¬ predAUP counter (.hole (.sym 0, .sym 0)) a := by
  constructor
  · exact ⟨fun _ _ => False, (show a ≠ d by decide), Or.inl (by simp [binds, keys])⟩
  rw [exactMeaning]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact many (h _ List.mem_cons_self)

theorem notSeparating : ¬ Separates counter (.sym 0) .bot .bot .bot := by
  intro h
  have eq : den counter (.app (.sym 0) .bot) = den counter (.app .bot .bot) := by
    simp [den]
  exact Eq.mp (congrFun (h eq).1 a) (show a ≠ d by decide)

theorem decompositionFailure :
    let p := Pat.app (.sym 0) (.sym 1)
    predAUP counter (.hole (p, p)) a ∧
      ¬ predAUP counter (.app (.hole (.sym 0, .sym 0)) (.hole (.sym 1, .sym 1))) a := by
  intro p
  have single : den counter p = fun z => z = a := by
    funext z
    apply propext
    constructor
    · rintro ⟨x, _, hx, _, h | h⟩
      · exact False.elim (hx h)
      · exact h
    · intro h
      exact ⟨a, a, (show a ≠ d by decide), (show a ≠ d by decide), Or.inr h⟩
  constructor
  · refine ⟨fun _ z => z = a, rfl, .inl ?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨⟨a, rfl⟩, single.symm⟩
  rw [exactMeaning]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
    exact many (h (.sym 0, .sym 0) (by simp [keys]))

/-- Bound-variable and existential fragment of the AUP template language. -/
inductive Bound where
  /-- Zero-based de Bruijn index. -/
  | index (n : Nat)
  /-- Existential binder. -/
  | ex (body : Bound)

/-- Closedness test at a given binder depth. -/
def closedAt (depth : Nat) : Bound → Prop
  | .index n => n < depth
  | .ex body => closedAt (depth + 1) body

/-- Substitution.v lines 8–25 increment the target, leaving the replacement unchanged. -/
def insertAt (i : Nat) (r : Bound) : Bound → Bound
  | .index n => if n < i then .index n else if n = i then r else .index (n - 1)
  | .ex body => .ex (insertAt (i + 1) r body)

/-- Matching under a stack of element assignments, newest first. -/
def boundDen (env : List Point) (z : Point) : Bound → Prop
  | .index n => env[n]? = some z
  | .ex body => ∃ x, boundDen (x :: env) z body

/-- Equal residuals (s,s) in both branches reduce to identical singleton constraints. -/
def repeated (n : Nat) (t : Bound) (z : Point) : Prop :=
  ∃ env : List Point, env.length = n ∧
    (∀ x ∈ env, (fun y => y = x) = den counter (.sym 3)) ∧ boundDen env z t

/-- Removing the second duplicate under one binder captures the replacement.
Both the input and output are closed at their corresponding residual arities. -/
theorem captureFailure :
    let t := Bound.ex (.index 2)
    let r := insertAt 1 (.index 0) t
    closedAt 2 t ∧ closedAt 1 r ∧ r = .ex (.index 0) ∧
      (∀ z, repeated 2 t z ↔ z = a) ∧ (∀ z, repeated 1 r z) := by
  intro t r
  refine ⟨by simp [closedAt, t], by simp [closedAt, r, t, insertAt], rfl, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨env, len, h, x, hx⟩
      have he : env[1]? = some z := hx
      exact Eq.mp (congrFun (h z (List.mem_of_getElem? he)) z) rfl
    · rintro rfl
      exact ⟨[a, a], rfl, by simp; rfl, a, rfl⟩
  · intro z
    exact ⟨[a], rfl, by simp; rfl, z, rfl⟩

end Papers.applicative_matching
