module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Base

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- The empty partial heap. -/
@[expose] def empty : Heap := fun _ => none

/-- A singleton resource, including retained negative cells. -/
@[expose] def single (n : Nat) (v : Cell) : Heap :=
  fun i => if i = n then some v else none

/-- Pointwise disjoint union as a ternary relation, undefined on overlap. -/
@[expose] def Join (a b c : Heap) : Prop :=
  ∀ i, (a i = none ∧ c i = b i) ∨ (b i = none ∧ c i = a i)

variable {a b c ab bc abc : Heap}

/-- Commutation of disjoint composition. -/
theorem Join.symm (h : Join a b c) : Join b a c :=
  fun i => (h i).symm

/-- Right unit. -/
theorem right_unit (h : Heap) : Join h empty h := fun _ => Or.inr ⟨rfl, rfl⟩

/-- Left unit. -/
theorem left_unit (h : Heap) : Join empty h h := (right_unit h).symm

/-- Eliminate the right unit. -/
theorem Join.drop (h : Join a empty b) : b = a := by
  funext i
  rcases h i with hf | hs
  · exact hf.2.trans hf.1.symm
  · exact hs.2

/-- Reassociate to the right without assuming the intermediate union exists. -/
theorem Join.assoc (h : Join a b ab) (g : Join ab c abc) :
    ∃ t, Join b c t ∧ Join a t abc := by
  refine ⟨fun i => (b i).or (c i), fun i => ?_, fun i => ?_⟩
  all_goals dsimp only
  · rcases h i with ⟨_, ha⟩ | ⟨hb, _⟩
    · rcases g i with ⟨he, _⟩ | ⟨hc, _⟩
      · rw [← ha, he]
        exact Or.inl ⟨rfl, rfl⟩
      · right
        exact ⟨hc, by rw [hc]; cases b i <;> rfl⟩
    · rw [hb]
      exact Or.inl ⟨rfl, rfl⟩
  · rcases h i with ⟨ha, hv⟩ | ⟨hb, hv⟩ <;>
      rcases g i with ⟨he, hw⟩ | ⟨he, hw⟩
    · exact Or.inl ⟨ha, by rw [hw, ← hv, he]; rfl⟩
    · exact Or.inl ⟨ha, by rw [hw, hv, he]; cases b i <;> rfl⟩
    · exact Or.inl ⟨hv.symm.trans he, by rw [hw, hb]; rfl⟩
    · exact Or.inr ⟨by rw [hb, he]; rfl, hw.trans hv⟩

/-- Reassociate to the left. -/
theorem Join.unassoc (h : Join b c bc) (g : Join a bc abc) :
    ∃ t, Join a b t ∧ Join t c abc := by
  obtain ⟨t, hb, hc⟩ := h.symm.assoc g.symm
  exact ⟨t, hb.symm, hc.symm⟩

/-- A heap assertion with all non-heap parameters instantiated. -/
abbrev HP := Heap → Prop

/-- The linear unit. Pure assertions also consume exactly the empty heap. -/
@[expose] def emp : HP := fun h => h = empty

/-- Separating conjunction. -/
@[expose] def star (P Q : HP) : HP :=
  fun h => ∃ x y, Join x y h ∧ P x ∧ Q y

/-- Order of consumption does not matter to the logical meaning. -/
theorem star_comm (P Q : HP) : star P Q = star Q P := by
  funext h
  apply propext
  constructor <;> rintro ⟨x, y, j, l, r⟩ <;> exact ⟨y, x, j.symm, r, l⟩

/-- The separation algebra justifies flattening matching plans. -/
theorem star_assoc (P Q R : HP) : star (star P Q) R = star P (star Q R) := by
  funext h
  apply propext
  constructor
  · rintro ⟨xy, z, j, ⟨x, y, k, hx, hy⟩, hz⟩
    obtain ⟨t, f, g⟩ := k.assoc j
    exact ⟨x, t, g, hx, y, z, f, hy, hz⟩
  · rintro ⟨x, yz, j, hx, y, z, k, hy, hz⟩
    obtain ⟨t, f, g⟩ := k.unassoc j
    exact ⟨t, z, g, ⟨x, y, f, hx, hy⟩, hz⟩

/-- Left identity. -/
theorem emp_star (P : HP) : star emp P = P := by
  funext h
  apply propext
  constructor
  · rintro ⟨_, y, j, rfl, hy⟩
    exact j.symm.drop.symm ▸ hy
  · exact fun hp => ⟨empty, h, left_unit h, rfl, hp⟩

/-- Right identity. -/
theorem star_emp (P : HP) : star P emp = P := (star_comm P emp).trans (emp_star P)

/-- Iterated star. -/
@[expose] def sep {α : Type} (f : α → HP) : List α → HP
  | [] => emp
  | x :: xs => star (f x) (sep f xs)

variable {α : Type} {xs ys : List α}

/-- Multiset semantics for the symbolic resource and for assertion lists. -/
theorem sep_perm (f : α → HP) (p : xs.Perm ys) : sep f xs = sep f ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [sep, sep, ih]
  | swap x y l =>
    simp only [sep, ← star_assoc]
    rw [star_comm (f x) (f y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Decomposition holds with existentially chosen models of both pieces. -/
theorem sep_append (f : α → HP) (l r : List α) :
    sep f (l ++ r) = star (sep f l) (sep f r) := by
  induction l with
  | nil => rw [List.nil_append, sep, emp_star]
  | cons x xs ih => rw [List.cons_append, sep, sep, ih, star_assoc]

/-- Predicate interpretation at all ins and outs. No uniqueness of heap is imposed. -/
abbrev Preds := String → List Val → List Val → HP

/-- The exactness side condition of the UX fold rule. -/
@[expose] def Exact (P : HP) : Prop := ∀ {h k}, P h → P k → h = k

/-- Concrete resources after evaluating a simple assertion. -/
inductive Piece where
  | pure
  | cell (addr : Nat) (contents : Cell)
  | pred (p : String) (ins outs : List Val)

/-- Denotation of one resource. -/
@[expose] def Piece.mean (d : Preds) : Piece → HP
  | .pure => emp
  | .cell a v => fun h => h = single a v
  | .pred p i o => d p i o

/-- Meaning of a partial expression. Evaluation failure has no models. -/
@[expose] def meaning (d : Preds) : Option Piece → HP
  | none => fun _ => False
  | some q => q.mean d

/-- Ignore all folded predicate footprints, as in App. D.2's Wfc. -/
@[expose] def opaquePreds : Preds := fun _ _ _ => emp

/-- Symbolic spatial chunk, partial until its arguments have been evaluated. -/
abbrev Chunk := Env → Option Piece

/-- Enumeration of the explicit heap and multiset of predicate instances. -/
abbrev Res := List Chunk

/-- The authors' extended resource denotation. -/
@[expose] def models (d : Preds) (e : Env) (r : Res) : HP :=
  sep (fun t => meaning d (t e)) r

/-- Combined symbolic heap and predicates are independent of their enumeration. -/
theorem models_perm (d : Preds) (e : Env) {r q : Res} (p : r.Perm q) :
    models d e r = models d e q := sep_perm _ p

/-- Adding a resource corresponds to a separating conjunction. -/
theorem models_append (d : Preds) (e : Env) (r q : Res) :
    models d e (r ++ q) = star (models d e r) (models d e q) :=
  sep_append _ r q

/-- A singleton chunk has exactly its own models. -/
theorem models_one (d : Preds) (e : Env) (q : Chunk) :
    models d e [q] = meaning d (q e) := star_emp _

/-- The explicit cell addresses are naturals and pairwise distinct. -/
@[expose] def wfc (r : Res) (e : Env) : Prop := ∃ h, models opaquePreds e r h

/-- Restriction preserves address well-formedness. -/
theorem wfc_split {r l t : Res} {e : Env} (p : r.Perm (l ++ t)) (w : wfc r e) :
    wfc l e ∧ wfc t e := by
  obtain ⟨h, m⟩ := w
  rw [models_perm _ _ p, models_append] at m
  obtain ⟨a, b, _, ha, hb⟩ := m
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- Erasing predicate footprints from a model leaves a subheap. -/
theorem restrict_model {d : Preds} {e : Env} {r : Res} {h : Heap}
    (m : models d e r h) : ∃ a b, Join a b h ∧ models opaquePreds e r a := by
  induction r generalizing h with
  | nil => exact ⟨h, empty, right_unit h, m⟩
  | cons x xs ih =>
    change star (meaning d (x e)) (models d e xs) h at m
    obtain ⟨h₁, h₂, j, l, r⟩ := m
    obtain ⟨a, b, k, ma⟩ := ih r
    obtain ⟨t, ht, hj⟩ := k.unassoc j
    change ∃ a b, Join a b h ∧ star (meaning opaquePreds (x e)) (models opaquePreds e xs) a
    cases v : x e with
    | none => rw [v] at l; contradiction
    | some y =>
      rw [v] at l
      cases y with
      | pure | cell =>
        exact ⟨t, b, hj, h₁, a, ht, l, ma⟩
      | pred =>
        obtain ⟨u, _, ju⟩ := ht.symm.assoc hj
        exact ⟨a, u, ju, empty, a, left_unit a, rfl, ma⟩

/-- Models imply the explicit-heap checks, even in the presence of abstract predicates. -/
theorem model_wfc {d : Preds} {e : Env} {r : Res} {h : Heap}
    (m : models d e r h) : wfc r e := by
  obtain ⟨a, _, _, ma⟩ := restrict_model m
  exact ⟨a, ma⟩

/-- Extended symbolic states, with store denotation partial until defined. -/
abbrev Sym := Snapshot (Env → Option Store) Res PC

/-- State satisfaction is relational even for a fixed valuation. -/
@[expose] def Sym.holds (s : Sym) (d : Preds) (e : Env) (σ : State) : Prop :=
  s.pc e ∧ s.sto e = some σ.sto ∧ models d e s.res σ.heap

/-- Satisfiability. -/
@[expose] def sat (p : PC) : Prop := ∃ e, p e

/-- Well-formedness in denotational form. -/
@[expose] def Sym.wf (s : Sym) : Prop :=
  sat s.pc ∧ ∀ e, s.pc e → (∃ t, s.sto e = some t) ∧ wfc s.res e

/-- Compose a state with a store-free resource and conjoin the additional constraints. -/
@[expose] def Sym.add (s : Sym) (q : Res) (p : PC) : Sym :=
  ⟨s.sto, s.res ++ q, fun e => s.pc e ∧ p e ∧ wfc (s.res ++ q) e⟩

/-- Semantic composition of states. -/
theorem Sym.compose {s : Sym} {d : Preds} {e : Env} {σ : State} {h h' : Heap} {r : Res}
    {p : PC} (hs : s.holds d e σ) (hr : models d e r h) (hp : p e)
    (j : Join σ.heap h h') : (s.add r p).holds d e ⟨σ.sto, h'⟩ := by
  have m : models d e (s.res ++ r) h' := by
    rw [models_append]
    exact ⟨_, _, j, hs.2.2, hr⟩
  exact ⟨⟨hs.1, hp, model_wfc m⟩, hs.2.1, m⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
