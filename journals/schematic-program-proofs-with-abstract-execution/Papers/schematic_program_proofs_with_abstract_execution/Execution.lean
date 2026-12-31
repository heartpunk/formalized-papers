module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/


public import Papers.schematic_program_proofs_with_abstract_execution.Sets

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

variable {N D S : Type}

/-- Interpretations supply a denotation for each rigid symbol. A denotation may be a function. -/
abbrev Env (N D : Type) := N → D

/-- Definition 1, interpreted. The remaining program may have no normal result. -/
structure SES (N D S : Type) where
  /-- The rigid vocabulary of this state. -/
  names : Ensemble N
  /-- Conjunction of the path formulas. -/
  path : Env {n // names n} D → Ensemble S
  /-- Evaluation of the symbolic update. -/
  store : Env {n // names n} D → S → S
  /-- Evaluation of the program counter in the updated state. -/
  pc : Env {n // names n} D → S → Option S

/-- Restriction makes preservation of the denotation under agreement automatic. -/
def restrict (f : N → Prop) (k : Env N D) : Env {n // f n} D := fun n => k n.val

/-- Definition 2 with a fixed interpretation. -/
def concrK (i : SES N D S) (k : Env N D) (s t : S) : Prop :=
  let r := restrict i.names k
  s ∈ i.path r ∧ i.pc r (i.store r s) = some t

/-- Definition 2, taking the union over interpretations. -/
def concr (i : SES N D S) (s t : S) : Prop := ∃ k, concrK i k s t

/-- Definition 3, additionally taking the union over initial states. -/
def meaning (i : SES N D S) (t : S) : Prop := ∃ s, concr i s t

/-- Definition 4's conservative extension, including symbols interpreted by functions. -/
def Extends (i : SES N D S) (k k' : Env N D) : Prop :=
  ∀ n, n ∈ i.names → k n = k' n

theorem conservative {i : SES N D S} {k k' : Env N D} (h : Extends i k k') (s t : S) :
    concrK i k s t ↔ concrK i k' s t := by
  have eq : restrict i.names k = restrict i.names k' := funext fun n => h n.val n.property
  unfold concrK
  rw [eq]

/-- One input and a nonempty set of successors, page 9. -/
structure Step (A : Type) where
  /-- Successor relation with the whole set as second argument. -/
  fires : A → Ensemble (A → Prop)
  /-- Each actual step has at least one successor. -/
  inhabited : ∀ i os, os ∈ fires i → ∃ o, os o

/-- Well-founded expansion of a frontier. The second constructor takes the union of all
children. Infinite branching need not give a finite tree or a uniform bound on depth. -/
inductive Run {A : Type} (δ : Step A) : A → (A → Prop) → Prop where
  /-- Zero transitions. -/
  | stop (i) : Run δ i (fun o => o = i)
  /-- Expand one node and continue independently on each successor. -/
  | expand {i os} (step : os ∈ δ.fires i) (rest : A → A → Prop)
      (children : ∀ o, os o → Run δ o (rest o)) :
      Run δ i (fun l => ∃ o, os o ∧ rest o l)

/-- Finite reflexive-transitive closure on frontiers, allowing an arbitrary
subcollection to step in each round. Even one round may have infinitely many leaves. -/
inductive Star {A : Type} (δ : Step A) : (A → Prop) → (A → Prop) → Prop where
  /-- Zero rounds. -/
  | refl (xs) : Star δ xs xs
  /-- Extend a derivation with a frontier of steps or retained leaves. -/
  | extend {xs ys} (prev : Star δ xs ys) (next : A → A → Prop)
      (one : ∀ y, ys y → next y = (· = y) ∨ next y ∈ δ.fires y) :
      Star δ xs (fun z => ∃ y, ys y ∧ next y z)

theorem graft {A : Type} {d : Step A} {i xs} (tree : Run d i xs)
    (next : A → A → Prop) (attach : ∀ x, xs x → Run d x (next x)) :
    Run d i (fun z => ∃ x, xs x ∧ next x z) := by
  induction tree with
  | stop a =>
    have e : (fun z => ∃ x, x = a ∧ next x z) = next a := by
      funext z
      simp
    rw [e]
    exact attach _ rfl
  | @expand a ys step rest kids ih =>
    let joined := fun y z => ∃ x, rest y x ∧ next x z
    have eq : (fun z => ∃ x, (∃ y, ys y ∧ rest y x) ∧ next x z) =
        fun z => ∃ y, ys y ∧ joined y z := by
      funext z
      apply propext
      constructor
      · rintro ⟨x, ⟨y, hy, hx⟩, hz⟩
        exact ⟨y, hy, x, hx, hz⟩
      · rintro ⟨y, hy, x, hx, hz⟩
        exact ⟨x, ⟨y, hy, hx⟩, hz⟩
    rw [eq]
    exact .expand step joined (fun y hy => ih y hy (fun x hx => attach x ⟨y, hy, hx⟩))

/-- In particular the tree theorems apply to the ordinary finite closure of steps. -/
theorem ofStar {A : Type} {d : Step A} {i : A} {xs : A → Prop}
    (r : Star d (· = i) xs) : Run d i xs := by
  induction r with
  | refl => exact .stop i
  | extend _ next one ih =>
    apply graft ih next
    intro y hy
    rcases one y hy with h | h
    · rw [h]
      exact .stop _
    · have e : next y = (fun z => ∃ x, next y x ∧ z = x) := by
        funext z
        simp
      exact e.symm ▸ Run.expand h (fun x => (· = x)) (fun x _ => .stop _)

variable {δ : Step (SES N D S)} {i : SES N D S} {os : SES N D S → Prop}

/-- Definition 4. The successor need not have the same initial store. -/
def Exhaustive (d : Step (SES N D S)) : Prop :=
  ∀ a out, out ∈ d.fires a → ∀ k s t, concrK a k s t →
    ∃ k' b u, Extends a k k' ∧ out b ∧ concrK b k' u t

/-- Definition 5. Precision keeps the same interpretation. -/
def Precise (d : Step (SES N D S)) : Prop :=
  ∀ a out, out ∈ d.fires a → ∀ b, out b → ∀ k s t, concrK b k s t → ∃ u, concrK a k u t

/-- Definition 6 read as universal quantification over the concretizations. -/
def label (a : SES N D S) (post : Env N D → S → Prop) (k : Env N D) (s : S) : Prop :=
  ∀ t, concrK a k s t → post k t

/-- Validity of a labeled state in every structure and every initial state. -/
def Valid (a : SES N D S) (p : Env N D → S → Prop) : Prop := ∀ k s, label a p k s

theorem preciseRun (hp : Precise δ) (r : Run δ i os) :
    ∀ o, os o → ∀ k s t, concrK o k s t → ∃ u, concrK i k u t := by
  induction r with
  | stop => rintro o rfl k s t h; exact ⟨s, h⟩
  | expand step _ _ ih =>
    rintro l ⟨o, ho, hl⟩ k s t h
    obtain ⟨u, hu⟩ := ih o ho l hl k s t h
    exact hp _ _ step _ ho k u t hu

/-- Lemma 1, without extracting a witness from non-validity. -/
theorem lemmaOne {p : Env N D → S → Prop} {o : SES N D S}
    (hp : Precise δ) (r : Run δ i os) (ho : os o) (bad : ¬Valid o p) : ¬Valid i p :=
  fun ok => bad fun k s t h => by
    obtain ⟨u, hu⟩ := preciseRun hp r o ho k s t h
    exact ok k u t hu

/-- Semantic support of a formula by a set of rigid symbols. -/
def Supported (p : Env N D → S → Prop) (ns : N → Prop) : Prop :=
  ∀ k k', (∀ n, ns n → k n = k' n) → ∀ t, p k t ↔ p k' t

/-- Additional discipline sufficient for Lemma 2. Only postcondition names must survive. -/
def Retains (d : Step (SES N D S)) (ns : N → Prop) : Prop :=
  ∀ a out, out ∈ d.fires a → ∀ b, out b → ∀ n, ns n → a.names n → b.names n

theorem lemmaTwoRetained {p : Env N D → S → Prop} {ns : N → Prop}
    (hx : Exhaustive δ) (r : Run δ i os) (hp : Supported p ns) (keep : Retains δ ns)
    (used : ∀ n, ns n → i.names n) (ok : ∀ o, os o → Valid o p) : Valid i p := by
  induction r with
  | stop a => exact ok a rfl
  | expand step _ _ ih =>
    intro k s t h
    obtain ⟨k', b, u, hk, hb, hu⟩ := hx _ _ step k s t h
    apply (hp k k' (fun n hn => hk n (used n hn)) t).mpr
    exact ih b hb (fun n hn => keep _ _ step b hb n hn (used n hn))
      (fun l hl => ok l ⟨b, hb, hl⟩) k' u t hu

namespace Lost

/-- One symbol c and one Boolean program variable. -/
abbrev State := SES Unit Bool Bool

/-- State x := c. -/
def start : State := ⟨fun _ => True, fun _ _ => True, fun k _ => k ⟨(), trivial⟩,
  fun _ => some⟩

/-- No symbols, no restrictions. -/
def mid : State := ⟨fun _ => False, fun _ _ => True, fun _ => id, fun _ => some⟩

/-- State x := !c. -/
def last : State := ⟨fun _ => True, fun _ _ => True, fun k _ => !(k ⟨(), trivial⟩),
  fun _ => some⟩

/-- Two admissible singleton steps under the occurrence-based reading of Definition 4. -/
def steps : Step State where
  fires a := fun out => (a = start ∧ out = (· = mid)) ∨ (a = mid ∧ out = (· = last))
  inhabited := by
    rintro a out (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨mid, rfl⟩
    · exact ⟨last, rfl⟩

theorem both : Exhaustive steps := by
  rintro a out (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k s t _
  · exact ⟨k, mid, t, fun _ _ => rfl, rfl, trivial, rfl⟩
  · refine ⟨fun _ => !t, last, t, fun _ h => False.elim h, rfl, trivial, ?_⟩
    change some (!(!t)) = some t
    cases t <;> rfl

/-- A fresh interpretation of c at the second step need not agree with the first. -/
theorem lemmaTwoFails :
    Exhaustive steps ∧ Supported (fun (k : Unit → Bool) t => t ≠ k ()) start.names ∧
    ∃ out, Star steps (· = start) out ∧ (∀ o, out o → Valid o (fun k t => t ≠ k ())) ∧
      ¬Valid start (fun k t => t ≠ k ()) := by
  refine ⟨both, fun k k' h t => by dsimp; rw [h () trivial], ?_⟩
  have first : Star steps (· = start) (· = mid) := by
    have step := Star.extend (Star.refl (δ := steps) (· = start))
      (fun _ => (· = mid)) (by rintro _ rfl; exact .inr (.inl ⟨rfl, rfl⟩))
    simpa using step
  have second := Star.extend first (fun _ => (· = last))
    (by rintro _ rfl; exact .inr (.inr ⟨rfl, rfl⟩))
  refine ⟨_, second, ?_, ?_⟩
  · rintro o ⟨_, _, rfl⟩ k s t ⟨_, e⟩
    change some (!(k ())) = some t at e
    cases Option.some.inj e
    cases k () <;> decide
  · intro h
    exact h (fun _ => true) false true ⟨trivial, rfl⟩ rfl

end Lost

end Papers.schematic_program_proofs_with_abstract_execution
