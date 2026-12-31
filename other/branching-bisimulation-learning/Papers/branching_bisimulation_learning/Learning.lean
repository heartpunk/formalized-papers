module

/- Alessandro Abate, Mirco Giacobbe, Christian Micheletti and Yannik Schnitzer,
Branching Bisimulation Learning, CAV 2025, pp. 161–184.
https://doi.org/10.1007/978-3-031-98685-7_8
© The Authors 2025, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.branching_bisimulation_learning.Paths

@[expose] public section

namespace Papers.branching_bisimulation_learning

variable {S : Type} {k : Nat} {edge R obs : S → S → Prop} {r : S → S → Nat}

/-- Equations 1–3. -/
def LocalRule (step rel : S → S → Prop) (rank : S → S → Nat) : Prop :=
  ∀ s u t, rel s t → step s u →
    (∃ v, step t v ∧ rel u v) ∨
    (rel s u ∧ rank u u < rank s s) ∨
    ∃ v, step t v ∧ rel t v ∧ rank u v < rank u t

/-- Theorem 2, unrestricted partitions. Choice selects a single local witness.
The path construction itself and the finite search below require no choice. -/
theorem theoremTwo (e : Equivalence R) (labels : ∀ s t, R s t → obs s t)
    (h : LocalRule edge R r) : Bisim edge R obs := by
  apply selected (r := r) e labels
  intro s u t hs hu
  apply Classical.choice
  rcases h s u t hs hu with ⟨v, hv, hv'⟩ | ⟨h₁, h₂⟩ | ⟨v, hv, hv', lt⟩
  · exact ⟨.both v hv hv'⟩
  · exact ⟨.left h₁ h₂⟩
  exact ⟨.right v hv hv' lt⟩

/-- Equation 4. Duplicates need no special treatment. -/
def edgeOf (σ : S → Fin k → S) (s t : S) : Prop := ∃ i, σ s i = t

/-- Equations 5–7. The conjunction over i scopes over all three alternatives. -/
def psi (σ : S → Fin k → S) (rel : S → S → Prop) (rank : S → S → Nat)
    (s t : S) : Prop :=
  ∀ i, (∃ j, rel (σ s i) (σ t j)) ∨
    (rel s (σ s i) ∧ rank (σ s i) (σ s i) < rank s s) ∨
    ∃ j, rel t (σ t j) ∧ rank (σ s i) (σ t j) < rank (σ s i) t

variable {σ : S → Fin k → S}

/-- Both directions of the finite substitution used in Theorem 3. -/
theorem unfold_rule :
    LocalRule (edgeOf σ) R r ↔ ∀ s t, R s t → psi σ R r s t := by
  constructor
  · intro h s t eq i
    rcases h _ _ _ eq ⟨i, rfl⟩ with ⟨v, ⟨j, rfl⟩, hv⟩ | h' | ⟨v, ⟨j, rfl⟩, hv⟩
    · exact .inl ⟨j, hv⟩
    · exact .inr (.inl h')
    exact .inr (.inr ⟨j, hv⟩)
  rintro h s u t eq ⟨i, rfl⟩
  rcases h s t eq i with ⟨j, hv⟩ | h' | ⟨j, hv⟩
  · exact .inl ⟨_, ⟨j, rfl⟩, hv⟩
  · exact .inr (.inl h')
  exact .inr (.inr ⟨_, ⟨j, rfl⟩, hv⟩)

/-- Theorem 3, stated for an arbitrary presentation satisfying equation 4. -/
theorem theoremThree (presentation : edge = edgeOf σ)
    (e : Equivalence R) (labels : ∀ s t, R s t → obs s t)
    (h : ∀ s t, R s t → psi σ R r s t) : Bisim edge R obs := by
  subst edge
  exact theoremTwo e labels (unfold_rule.mpr h)

/-- Witness extraction from a finite disjunction by structural search. -/
def witness {α : Type} (p : α → Prop) [DecidablePred p] :
    (xs : List α) → (∃ x ∈ xs, p x) → {x // p x}
  | [], h => False.elim (by simp at h)
  | x :: xs, h =>
    if hit : p x then ⟨x, hit⟩ else
      witness p xs (by
        obtain ⟨y, hy, py⟩ := h
        rcases List.mem_cons.mp hy with he | hm
        · subst y; exact False.elim (hit py)
        exact ⟨y, hm, py⟩)

/-- Constructive Theorem 3. Search the outgoing indices, even when equality
of concrete states is undecidable. -/
def selectFinite [DecidableRel R] (h : ∀ s t, R s t → psi σ R r s t) :
    Select (edgeOf σ) R r := by
  intro s u t eq edge'
  have rule := unfold_rule.mpr h s u t eq edge'
  if hl : R s u ∧ r u u < r s s then exact .left hl.1 hl.2
  else
    let test := fun j => R u (σ t j) ∨ (R t (σ t j) ∧ r u (σ t j) < r u t)
    have yes : ∃ j ∈ List.finRange k, test j := by
      rcases rule with ⟨v, ⟨j, rfl⟩, hv⟩ | hv | ⟨v, ⟨j, rfl⟩, hv⟩
      · exact ⟨j, List.mem_finRange _, .inl hv⟩
      · exact False.elim (hl hv)
      exact ⟨j, List.mem_finRange _, .inr hv⟩
    let j := witness test (List.finRange k) yes
    if both : R u (σ t j.val) then exact .both _ ⟨j.val, rfl⟩ both
    else
      have hr := Or.resolve_left j.property both
      exact .right _ ⟨j.val, rfl⟩ hr.1 hr.2

/-- Equations 8–11, for any parameters of a label-preserving classifier
template and rank template. The conclusion uses the very same parameters. -/
theorem corollaryOne {Θ H : Type} {m : Nat}
    (f : Θ → S → Fin m) (rank : H → S → S → Nat)
    (labels : ∀ θ s t, f θ s = f θ t → obs s t) (θ : Θ) (η : H)
    (h : ∀ s t, f θ s = f θ t → psi σ (fun x y => f θ x = f θ y) (rank η) s t) :
    Bisim (edgeOf σ) (fun x y => f θ x = f θ y) obs :=
  selected ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (labels θ) (selectFinite h)
/-- Combine class-specific ranks by dispatch on the second argument.
Dispatching on the first argument would be wrong when equation 10 tests
a successor outside the original class. -/
def combine {m : Nat} (f : S → Fin m) (ranks : Fin m → S → S → Nat) (s t : S) :=
  ranks (f t) s t

/-- Equations 13 and 15 reduce to the ordinary rule, pair by pair, because
each comparison uses two second arguments in the starting class. -/
theorem piecewise {m : Nat} (f : S → Fin m) (ranks : Fin m → S → S → Nat)
    (s t : S) (eq : f s = f t) :
    psi σ (fun x y => f x = f y) (combine f ranks) s t ↔
    psi σ (fun x y => f x = f y) (ranks (f s)) s t := by
  constructor <;> intro h i <;>
    rcases h i with hm | ⟨hu, lt⟩ | ⟨j, hv, lt⟩
  · exact .inl hm
  · exact .inr (.inl ⟨hu, by simpa only [combine, ← hu] using lt⟩)
  · exact .inr (.inr ⟨j, hv, by simpa only [combine, ← hv, ← eq] using lt⟩)
  · exact .inl hm
  · exact .inr (.inl ⟨hu, by simpa only [combine, ← hu] using lt⟩)
  exact .inr (.inr ⟨j, hv, by simpa only [combine, ← hv, ← eq] using lt⟩)
end Papers.branching_bisimulation_learning
