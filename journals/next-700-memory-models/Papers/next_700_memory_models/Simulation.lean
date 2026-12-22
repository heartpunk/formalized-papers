module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Concrete

public section

namespace Papers.next_700_memory_models

namespace Simulation

variable {M H N K : Type} {D : Model M H} {A : Model N K} {R : M → N → Prop}
  {γ : Impl} {s q : Store Val} {a b : M} {x y : N} {c : Cmd} {k : Outcome}

/-- §5.6. Every ordinary action can be followed in the annotated model. -/
@[expose] def Forward (D : Model M H) (A : Model N K) (R : M → N → Prop) : Prop :=
  ∀ {a n i k b u x}, D.action a n i k b u → R a x → ∃ y, R b y ∧ A.action x n i k y u

/-- An annotated action can also be traced back from each related ordinary result. -/
@[expose] def Backward (D : Model M H) (A : Model N K) (R : M → N → Prop) : Prop :=
  ∀ {x n i k y u b}, A.action x n i k y u → R b y → ∃ a, R a x ∧ D.action a n i k b u

/-- Lift the forward condition through sequencing and calls. -/
theorem forward {r : Reading} (sim : Forward D A R) (run : Run r D γ s a c k q b) (h : R a x) :
    ∃ y, R b y ∧ Run r A γ s x c k q y := by
  induction run generalizing x with
  | localStep e => exact ⟨_, h, .localStep e⟩
  | act e r len =>
    obtain ⟨y, hy, ry⟩ := sim r h
    exact ⟨y, hy, .act e ry len⟩
  | length e r len =>
    obtain ⟨y, hy, ry⟩ := sim r h
    exact ⟨y, hy, .length e ry len⟩
  | nonOk e r bad same =>
    obtain ⟨y, hy, ry⟩ := sim r h
    exact ⟨y, hy, .nonOk e ry bad same⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, rz⟩ := ih₁ h
    obtain ⟨y, hy, ry⟩ := ih₂ hz
    exact ⟨y, hy, .seq rz ry⟩
  | seqFail _ bad ih =>
    obtain ⟨y, hy, ry⟩ := ih h
    exact ⟨y, hy, .seqFail ry bad⟩
  | branch e _ ih =>
    obtain ⟨y, hy, ry⟩ := ih h
    exact ⟨y, hy, .branch e ry⟩
  | call fn arity args _ ret ih =>
    obtain ⟨y, hy, ry⟩ := ih h
    exact ⟨y, hy, .call fn arity args ry ret⟩

/-- The backward simulation follows the same derivation in reverse order. -/
theorem backward {r : Reading} (sim : Backward D A R) (run : Run r A γ s x c k q y) (h : R b y) :
    ∃ a, R a x ∧ Run r D γ s a c k q b := by
  induction run generalizing b with
  | localStep e => exact ⟨_, h, .localStep e⟩
  | act e r len =>
    obtain ⟨a, ha, ra⟩ := sim r h
    exact ⟨a, ha, .act e ra len⟩
  | length e r len =>
    obtain ⟨a, ha, ra⟩ := sim r h
    exact ⟨a, ha, .length e ra len⟩
  | nonOk e r bad same =>
    obtain ⟨a, ha, ra⟩ := sim r h
    exact ⟨a, ha, .nonOk e ra bad same⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨z, hz, rz⟩ := ih₂ h
    obtain ⟨a, ha, ra⟩ := ih₁ hz
    exact ⟨a, ha, .seq ra rz⟩
  | seqFail _ bad ih =>
    obtain ⟨a, ha, ra⟩ := ih h
    exact ⟨a, ha, .seqFail ra bad⟩
  | branch e _ ih =>
    obtain ⟨a, ha, ra⟩ := ih h
    exact ⟨a, ha, .branch e ra⟩
  | call fn arity args _ ret ih =>
    obtain ⟨a, ha, ra⟩ := ih h
    exact ⟨a, ha, .call fn arity args ra ret⟩

variable {P P' : Assertion} {Q Q' : Outcome → Assertion}

/-- Transport verification results. Only the precondition needs a choice of annotations. -/
theorem transport_sl {r : Reading} (sim : Forward D A R)
    (pre : ∀ θ s a, Holds D θ (P s) a → ∃ x, R a x ∧ Holds A θ (P' s) x)
    (post : ∀ θ k q b y, R b y → Holds A θ (Q' k q) y → Holds D θ (Q k q) b)
    (valid : SLAt r A γ P' c Q') : SLAt r D γ P c Q := by
  intro θ s a k q b hp r
  obtain ⟨x, hx, p⟩ := pre _ _ _ hp
  obtain ⟨y, hy, ry⟩ := forward sim r hx
  obtain ⟨safe, hq⟩ := valid _ _ _ _ _ _ p ry
  exact ⟨safe, post _ _ _ _ _ hy hq⟩

/-- Transport bug witnesses. The choice of annotations now belongs to the postcondition. -/
theorem transport_isl {r : Reading} (sim : Backward D A R)
    (pre : ∀ θ s a x, R a x → Holds A θ (P' s) x → Holds D θ (P s) a)
    (post : ∀ θ k q b, Holds D θ (Q k q) b → ∃ y, R b y ∧ Holds A θ (Q' k q) y)
    (valid : ISLAt r A γ P' c Q') : ISLAt r D γ P c Q := by
  intro θ k q b good hq
  obtain ⟨y, hy, p⟩ := post _ _ _ _ hq
  obtain ⟨s, x, hp, r⟩ := valid _ _ _ _ good p
  obtain ⟨a, ha, ra⟩ := backward sim r hy
  exact ⟨s, a, pre _ _ _ _ ha hp, ra⟩

end Simulation

end Papers.next_700_memory_models
