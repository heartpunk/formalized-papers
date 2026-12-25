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

public import Papers.next_700_memory_models.BiAbduction
public import Papers.next_700_memory_models.Branching
public import Papers.next_700_memory_models.CHERI
public import Papers.next_700_memory_models.Cases
public import Papers.next_700_memory_models.Countermodel
public import Papers.next_700_memory_models.Fractional
public import Papers.next_700_memory_models.Simulation
public import Papers.next_700_memory_models.Obstructions
public import Papers.next_700_memory_models.ReadCell
public import Papers.next_700_memory_models.Supported
public import Papers.next_700_memory_models.Entry
public import Papers.next_700_memory_models.DirectOX
public import Papers.next_700_memory_models.VerifyDirect
public import Papers.next_700_memory_models.Restore
public import Papers.next_700_memory_models.DirectUX
public import Papers.next_700_memory_models.Repair
public import Papers.next_700_memory_models.Retry
public import Papers.next_700_memory_models.Support
public import Papers.next_700_memory_models.Client
public import Papers.next_700_memory_models.Obligations
public import Papers.next_700_memory_models.Review
public import Papers.next_700_memory_models.Verification

public section

namespace Papers.next_700_memory_models

/-- Lemma 5.1. Bundle the four directions at the assertion level. OX and UX retain
their individual resource hypotheses, so clients need only the applicable direction. -/
theorem consume_produce {M H : Type} (D : Model M H) :
    (ConsumeResOX D → ∀ {m p o t θ s w}, m ≠ .ux →
      SafeConsume D m p o t → Models D θ s w t →
      ∃ o' u z x y, Consume D m p o t true o' u z ∧ D.join x y w ∧
        Holds D θ (p.inst z) x ∧ Models D θ s y u) ∧
    (ConsumeResUX D → ∀ {m p o t o' u z θ x s y w}, m ≠ .ox →
      Consume D m p o t true o' u z → Holds D θ (p.inst z) x →
      Models D θ s y u → D.join x y w → Models D θ s w t) ∧
    (ProduceResOX D → ∀ {a θ x s f t w}, Producible a →
      Holds D θ a x → Models D θ s f t → D.join x f w →
      ∃ u, Produce D a t u ∧ Models D θ s w u) ∧
    (ProduceResUX D → ∀ {a t u θ s w}, Produce D a t u → Models D θ s w u →
      ∃ x f, D.join x f w ∧ Holds D θ a x ∧ Models D θ s f t) :=
  ⟨fun ox _ _ _ _ _ _ _ => consume_ox ox, fun ux _ _ _ _ _ _ _ _ _ _ _ _ => consume_ux ux,
    fun ox _ _ _ _ _ _ _ => produce_ox ox, fun ux _ _ _ _ _ _ => produce_ux ux⟩

end Papers.next_700_memory_models
