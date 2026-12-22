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

public import Papers.next_700_memory_models.Symbolic

public section

namespace Papers.next_700_memory_models

variable {M H : Type}

section

variable {D : Model M H} {Γ : Context} {γ : Impl}
  {m : Mode} {o o' : Oracle} {t u : Sym H} {θ : Env} {s : Store Val}
  {p : Plan} {z : Answer} {a : Asrt} {k : Outcome} {c : Cmd} {b : M}

/-- Consumption retains the initial path condition on every branch. -/
theorem consume_pc {ok : Bool} (r : Consume D m p o t ok o' u z)
    (h : SatPC θ u.pc) : SatPC θ t.pc := by
  induction r with
  | emp | pureFail | predFail | unsupported => exact h
  | pure _ => exact (satPC_cons.mp h).2
  | res read _ =>
    cases read
    exact (satPC_append.mp (satPC_cons.mp h).2).2
  | resFail read => cases read <;> exact h
  | resMismatch read _ =>
    cases read
    exact (satPC_append.mp h).2
  | pred _ _ => exact (satPC_cons.mp (satPC_cons.mp h).2).2
  | predMismatch _ _ => exact (satPC_cons.mp h).2
  | star _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)
  | starFail _ ih | existsVal _ _ ih => exact ih h

/-- Production retains the frame's path condition. -/
theorem produce_pc (r : Produce D a t u) (h : SatPC θ u.pc) : SatPC θ t.pc := by
  induction r with
  | emp | pred => exact h
  | pure => exact (satPC_cons.mp h).2
  | res _ => exact (satPC_append.mp h).2
  | star _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)
  | left _ ih | right _ ih | existsVal _ ih => exact ih h

/-- Symbolic execution strengthens the path condition even on a failed attempt. -/
theorem execute_pc {policy : Reading} (r : Steps policy D Γ m o t c k o' u) (h : SatPC θ u.pc) :
    SatPC θ t.pc := by
  induction r with
  | skip | callAbort | callArity | foldMissing => exact h
  | foldMode | unfoldMode => exact (satPC_cons.mp h).2
  | assign | assignErr | branchErr | branchType | callEval =>
    exact (satPC_cons.mp h).2
  | evalErr => exact (satPC_append.mp (satPC_cons.mp h).2).2
  | length => exact (satPC_append.mp (satPC_append.mp (satPC_cons.mp h).2).2).2
  | act | nonOk => exact (satPC_append.mp (satPC_cons.mp h).2).2
  | seq _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)
  | seqFail _ _ ih => exact ih h
  | branch _ ih => exact (satPC_cons.mp (ih h)).2
  | call _ _ read _ _ prod =>
    have hv := produce_pc prod (satPC_cons.mp h).2
    exact (satPC_cons.mp (consume_pc read (satPC_cons.mp hv).2)).2
  | callFail _ _ read | foldFail _ _ read => exact (satPC_cons.mp (consume_pc read h)).2
  | fold _ _ read => exact (satPC_cons.mp (consume_pc read (satPC_cons.mp h).2)).2
  | unfold _ read _ prod => exact consume_pc read (produce_pc prod h)
  | unfoldFail _ read => exact consume_pc read h

end

/-- A finite successful bi-abductive run returns only ok or err. -/
@[expose] def Finished (k : Outcome) : Prop := k = .ok ∨ k = .err

/-- Non-sequences are handled by the base engine. -/
@[expose] def Atomic : Cmd → Prop
  | .seq _ _ => False
  | _ => True

/-- §5.6. The fix strategy sees the failed state. A retry produces its fix into
the original state with the failed path condition, then accumulates the anti-heap. -/
inductive BiAt (r : Reading) (D : Model M H) (Γ : Context) (fix : Sym H → Asrt → Prop) :
    Oracle → Sym H → Cmd → Outcome → Oracle → Sym H → Asrt → Prop where
  | done {o t c k o' u} : Atomic c → Steps r D Γ .ux o t c k o' u → Finished k →
      BiAt r D Γ fix o t c k o' u .emp
  | retry {o t c l o' v a w k o'' u b} : Atomic c → Steps r D Γ .ux o t c l o' v →
      (l = .miss ∨ l = .abort) → fix v a → Produce D a {t with pc := v.pc} w →
      BiAt r D Γ fix o' w c k o'' u b → BiAt r D Γ fix o t c k o'' u (.star a b)
  | stop {o t c d o' u a} : BiAt r D Γ fix o t c .err o' u a →
      BiAt r D Γ fix o t (.seq c d) .err o' u a
  | seq {o t c o' v a d k o'' u b} : BiAt r D Γ fix o t c .ok o' v a →
      BiAt r D Γ fix o' v d k o'' u b → BiAt r D Γ fix o t (.seq c d) k o'' u (.star a b)

/-- Bi-abduction using the literal rules. -/
abbrev Bi (D : Model M H) := BiAt .printed D

/-- Theorem 5.4 as a proposition. The input is tested under the final path condition. -/
@[expose] def BiSound (D : Model M H) (γ : Impl) (Γ : Context)
    (fix : Sym H → Asrt → Prop) : Prop :=
  ∀ {o t c k o' u a θ s' b}, Bi D Γ fix o t c k o' u a → Models D θ s' b u →
    ∃ s x f w, Models D θ s x {t with pc := u.pc} ∧ Holds D θ a f ∧
      D.join x f w ∧ Eval D γ s w c k s' b

variable {D : Model M H} {Γ : Context} {γ : Impl} {fix : Sym H → Asrt → Prop}
  {o o' : Oracle} {t u : Sym H} {θ : Env} {s : Store Val}
  {a : Asrt} {k : Outcome} {c : Cmd} {b : M}

/-- Conditional reduction in §5.6. Assuming the *conclusion* of Theorem 5.3,
the concrete UX frame property and resource production suffice for bi-abduction.
This stronger form recovers the original path condition. -/
theorem bi_recover (frame : FrameUX D) (prod : ProduceResUX D)
    (ux : EngineUX D γ Γ .ux) (run : Bi D Γ fix o t c k o' u a)
    (h : Models D θ s b u) :
    ∃ q x f w, Models D θ q x t ∧ Holds D θ a f ∧ D.join x f w ∧ Eval D γ q w c k s b := by
  induction run generalizing s b with
  | done _ exec fin =>
    obtain ⟨q, x, step, m⟩ := ux exec (by
      rcases fin with rfl | rfl <;> simp [Allowed]) h
    exact ⟨q, x, D.emp, x, m, rfl, D.comm (D.unit _), step⟩
  | retry _ attempt _ _ add _ ih =>
    obtain ⟨q, y, f, w, hy, hf, jy, step⟩ := ih h
    obtain ⟨a, x, j, ha, hx⟩ := produce_ux prod add hy
    obtain ⟨af, jaf, jw⟩ := D.assoc (D.comm j) jy
    exact ⟨q, x, af, w, ⟨hx.1, execute_pc attempt hx.2.1, hx.2.2⟩,
      ⟨a, f, jaf, ha, hf⟩, jw, step⟩
  | stop _ ih =>
    obtain ⟨q, x, f, w, m, hf, jw, step⟩ := ih h
    exact ⟨q, x, f, w, m, hf, jw, .seqFail step (by decide)⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨q₂, y, f₂, w₂, hy, hf₂, j₂, step₂⟩ := ih₂ h
    obtain ⟨q₁, x, f₁, w₁, hx, hf₁, j₁, step₁⟩ := ih₁ hy
    obtain ⟨w, j, framed⟩ := eval_frame_ux frame step₁ (by decide) j₂
    obtain ⟨f, jf, jw⟩ := D.assoc j₁ j
    exact ⟨q₁, x, f, w, hx, ⟨f₁, f₂, jf, hf₁, hf₂⟩, jw, .seq framed step₂⟩

/-- Theorem 5.4 follows from UX engine soundness without any symbolic frame operator.
This is a conditional implication, not an unconditional proof for the printed engine. -/
theorem bi_of_ux (frame : FrameUX D) (prod : ProduceResUX D)
    (ux : EngineUX D γ Γ .ux) : BiSound D γ Γ fix := by
  intro o t c k o' u a θ s b run h
  obtain ⟨q, x, f, w, m, hf, jw, step⟩ := bi_recover frame prod ux run h
  exact ⟨q, x, f, w, ⟨m.1, h.2.1, m.2.2⟩, hf, jw, step⟩

end Papers.next_700_memory_models
