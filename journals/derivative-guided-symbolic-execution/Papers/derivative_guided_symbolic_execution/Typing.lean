module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.derivative_guided_symbolic_execution.Discrepancies

public section

namespace Papers.derivative_guided_symbolic_execution

namespace Program

/-- A single generated value together with a test of its first-order projection. -/
@[expose] def probe (τ : Ty) (test : Const → Prop) : Expr :=
  .bind 0 (.gen τ) (.assume fun ρ => test (ρ.localVar 0))

/-- Raw assignments allow any value satisfying the test, independently of τ. -/
theorem probe_raw (τ : Ty) (test : Const → Prop) (v : Const) (h : test v) :
    Falsified Step terminal (start (probe τ test)) .zero :=
  ⟨_, _, _, ⟨_, rfl⟩,
    .snoc (.snoc (.snoc .refl (.letExp .genSym) rfl) .letVal rfl) .assume rfl,
    fun _ => v, [], ⟨trivial, h⟩, rfl, id⟩

/-- Every terminating probe tested exactly the symbol allocated at serial zero. -/
theorem probe_path {τ : Ty} {test : Const → Prop} {x : Program} {φ : World → Prop}
    {t : RE World Event} (run : Naive Step (start (probe τ test)) topPC .eps x φ t) :
    x = start (probe τ test) ∨
    x = ⟨[τ], .bind 0 (.val (.first fun ρ => ρ.world (.fresh τ 0)))
      (.assume fun ρ => test (ρ.localVar 0))⟩ ∨
    x = ⟨[τ], .assume fun ρ => test (ρ.world (.fresh τ 0))⟩ ∨
    (x = ⟨[τ], .unit⟩ ∧ ∀ σ, φ σ → test (σ (.fresh τ 0))) := by
  induction run with
  | refl => exact .inl rfl
  | snoc _ step _ ih =>
    rcases ih with rfl | rfl | rfl | ⟨rfl, _⟩
    · cases step with
      | letExp s => cases s; exact .inr (.inl rfl)
    · cases step with
      | letVal => exact .inr (.inr (.inl rfl))
      | letExp s => cases s
    · cases step with
      | assume => exact .inr (.inr (.inr ⟨rfl, fun _ h => h.2⟩))
    · cases step

/-- An impossible test cannot be falsified in either typed search mode. -/
theorem probe_rejected (inputs : List (Ty × Nat)) (m : Mode) (τ : Ty) (test : Const → Prop)
    (impossible : ∀ v, HasSort v τ → ¬ test v) :
    ¬ ∃ x φ d, terminal x ∧ Search Step m (start (probe τ test)) topPC ([], .zero) x φ d ∧
      Reachable (fun σ => Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true := by
  rw [← typed_falsification_iff]
  rintro ⟨x, φ, t, ⟨v, hv⟩, run, σ, w, ⟨sorted, pc⟩, _⟩
  rcases probe_path run with rfl | rfl | rfl | ⟨rfl, tested⟩
  · cases hv
  · cases hv
  · cases hv
  · exact impossible _ sorted.2.1 (tested σ pc)

/-- Both review regressions, including gen unit with a Boolean witness. -/
theorem probes (inputs : List (Ty × Nat)) (m : Mode) :
    ∀ p ∈ ([(Ty.unit, fun v : Const => v ≠ .unit), (.int, fun v => v = .unit)] :
        List (Ty × (Const → Prop))),
      Falsified Step terminal (start (probe p.1 p.2)) .zero ∧
      ¬ ∃ x φ d, terminal x ∧
        Search Step m (start (probe p.1 p.2)) topPC ([], .zero) x φ d ∧
        Reachable (fun σ => Sorted inputs x σ ∧ φ σ) d.1 ∧ ¬ d.2.nu = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨probe_raw _ _ (.bool true) (by intro h; cases h),
      probe_rejected _ _ _ _ (by intro v h; cases h; exact fun ne => ne rfl)⟩
  · exact ⟨probe_raw _ _ .unit rfl, probe_rejected _ _ _ _ (by intro v h; cases h; simp)⟩

/-- A declared unit makes this continuation dead. The raw test still has a model.
The typed deadness theorem applies to an actual two-step suffix after generation. -/
theorem generated_dead :
    let e := probe .unit (fun _ => True)
    let r : RE World Event := .lit fun σ _ => σ (.input .unit 0) ≠ .unit
    let y : Program := ⟨[.unit], .unit⟩
    (∃ σ w, SeqLang (Accept ([] : Path World Event) σ) (r.lang σ) w) ∧
    ∃ t, terminal y ∧ Naive Step (start e) topPC .eps y (fun _ => True ∧ True) t ∧
      RE.Sat (fun σ => Sorted [(.unit, 0)] y σ ∧ (True ∧ True)) (t.meet r.neg) := by
  intro e r y
  let x : Program := ⟨[.unit], .bind 0 (.val (.first fun ρ => ρ.world (.fresh .unit 0)))
    (.assume fun _ => True)⟩
  have a : Scoped [(.unit, 0)] e r x topPC ([], r) := .skip .init (.letExp .genSym)
  have b : ScopedFrom [(.unit, 0)] x topPC ([], r) y (fun _ => True ∧ True) ([], r) :=
    .assume (.skip .init .letVal) .assume
  refine ⟨⟨fun _ => .bool true, [call 0], [], _, rfl, rfl, _, rfl, by simp⟩,
    Scoped.dead a b ⟨_, rfl⟩
      ⟨σ₀, [], ⟨⟨by simp [σ₀]; exact .unit, .unit, trivial⟩, trivial, trivial⟩, rfl⟩ ?_⟩
  rintro ⟨σ, _, sorted, _, _, _, _, _, _, _, ne⟩
  have h : HasSort (σ (.input .unit 0)) .unit := sorted.1 _ List.mem_cons_self
  change σ (.input .unit 0) ≠ .unit at ne
  generalize σ (.input .unit 0) = v at h ne
  cases h
  exact ne rfl

/-- Literal residual-program conclusion of Theorem 5.20, specialized to
an empty intermediate supply. The counterexample itself is closed. -/
@[expose] def residualClaim : Prop :=
  ∀ e₀ e post φ c y ψ d, Scoped [] e₀ post (start e) φ c →
    ScopedFrom [] (start e) φ c y ψ d → terminal y →
    Reachable (fun σ => Sorted [] y σ ∧ ψ σ) d.1 →
    (¬ ∃ σ w, Sorted [] (start e) σ ∧ φ σ ∧ SeqLang (Accept c.1 σ) (c.2.lang σ) w) →
    ∃ z χ t, terminal z ∧ Naive Step (start e) topPC .eps z χ t ∧
      RE.Sat (fun σ => Sorted [] z σ ∧ χ σ) (t.meet post.neg)

/-- Even in the scoped relation, restarting at unit discards the event. -/
theorem residual_fails : ¬ residualClaim := by
  intro claim
  have path : Scoped [] (.append .anyEvent) .eps (start .unit) topPC (one, .zero) := by
    refine ScopedFrom.append (q := one) (l := one) (v := one) .init .append ?_
      (fun σ _ => one_eps σ) (fun σ _ => self_conj one σ)
    intro σ _ w hw
    cases w with
    | nil => cases hw
    | cons e w => exact ⟨e, congrArg (List.cons e) hw.2, trivial⟩
  have v : terminal (start .unit) := ⟨_, rfl⟩
  have dead : ¬ ∃ σ w, Sorted [] (start .unit) σ ∧ topPC σ ∧
      SeqLang (Accept one σ) ((RE.zero : RE World Event).lang σ) w := by
    rintro ⟨_, _, _, _, _, _, _, _, impossible⟩
    exact impossible
  obtain ⟨_, _, _, _, run, σ, w, _, yes, no⟩ := claim _ _ _ _ _ _ _ _ path .init v
    ⟨σ₀, [call 0], ⟨⟨by simp, trivial⟩, trivial⟩, trivial, rfl⟩ dead
  rw [(from_terminal run v).2] at yes
  exact no yes

end Program

end Papers.derivative_guided_symbolic_execution
