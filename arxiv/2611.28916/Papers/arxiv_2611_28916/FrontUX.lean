module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner.
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”.
https://arxiv.org/abs/2611.28916v1 (21 November 2026).
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean translation is provided without warranties or author endorsement.
See README.md for attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.arxiv_2611_28916.FrontVerify

public section

namespace Papers.arxiv_2611_28916.Front.UX

/-! ## Under-approximate replay (§1.3)

The existing OX execution can report an abort or a concealed miss. Here we
generate the non-aborting UX paths directly. Primitive paths use visible images,
ghost paths consume in the reverse direction, and calls consult a separate
context of UX-valid internal specifications. Paths denote whole states.
-/

variable {W S : Type}

/-- Production after reverse consumption (cf. ConsumeProduceInterface.v:118–138). -/
@[expose] def changeResource (d : Resources S) (p a b : Path W S) : Path W S :=
  produce d (uxFrame d p a) b

/-- Ghost derivations that survive UX analysis. A failed check, invalid test,
or explicit failure has no surviving successor. -/
inductive GhostStep (d : Resources S) (Λ : Lemmas W S) :
    Ghost W S → Path W S → Path W S → Prop where
  | skip {p} : GhostStep d Λ .skip p p
  | seq {a b p u v} : GhostStep d Λ a p u → GhostStep d Λ b u v →
      GhostStep d Λ (.seq a b) p v
  | branch {a b p t u} (v : Bool) :
      GhostStep d Λ (if v then a else b) (restrict p t (some v)) u →
      GhostStep d Λ (.branch t a b) p u
  | use {e args p} : Λ e → e.claim.dir ≠ .forward →
      GhostStep d Λ (.use e args) p (fun θ s => e.claim.bound (args θ) ∧
        changeResource d p (inst e.claim.lhs args) (inst e.claim.rhs args) θ s)
  | fold {a b eq p} : GhostStep d Λ (.fold a b eq) p (changeResource d p a b)
  | unfold {a b eq p} : GhostStep d Λ (.unfold a b eq) p (changeResource d p b a)
  | check {g p u} : Check g p u → GhostStep d Λ (.check g) p u

variable {γ : Impl W S} {d : Resources S} {Λ : Lemmas W S} {Γ : Specs W S}
  {p u : Path W S} {θ : W} {t : S} {k : Outcome} {c : Cmd W S}

/-- Every successful ghost operation is a concrete no-op, including lemma
application in its backward or bidirectional form. -/
theorem ghost {a : Ghost W S} (valid : ValidLemmas Λ) (run : GhostStep d Λ a p u) :
    Entails u p := by
  induction run with
  | skip => exact fun _ _ h => h
  | seq _ _ left right => exact fun ρ s h => left ρ s (right ρ s h)
  | branch _ _ ih => exact fun ρ s h => (ih ρ s h).1
  | @use e args p member dir =>
    intro ρ s h
    exact apply_ux (args := args) (valid e member).2 dir h.1 h.2
  | @fold a b eq p =>
    rintro ρ s ⟨x, f, j, hb, frame⟩
    exact frame x s j ((eq ρ x).mpr hb)
  | @unfold a b eq p =>
    rintro ρ s ⟨x, f, j, ha, frame⟩
    exact frame x s j ((eq ρ x).mp ha)
  | check step => exact fun _ _ h => guard_ux step h

/-- Internal UX contracts, with the Appendix A.1 quantifier order.
Membership requires a real implementation and a backwards quadruple. -/
@[expose] def Valid (γ : Impl W S) (Γ : Specs W S) : Prop :=
  ∀ f, Γ f → ∃ body, γ f.name = some body ∧ ISL γ f.pre body f.post

/-- The residual caller at fixed arguments and exit must accept *every*
entry represented by the consumed precondition. The UX quadruple can choose
any such entry. No implementation or concrete run occurs in this definition. -/
@[expose] def summary (p : Path W S) (f : Site W S) (k : Outcome) : Path W S :=
  fun θ t => ∃ ρ q, f.spec.post k ρ q ∧
    ∀ b, f.spec.pre ρ b → ∃ s, p θ s ∧ f.args θ s = ρ ∧
      f.enter s = b ∧ f.leave s k q = t

/-- Surviving UX derivations on the same primitive, ghost, sequence, branch
and call syntax as the OX engine. Misses require a concrete primitive transition.
A call selects a UX specification and hides all unobserved callee bindings. -/
inductive Step (d : Resources S) (Γ : Specs W S) (Λ : Lemmas W S) :
    Cmd W S → Path W S → Outcome → Path W S → Prop where
  | prim {a p k} : k ≠ .abort → Step d Γ Λ (.prim a) p k (image a p k)
  | ghost {p g u} : GhostStep d Λ g p u → Step d Γ Λ (.ghost g) p .ok u
  | seq {a b p u k v} : Step d Γ Λ a p .ok u → Step d Γ Λ b u k v →
      Step d Γ Λ (.seq a b) p k v
  | stop {a b p u k} : Step d Γ Λ a p k u → k ≠ .ok → Step d Γ Λ (.seq a b) p k u
  | branch {a b test p k u} (v : Bool) :
      Step d Γ Λ (if v then a else b) (branchPath p test v) k u →
      Step d Γ Λ (.branch test a b) p k u
  | call {f p k} : Γ f.spec → (k = .ok ∨ k = .err) →
      Step d Γ Λ (.call f) p k (summary p f k)

/-- CompositionalSymbolicExecutionUX.v:397–414 at the denotational Front
interface. One valuation witnesses both endpoints. No fixed call depth is used. -/
theorem sound (specs : Valid γ Γ) (lemmas : ValidLemmas Λ)
    (step : Step d Γ Λ c p k u) (out : u θ t) : ∃ s, p θ s ∧ Run γ none s c k t := by
  induction step generalizing t with
  | prim =>
    obtain ⟨s, input, _, r⟩ := out
    exact ⟨s, input, .prim r⟩
  | ghost r => exact ⟨_, ghost lemmas r θ t out, .ghost⟩
  | seq _ _ left right =>
    obtain ⟨mid, m, last⟩ := right out
    obtain ⟨s, input, first⟩ := left m
    exact ⟨s, input, .seq first last⟩
  | stop _ bad ih =>
    obtain ⟨s, input, first⟩ := ih out
    exact ⟨s, input, .stop first bad⟩
  | @branch a b test p k u v _ ih =>
    obtain ⟨s, ⟨input, testEq⟩, body⟩ := ih out
    exact ⟨s, input, .branch (by rw [testEq]; exact body)⟩
  | @call f p k member kind =>
    obtain ⟨ρ, q, post, frame⟩ := out
    obtain ⟨body, found, valid⟩ := specs f.spec member
    obtain ⟨b, pre, r⟩ := valid ρ k q kind post
    obtain ⟨s, input, _, entry, exit⟩ := frame b pre
    rw [← entry] at r
    exact ⟨s, input, exit ▸ Run.call (f := f) .plain found r⟩

/-- A body can establish a UX contract by covering its claimed post-states
with symbolic paths. Existence is required only for claimed models. -/
theorem certify {f : Spec W S} (specs : Valid γ Γ) (lemmas : ValidLemmas Λ)
    (covered : ∀ ρ o b, (o = .ok ∨ o = .err) → f.post o ρ b →
      ∃ v, Step d Γ Λ c f.pre o v ∧ v ρ b) : ISL γ f.pre c f.post := by
  intro ρ o b kind post
  obtain ⟨v, step, out⟩ := covered ρ o b kind post
  exact sound specs lemmas step out

namespace Boundary

/-- Identity on a Boolean cell. The contract permits both entry values and
exactly the two possible success results, without relating them explicitly. -/
@[expose] def site : Site Unit Bool where
  spec := ⟨"same", fun _ _ => True, fun k _ _ => k = .ok, false, false⟩
  args _ _ := ()
  enter x := x
  leave _ _ y := y

/-- The only function executes skip, preserving the Boolean cell. -/
@[expose] def impl : Impl Unit Bool :=
  fun x => if x = "same" then some (.ghost .skip) else none

/-- The caller restricts the input more tightly than the contract. -/
@[expose] def input : Path Unit Bool := fun _ b => b = true

/-- Even a contract valid in both directions cannot turn an arbitrary OX
summary into a UX result. The input fixes true, while the OX summary also
admits false. Reverse consumption rejects the pairing. -/
theorem crossed :
    SL impl none site.spec.pre (.ghost .skip) site.spec.post ∧
    ISL impl site.spec.pre (.ghost .skip) site.spec.post ∧
    summarize input site .ok () false ∧
    ¬ summary input site .ok () false ∧
    ¬ ∃ s, input () s ∧ Run impl none s (.call site) .ok false := by
  refine ⟨?_, ?_, ⟨true, false, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro _ _ _ _ _ r
    cases r
    exact ⟨by decide, rfl⟩
  · intro _ _ b _ h
    change _ = Outcome.ok at h
    subst_vars
    exact ⟨b, trivial, .ghost⟩
  · rintro ⟨ρ, q, _, frame⟩
    obtain ⟨s, hs, _, e, _⟩ := frame false trivial
    exact Bool.noConfusion (show true = false from hs.symm.trans e)
  · rintro ⟨s, hs, run⟩
    change s = true at hs
    subst s
    generalize e : false = b at run
    cases run with
    | call _ found body =>
      change some (Cmd.ghost Ghost.skip : Cmd Unit Bool) = _ at found
      cases found
      cases body
      cases e

end Boundary
end Papers.arxiv_2611_28916.Front.UX
