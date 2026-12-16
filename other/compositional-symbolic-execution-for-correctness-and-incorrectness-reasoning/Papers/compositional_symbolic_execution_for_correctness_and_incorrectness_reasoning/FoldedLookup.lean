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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Discrepancies
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Lookup

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

open CSE

/-- The extension that leaves predicates untouched and branches only on the explicit
heap. No automatic unfolding and no additional abort rule are inserted. -/
@[expose] def LookupOX (d : Preds) (r : Res) (S : SState) (x : String) (e : Expr) : Prop :=
  ∀ ε s o t, (extendState S r).holds d ε s →
    Run .printed noFunctions (.atom (.lookup x e)) s o t →
    ∃ T δ, Lookup S x e o T ∧ Extends ε δ ∧ (extendState T r).holds d δ t

/-- The reverse simulation for the same extension. No folds occur in this fragment. -/
@[expose] def LookupUX (d : Preds) (r : Res) (S : SState) (x : String) (e : Expr) : Prop :=
  ∀ T o ε t, Lookup S x e o T → (extendState T r).holds d ε t →
    ∃ s, (extendState S r).holds d ε s ∧
      Run .printed noFunctions (.atom (.lookup x e)) s o t

/-- The predicate p() has the exact body 0 ↦ null. -/
@[expose] def ownsZero : Preds :=
  fun _ _ _ h => h = single 0 (.live .null)

/-- The concrete heap corresponding to the predicate body. -/
@[expose] def owned : State := ⟨emptyState.sto, single 0 (.live .null)⟩

/-- An instance of p(), with no other resources. -/
@[expose] def folded : Res := [fun _ => some (.pred "p" [] [])]

/-- No explicit cells. -/
@[expose] def hidden : SState := ⟨fun _ => none, [], fun _ => True⟩

/-- A lookup at the address owned by p(). -/
@[expose] def address : Expr := .lit (.nat 0)

/-- One may use an exact predicate, a satisfiable state and a constant natural address. -/
theorem hidden_valid :
    Exact (ownsZero "p" [] []) ∧ (extendState hidden folded).wf ∧
      (extendState hidden folded).holds ownsZero [] owned := by
  refine ⟨fun ha hb => Eq.trans ha (Eq.symm hb), ⟨⟨[], trivial⟩, ?_⟩, trivial, rfl, ?_⟩
  · intro ε _
    refine ⟨⟨_, rfl⟩, empty, ?_⟩
    change models opaquePreds ε [fun _ => some (.pred "p" [] [])] empty
    rw [models_one]
    rfl
  · change models ownsZero [] [fun _ => some (.pred "p" [] [])] owned.heap
    rw [models_one]
    rfl

/-- Under every valuation the missing branch is feasible for the explicit heap. -/
theorem hidden_miss :
    Lookup hidden "x" address .miss (ReadCase.absent.post hidden "x" address) := by
  exact ⟨.absent, trivial, rfl, rfl, [], trivial, 0, rfl, fun _ _ h => by contradiction⟩

/-- A successful lookup would require a visible binding. -/
theorem no_hit {T : SState} : ¬ Lookup hidden "x" address .ok T := by
  rintro ⟨b, ha, ho, _⟩
  cases b with
  | hit a v => exact List.not_mem_nil ha
  | _ => contradiction

/-- Theorem 3 on this interpretation of the omitted extension of Fig. 3 fails in
both directions. Remark 12's barrier matters when clients reach inside a predicate. -/
theorem theorem3_hidden :
    ¬ LookupOX ownsZero folded hidden "x" address ∧
    ¬ LookupUX ownsZero folded hidden "x" address := by
  constructor
  · intro h
    have hr : Run .printed noFunctions (.atom (.lookup "x" address)) owned .ok
        (put owned "x" .null) := .atom (w := .null) rfl
    obtain ⟨_, _, ht, _⟩ := h _ _ _ _ hidden_valid.2.2 hr
    exact no_hit ht
  · intro h
    let T := ReadCase.absent.post hidden "x" address
    let t : State := ⟨storeAt T.sto [], owned.heap⟩
    have mh : (extendState T folded).holds ownsZero [] t :=
      ⟨⟨trivial, 0, rfl, fun _ _ hin => by contradiction⟩, rfl, hidden_valid.2.2.2.2⟩
    obtain ⟨s, hs, hr⟩ := h T .miss [] t hidden_miss mh
    have he : s = owned := by
      obtain ⟨u, k⟩ := s
      obtain ⟨_, hv, hk⟩ := hs
      change some emptyState.sto = some u at hv
      change models ownsZero [] [fun _ => some (.pred "p" [] [])] k at hk
      rw [models_one] at hk
      cases hv
      exact congrArg (State.mk emptyState.sto) hk
    subst s
    cases hr with
    | atom step =>
      change some (Outcome.ok, put owned "x" .null) = some (.miss, t) at step
      cases step

/-- A local form of the interface barrier in Remark 12. Only actual address reads must
agree with the visible heap. The folded predicates may own arbitrary other addresses. -/
@[expose] def Exposed (d : Preds) (r : Res) (S : SState) (e : Expr) : Prop :=
  ∀ ε h, S.pc ε → models d ε (S.heap.map heapChunk ++ r) h →
    ∃ v, heapAt S.heap ε v ∧ ∀ n, compile S.sto e ε = some (.nat n) → v n = h n

variable {S : SState} {e : Expr} {d : Preds} {r : Res} {x : String}
  {ε : Env} {h : Heap} {b : ReadCase}

/-- This condition follows from disjointness of the requested address and the other
footprint, including the negative cells of the folded predicates. -/
theorem exposed_of_disjoint (barrier : ∀ ε v f h n, S.pc ε →
    models d ε (S.heap.map heapChunk) v → models d ε r f → Join v f h →
    compile S.sto e ε = some (.nat n) → f n = none) : Exposed d r S e := by
  intro ε h hp hm
  rw [models_append] at hm
  obtain ⟨v, f, j, hv, hf⟩ := hm
  have same : models d ε (S.heap.map heapChunk) = models opaquePreds ε (S.heap.map heapChunk) := by
    have he : ∀ z, meaning d (heapChunk z ε) = meaning opaquePreds (heapChunk z ε) := by
      rintro ⟨a, w⟩
      cases ha : a ε with
      | none => simp [heapChunk, ha, meaning]
      | some u =>
        cases u with
        | nat n => cases hw : cellAt ε w <;> simp [heapChunk, ha, hw, meaning, Piece.mean]
        | _ => simp [heapChunk, ha, meaning]
    generalize S.heap = H
    induction H with
    | nil => rfl
    | cons z H ih =>
      change star (meaning d (heapChunk z ε)) (models d ε (H.map heapChunk)) =
        star (meaning opaquePreds (heapChunk z ε)) (models opaquePreds ε (H.map heapChunk))
      rw [he, ih]
  refine ⟨v, by rw [heapAt, ← same]; exact hv, fun n hn => ?_⟩
  rcases j n with ⟨hz, hj⟩ | ⟨_, hj⟩
  · exact hz.trans (hj.trans (barrier ε v f h n hp hv hf j hn)).symm
  · exact hj.symm

/-- Agreement at the evaluated address transports the lookup proof to the complete heap. -/
theorem visible_replay {v : Heap} (ha : b.available S.heap)
    (hg : b.guard S.heap (compile S.sto e) ε) (hv : heapAt S.heap ε v)
    (agree : ∀ n, compile S.sto e ε = some (.nat n) → v n = h n) :
    Run .printed noFunctions (.atom (.lookup x e)) ⟨storeAt S.sto ε, h⟩ b.outcome
      ⟨storeAt (b.post S x e).sto ε, h⟩ := by
  have he := lookup_replay (x := x) ha hg hv
  let swap : Outcome × State → Outcome × State := fun t => (t.1, ⟨t.2.sto, h⟩)
  apply Run.atom (w := .null)
  apply congrArg some
  refine Eq.trans ?_ (congrArg swap he)
  change access ⟨storeAt S.sto ε, h⟩ e "MissingCell" _ = swap _
  unfold access
  simp only [compile_correct] at agree
  cases u : e.eval (storeAt S.sto ε) with
  | none => rfl
  | some a =>
    cases a with
    | nat n =>
      dsimp only
      rw [agree n u]
      cases h n with
      | none => rfl
      | some c => cases c <;> rfl
    | _ => rfl

/-- Both simulations for the lifted lookup rules, provided the address is exposed. -/
theorem theorem3_exposed (barrier : Exposed d r S e) :
    LookupOX d r S x e ∧ LookupUX d r S x e := by
  constructor
  · rintro ε ⟨u, h⟩ o t ⟨hp, hs, hh⟩ hr
    obtain ⟨v, hv, agree⟩ := barrier ε h hp hh
    obtain ⟨b, ha, hg⟩ := lookup_cover (S := S) (compile S.sto e) hv
    change some (storeAt S.sto ε) = some u at hs
    cases hs
    have he := visible_replay (x := x) ha hg hv agree
    cases hr with
    | atom step =>
      cases he with
      | atom witness =>
        have eq := Option.some.inj (witness.symm.trans step)
        cases eq
        exact ⟨_, ε, ⟨b, ha, rfl, rfl, ε, hp, hg⟩, .refl _, ⟨hp, hg⟩, rfl, hh⟩
  · rintro T o ε ⟨u, h⟩ ⟨b, ha, rfl, rfl, _⟩ ⟨⟨hp, hg⟩, hs, hh⟩
    obtain ⟨v, hv, agree⟩ := barrier ε h hp hh
    change some (storeAt (b.post S x e).sto ε) = some u at hs
    cases hs
    exact ⟨⟨storeAt S.sto ε, h⟩, ⟨hp, rfl, hh⟩, visible_replay (x := x) ha hg hv agree⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
