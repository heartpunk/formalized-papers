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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Biabduction
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Language

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

open Core

/-! Appendix A.5. Heap framing in the UX direction. Pull the disjointness
premise backwards through the actual derivation. No address choice changes.
A deallocation still owns a negative cell in its output. -/

namespace Frame

variable {s t : State} {f k : Heap} {n i : Nat} {c : Cell}

/-- The union agrees with its left operand where that operand has a cell. -/
theorem owned (j : Join s.heap f k) (h : s.heap i = some c) : k i = some c := by
  rcases j i with a | b
  · rw [h] at a
    cases a.1
  · exact b.2.trans h

/-- Undo a write in the combined heap. This also undoes allocation at a
previously absent address when the chosen address is disjoint from the frame. -/
theorem undo (j : Join (setCell s i c).heap f k) :
    ∃ h, Join s.heap f h ∧ h i = s.heap i ∧ (setCell ⟨s.sto, h⟩ i c).heap = k := by
  have hi : (setCell s i c).heap i = some c := by simp [setCell]
  have hj : f i = none := by
    rcases j i with a | b
    · rw [hi] at a
      cases a.1
    · exact b.1
  refine ⟨fun r => if r = i then s.heap i else k r, ?_, by simp, ?_⟩
  · intro r
    by_cases he : r = i
    · subst r
      exact Or.inr ⟨hj, by simp⟩
    · simpa [setCell, he] using j r
  · funext r
    by_cases he : r = i
    · subst r
      simpa [setCell] using (owned j hi).symm
    · simp [setCell, he]

/-- A fixed block can be allocated at its original start address. Disjointness
from the final heap protects every cell in the block. -/
theorem alloc_back (ha : alloc s i n = some t) (j : Join t.heap f k) :
    ∃ h, Join s.heap f h ∧ alloc ⟨s.sto, h⟩ i n = some ⟨t.sto, k⟩ := by
  induction n generalizing t k with
  | zero =>
    simp only [alloc, Option.some.injEq] at ha
    subst t
    exact ⟨k, j, rfl⟩
  | succ m ih =>
    simp only [alloc, bind, Option.bind_eq_some_iff] at ha
    obtain ⟨u, prev, done⟩ := ha
    split at done
    · rename_i fresh
      cases Option.some.inj done
      obtain ⟨a, ja, ea, eq⟩ := undo j
      obtain ⟨h, jh, step⟩ := ih prev ja
      refine ⟨h, jh, ?_⟩
      rw [alloc, step]
      simp only [bind, Option.bind_some, ea, fresh]
      exact congrArg some (congrArg (State.mk u.sto) eq)
    · contradiction

variable {o : Outcome} {w : Val}

private theorem access_back (e : Expr) (tag : String)
    (next : State → Nat → Val → Outcome × State)
    (go : ∀ r v, s.heap r = some (.live v) → next s r v = (o, t) → Join t.heap f k →
      ∃ h, Join s.heap f h ∧ h r = s.heap r ∧ next ⟨s.sto, h⟩ r v = (o, ⟨t.sto, k⟩))
    (step : access s e tag (next s) = (o, t)) (done : o ≠ .miss) (j : Join t.heap f k) :
    ∃ h, Join s.heap f h ∧
      access ⟨s.sto, h⟩ e tag (next ⟨s.sto, h⟩) = (o, ⟨t.sto, k⟩) := by
  cases he : e.eval s.sto with
  | none =>
    simp only [access, he] at step
    cases step
    exact ⟨k, j, by simp only [access, he]; rfl⟩
  | some v =>
    cases v with
    | nat r =>
      cases hr : s.heap r with
      | none =>
        simp only [access, he, hr] at step
        cases step
        contradiction
      | some c =>
        cases c with
        | freed =>
          simp only [access, he, hr] at step
          cases step
          have a := owned (s := s) j hr
          exact ⟨k, j, by simp only [access, he, a]; rfl⟩
        | live v =>
          simp only [access, he, hr] at step
          obtain ⟨h, hj, hb, a⟩ := go r v hr step j
          exact ⟨h, hj, by simp only [access, he, hb, hr]; exact a⟩
    | _ =>
      simp only [access, he] at step
      cases step
      exact ⟨k, j, by simp only [access, he]; rfl⟩

/-- Every non-missing primitive execution replays under the final frame.
A missing-cell diagnostic is excluded because the frame could provide that cell. -/
theorem atom_back {a : Atom} (step : a.step .repaired s w = some (o, t))
    (done : o ≠ .miss) (j : Join t.heap f k) :
    ∃ h, Join s.heap f h ∧
      a.step .repaired ⟨s.sto, h⟩ w = some (o, ⟨t.sto, k⟩) := by
  cases a with
  | skip | sym =>
    cases step
    exact ⟨k, j, rfl⟩
  | assign x e | error e =>
    cases h : e.eval s.sto <;> simp only [Atom.step, h] at step <;> cases step <;>
      exact ⟨k, j, by simp only [Atom.step, h]; rfl⟩
  | nondet x =>
    cases w <;> cases step
    exact ⟨k, j, rfl⟩
  | assumeE e | assertE e =>
    cases h : e.eval s.sto with
    | none =>
      simp only [Atom.step, h] at step
      cases step
      exact ⟨k, j, by simp only [Atom.step, h]; rfl⟩
    | some v =>
      cases v with
      | bool b =>
        cases b <;> simp only [Atom.step, h] at step <;> cases step <;>
          exact ⟨k, j, by simp only [Atom.step, h] <;> rfl⟩
      | _ => simp [Atom.step, h] at step
  | new x m =>
    cases w with
    | nat r =>
      simp only [Atom.step, Option.map_eq_some_iff] at step
      obtain ⟨u, run, eq⟩ := step
      cases eq
      obtain ⟨h, hj, he⟩ := alloc_back run j
      exact ⟨h, hj, by simp only [Atom.step, he, Option.map_some]; rfl⟩
    | _ => cases step
  | lookup x e =>
    obtain ⟨h, hj, he⟩ := access_back e "MissingCell" (fun z _ v => (.ok, put z x v))
      (s := s) (by
        intro r v hr eq hj
        cases eq
        exact ⟨k, hj, (owned (s := s) hj hr).trans hr.symm, rfl⟩)
      (Option.some.inj step) done j
    exact ⟨h, hj, congrArg some he⟩
  | free e =>
    obtain ⟨h, hj, he⟩ := access_back e "MissingCell" (fun z r _ => (.ok, setCell z r .freed))
      (s := s) (by
        intro r v hr eq hj
        cases eq
        obtain ⟨b, jb, hb, eb⟩ := undo hj
        exact ⟨b, jb, hb, congrArg (fun l => (Outcome.ok, State.mk s.sto l)) eb⟩)
      (Option.some.inj step) done j
    exact ⟨h, hj, congrArg some he⟩
  | mutate e rhs =>
    let update : State → Nat → Val → Outcome × State := fun z r _ =>
      match rhs.eval z.sto with
      | none => fail z (evalError rhs)
      | some v => (.ok, setCell z r (.live v))
    obtain ⟨h, hj, he⟩ := access_back e "MissingCell" update (s := s) (by
      intro r v hr eq hj
      cases hh : rhs.eval s.sto with
      | none =>
        simp only [update, hh] at eq
        cases eq
        exact ⟨k, hj, (owned (s := s) hj hr).trans hr.symm, by simp only [update, hh]; rfl⟩
      | some val =>
        simp only [update, hh] at eq
        cases eq
        obtain ⟨b, jb, hb, eb⟩ := undo hj
        refine ⟨b, jb, hb, ?_⟩
        simp only [update, hh]
        exact congrArg (fun l => (Outcome.ok, State.mk s.sto l)) eb)
      (Option.some.inj step) done j
    exact ⟨h, hj, congrArg some he⟩

variable {γ : Core.Context} {a : Cmd} {x g : String} {args : List Expr} {d : Impl}

/-- Call setup depends on the caller's store. It passes the heap through unchanged. -/
theorem enter_back (step : enter γ g args s = .ok (d, t)) :
    t.heap = s.heap ∧ ∀ h, enter γ g args ⟨s.sto, h⟩ = .ok (d, ⟨t.sto, h⟩) := by
  cases h : γ g with
  | none => simp [enter, h] at step
  | some b =>
    by_cases he : b.params.length = args.length
    · cases hv : arguments s.sto args with
      | error e => simp [enter, h, he, hv, Except.map] at step
      | ok vs =>
        simp only [enter, h, he, ↓reduceIte, hv, Except.map] at step
        cases step
        exact ⟨rfl, fun z => by simp only [enter, h, he, ↓reduceIte, hv, Except.map]⟩
    · simp [enter, h, he] at step

/-- A diagnostic raised while setting up a call is independent of the heap. -/
theorem setup_error (step : enter γ g args s = .error w) (h : Heap) :
    enter γ g args ⟨s.sto, h⟩ = .error w := by
  cases ha : γ g with
  | none => simpa [enter, ha] using step
  | some b =>
    by_cases he : b.params.length = args.length
    · cases hv : arguments s.sto args <;> simp [enter, ha, he, hv, Except.map] at step ⊢
      exact step
    · simpa [enter, ha, he] using step

/-- Retaining the body heap even on language errors is essential for framing back
across calls. A missing outcome of the body would propagate to the caller. -/
theorem leave_back {r : Outcome} {z : State} (step : leave .repaired x d s o t = (r, z))
    (done : r ≠ .miss) :
    o ≠ .miss ∧ z.heap = t.heap ∧ ∀ h k,
      leave .repaired x d ⟨s.sto, h⟩ o ⟨t.sto, k⟩ = (r, ⟨z.sto, k⟩) := by
  cases o with
  | ok =>
    cases e : d.result.eval t.sto <;> simp only [leave, e] at step <;> cases step <;>
      exact ⟨by decide, rfl, fun _ _ => by simp only [leave, e] <;> rfl⟩
  | err | abort =>
    cases step
    exact ⟨by decide, rfl, fun _ _ => rfl⟩
  | miss =>
    cases step
    contradiction

/-- UX of Lemma A.1 for a heap-only frame, retaining the body heap on
errors. The result holds for arbitrary recursive implementation contexts. -/
theorem run_back (run : Run .repaired γ a s o t) (done : o ≠ .miss) (j : Join t.heap f k) :
    ∃ h, Join s.heap f h ∧ Run .repaired γ a ⟨s.sto, h⟩ o ⟨t.sto, k⟩ := by
  induction run generalizing k with
  | atom step =>
    obtain ⟨h, jh, hs⟩ := atom_back step done j
    exact ⟨h, jh, .atom hs⟩
  | next _ _ ih ik =>
    obtain ⟨m, jm, last⟩ := ik done j
    obtain ⟨h, jh, first⟩ := ih (by decide) jm
    exact ⟨h, jh, .next first last⟩
  | stop ne _ ih =>
    obtain ⟨h, jh, step⟩ := ih done j
    exact ⟨h, jh, .stop ne step⟩
  | branch ok _ ih =>
    obtain ⟨h, jh, step⟩ := ih done j
    exact ⟨h, jh, .branch ok step⟩
  | badTest bad => exact ⟨k, j, .badTest bad⟩
  | badCall bad => exact ⟨k, j, .badCall (setup_error bad k)⟩
  | call into _ out ih =>
    obtain ⟨e, setup⟩ := enter_back into
    obtain ⟨hn, a, ret⟩ := leave_back out done
    rw [a] at j
    obtain ⟨h, jh, body⟩ := ih hn j
    rw [e] at jh
    exact ⟨h, jh, .call (setup h) body (ret h k)⟩

end Frame

/-- Heap-only success framing lifts through the command tree of §7, even
when leaves contain ghost commands erased before concrete execution. -/
theorem frame_of_erase {α : Type} (erase : α → Core.Cmd) (γ : Core.Context) :
    ConcreteFrame (fun c => Core.Run .repaired γ (erase c)) := by
  intro a s t f k steps j
  generalize hx : Outcome.ok = o at steps
  induction steps generalizing k with
  | base step =>
    cases hx
    obtain ⟨h, jh, hs⟩ := Frame.run_back step (by decide) j
    exact ⟨h, jh, .base hs⟩
  | next _ _ ih ik =>
    obtain ⟨m, jm, last⟩ := ik k j hx
    obtain ⟨h, jh, first⟩ := ih m jm rfl
    exact ⟨h, jh, .next first last⟩
  | stop _ ne _ => exact False.elim (ne hx.symm)

/-- Concrete instance of the frame hypothesis used in semantic bi-abduction. -/
theorem concrete_frame (γ : Core.Context) : ConcreteFrame (Core.Run .repaired γ) :=
  frame_of_erase id γ

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
