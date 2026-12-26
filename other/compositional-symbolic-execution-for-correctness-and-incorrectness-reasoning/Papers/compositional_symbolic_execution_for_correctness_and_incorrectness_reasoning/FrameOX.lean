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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Frame

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Frame

open Core

variable {s t : State} {h f : Heap} {n i : Nat} {c : Cell}

/-- Either a replay without the frame misses, or both store and outcome
are preserved with exactly the same disjoint frame (Lemma A.1). -/
@[expose] def projects (f : Heap) (small large : Outcome × State) : Prop :=
  small.1 = .miss ∨
    small.1 = large.1 ∧ small.2.sto = large.2.sto ∧ Join small.2.heap f large.2.heap

private theorem write (j : Join h f s.heap) (free : f i = none) :
    Join (setCell ⟨s.sto, h⟩ i c).heap f (setCell s i c).heap := by
  intro x
  by_cases e : x = i
  · subst x
    exact .inr ⟨free, by simp [setCell]⟩
  · simpa [setCell, e] using j x

/-- The same block is available after removing a disjoint frame. -/
theorem alloc_small (j : Join h f s.heap) (run : alloc s i n = some t) :
    ∃ b, alloc ⟨s.sto, h⟩ i n = some ⟨t.sto, b⟩ ∧ Join b f t.heap := by
  induction n generalizing t with
  | zero => cases run; exact ⟨h, rfl, j⟩
  | succ n ih =>
    simp only [alloc, bind, Option.bind_eq_some_iff] at run
    obtain ⟨u, prev, done⟩ := run
    split at done
    · rename_i fresh
      cases Option.some.inj done
      obtain ⟨b, hb, jb⟩ := ih prev
      have eq : b (i + n) = none ∧ f (i + n) = none := by
        rcases jb (i + n) with ⟨x, y⟩ | ⟨x, y⟩
        · exact ⟨x, y.symm.trans fresh⟩
        · exact ⟨y.symm.trans fresh, x⟩
      refine ⟨_, ?_, write (s := u) jb eq.2⟩
      rw [alloc, hb]
      simp only [bind, Option.bind_some, eq.1]
      rfl
    · contradiction

private theorem access_small (j : Join h f s.heap) (e : Expr) (tag : String)
    (next : State → Nat → Val → Outcome × State)
    (go : ∀ r v, f r = none → projects f (next ⟨s.sto, h⟩ r v) (next s r v)) :
    projects f (access ⟨s.sto, h⟩ e tag (next ⟨s.sto, h⟩)) (access s e tag (next s)) := by
  cases he : e.eval s.sto with
  | none => simp only [access, he]; exact .inr ⟨rfl, rfl, j⟩
  | some v =>
    cases v with
    | nat r =>
      cases hr : h r with
      | none => simp only [access, he, hr]; exact .inl rfl
      | some cell =>
        have large := owned (s := ⟨s.sto, h⟩) j hr
        have free : f r = none := by
          rcases j r with ⟨eq, _⟩ | ⟨eq, _⟩
          · rw [eq] at hr; contradiction
          · exact eq
        cases cell with
        | freed => simp only [access, he, hr, large]; exact .inr ⟨rfl, rfl, j⟩
        | live v => simp only [access, he, hr, large]; exact go r v free
    | _ => simp only [access, he]; exact .inr ⟨rfl, rfl, j⟩

variable {o : Outcome} {w : Val}

/-- Project a primitive derivation, including nondeterministic and allocation choices. -/
theorem atom_small {a : Atom} (j : Join h f s.heap)
    (step : a.step .repaired s w = some (o, t)) :
    ∃ z, a.step .repaired ⟨s.sto, h⟩ w = some z ∧ projects f z (o, t) := by
  cases a with
  | skip | sym =>
    cases step
    exact ⟨_, rfl, .inr ⟨rfl, rfl, j⟩⟩
  | assign x e | error e =>
    cases he : e.eval s.sto <;> simp only [Atom.step, he] at step ⊢ <;> cases step <;>
      exact ⟨_, rfl, .inr ⟨rfl, rfl, j⟩⟩
  | nondet x =>
    cases w <;> cases step
    exact ⟨_, rfl, .inr ⟨rfl, rfl, j⟩⟩
  | assumeE e | assertE e =>
    cases he : e.eval s.sto with
    | none =>
      simp only [Atom.step, he] at step ⊢
      cases step
      exact ⟨_, rfl, .inr ⟨rfl, rfl, j⟩⟩
    | some v =>
      cases v with
      | bool b =>
        cases b <;> simp only [Atom.step, he] at step ⊢ <;> cases step <;>
          exact ⟨_, rfl, .inr ⟨rfl, rfl, j⟩⟩
      | _ => simp [Atom.step, he] at step
  | new x n =>
    cases w with
    | nat r =>
      obtain ⟨u, prev, eq⟩ := Option.map_eq_some_iff.mp step
      cases eq
      obtain ⟨b, hb, jb⟩ := alloc_small j prev
      simp only [Atom.step, hb, Option.map_some]
      exact ⟨_, rfl, .inr ⟨rfl, rfl, jb⟩⟩
    | _ => cases step
  | lookup x e =>
    rw [← Option.some.inj step]
    exact ⟨_, rfl, access_small j e "MissingCell" (fun z _ v => (.ok, put z x v))
      (fun _ _ _ => .inr ⟨rfl, rfl, j⟩)⟩
  | free e =>
    rw [← Option.some.inj step]
    exact ⟨_, rfl, access_small j e "MissingCell" (fun z r _ => (.ok, setCell z r .freed))
      (fun _ _ hf => .inr ⟨rfl, rfl, write (s := s) j hf⟩)⟩
  | mutate e rhs =>
    rw [← Option.some.inj step]
    refine ⟨_, rfl, access_small j e "MissingCell" (fun z r _ =>
      match rhs.eval z.sto with
      | none => fail z (evalError rhs)
      | some v => (.ok, setCell z r (.live v))) ?_⟩
    intro r v hf
    cases rhs.eval s.sto with
    | none => exact .inr ⟨rfl, rfl, j⟩
    | some => exact .inr ⟨rfl, rfl, write (s := s) j hf⟩

/-- OX of Lemma A.1 in the repaired semantics. Any use of a frame-only
cell would yield a missing execution on the smaller input. -/
theorem run_small {γ : Core.Context} {a : Cmd}
    (run : Run .repaired γ a s o t) (j : Join h f s.heap) :
    (∃ u, Run .repaired γ a ⟨s.sto, h⟩ .miss u) ∨
      ∃ k, Run .repaired γ a ⟨s.sto, h⟩ o ⟨t.sto, k⟩ ∧ Join k f t.heap := by
  induction run generalizing h with
  | atom step =>
    obtain ⟨⟨o', u⟩, hu, either⟩ := atom_small j step
    rcases either with hm | ⟨ho, he, hj⟩
    · change o' = .miss at hm
      subst o'
      exact .inl ⟨_, .atom hu⟩
    · dsimp only at ho he hj
      subst o'
      exact .inr ⟨u.heap, he ▸ Run.atom hu, hj⟩
  | next _ _ ih ik =>
    rcases ih j with ⟨_, miss⟩ | ⟨_, step, split⟩
    · exact .inl ⟨_, .stop (by decide) miss⟩
    rcases ik split with ⟨_, miss⟩ | ⟨_, last, join⟩
    · exact .inl ⟨_, .next step miss⟩
    exact .inr ⟨_, .next step last, join⟩
  | stop ne _ ih =>
    rcases ih j with ⟨_, miss⟩ | ⟨_, step, split⟩
    · exact .inl ⟨_, .stop (by decide) miss⟩
    exact .inr ⟨_, .stop ne step, split⟩
  | branch test _ ih =>
    rcases ih j with ⟨_, miss⟩ | ⟨_, step, split⟩
    · exact .inl ⟨_, .branch test miss⟩
    exact .inr ⟨_, .branch test step, split⟩
  | badTest test => exact .inr ⟨_, .badTest test, j⟩
  | badCall err => exact .inr ⟨_, .badCall (setup_error err h), j⟩
  | @call x g args s t u z o r d enter _ leaveEq ih =>
    obtain ⟨same, setup⟩ := enter_back enter
    rcases ih (same.symm ▸ j) with ⟨_, miss⟩ | ⟨k, step, split⟩
    · left
      exact ⟨_, .call (setup h) miss rfl⟩
    by_cases hm : r = .miss
    · subst r
      cases o with
      | ok => cases e : d.result.eval u.sto <;> simp [leave, e, fail] at leaveEq
      | err | abort => cases leaveEq
      | miss => exact .inl ⟨_, .call (setup h) step rfl⟩
    obtain ⟨_, heap, back⟩ := leave_back leaveEq hm
    exact .inr ⟨k, .call (setup h) step (back h k), heap.symm ▸ split⟩

end Frame
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
