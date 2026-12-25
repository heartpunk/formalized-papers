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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Calls

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

/-- Sequence trees. The labels stand for *all* non-sequence commands, including
conditionals and annotated calls. Only sequencing is inspected by §7. -/
inductive Tree (α : Type) where
  | leaf (cmd : α)
  | seq (first second : Tree α)

/-- The UX transition of a non-sequence command. -/
abbrev Action (α : Type) := α → Sym → Outcome → Sym → Prop

/-- The partial repair function of §7 receives the faulty symbolic state. -/
abbrev Repair := Sym → Option (Res × PC)

/-- Free symbolic names of a state and of the ins or addresses of a resource.
This syntactic information is supplied separately from denotations. -/
structure Names where
  /-- Symbolic variables used in a state. -/
  state : Sym → List Nat
  /-- Variables used by explicit addresses and predicate ins. -/
  domain : Res → List Nat

/-- The side condition of Biab-Seq. A later anti-frame's addresses and predicate ins
cannot use variables first introduced by the earlier command. -/
@[expose] def Names.apart (v : Names) (s t : Sym) (b : Res) : Prop :=
  ∀ x ∈ v.domain b, x ∈ v.state t → x ∈ v.state s

/-- An empty later anti-frame has no addresses or predicate inputs. -/
theorem Names.apart_empty {v : Names} (h : v.domain [] = []) (s t : Sym) :
    v.apart s t [] := by
  intro x hx
  rw [h] at hx
  cases hx

/-- The trivial constraint in the conclusion of Theorem 7. -/
@[expose] def top : PC := fun _ => True

/-- Add a recorded anti-frame to a state. -/
@[expose] def frame (s : Sym) (r : Res) : Sym := s.add r top

/-- The UX semantics of the same sequence tree. -/
inductive UX {α : Type} (act : Action α) : Tree α → Sym → Outcome → Sym → Prop where
  | base {c s o t} (run : act c s o t) : UX act (.leaf c) s o t
  | next {c d s t u o} (first : UX act c s .ok t) (rest : UX act d t o u) :
      UX act (.seq c d) s o u
  | stop {c d s o t} (first : UX act c s o t) (h : o ≠ .ok) : UX act (.seq c d) s o t

/-- The four bi-abductive inference rules of §7. A retry is on the original state
with the fix added. Only the spatial part of the fix is in the anti-frame. -/
inductive Biab {α : Type} (act : Action α) (fix : Repair) (names : Names) :
    Tree α → Sym → Outcome → Sym → Res → Prop where
  | base {c s o t} (run : act c s o t) (done : final o) :
      Biab act fix names (.leaf c) s o t []
  | retry {c s t o bad k a b p}
      (run : act c s bad k) (err : bad = .miss ∨ bad = .abort)
      (repair : fix k = some (a, p))
      (again : Biab act fix names (.leaf c) (s.add a p) o t b) :
      Biab act fix names (.leaf c) s o t (a ++ b)
  | stop {c d s t o a} (first : Biab act fix names c s o t a) (h : o ≠ .ok) :
      Biab act fix names (.seq c d) s o t a
  | next {c d s t u o a b} (first : Biab act fix names c s .ok t a)
      (rest : Biab act fix names d t o u b) (apart : names.apart s t b) :
      Biab act fix names (.seq c d) s o u (a ++ b)

variable {α : Type} {act : Action α} {fix : Repair} {names : Names}
  {c : Tree α} {s t : Sym} {o : Outcome} {a b : Res} {p : PC}

/-- Missing and abort may occur internally, never as results. -/
theorem Biab.terminal (run : Biab act fix names c s o t a) : final o := by
  induction run with
  | base _ done => exact done
  | retry _ _ _ _ ih | stop _ _ ih | next _ _ _ _ ih => exact ih

/-- Framing by the empty anti-frame preserves a well-formed symbolic state. -/
theorem frame_nil (w : s.wf) : frame s [] = s := by
  have pc : (frame s []).pc = s.pc := by
    funext e
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h, trivial, by
      rw [List.append_nil]
      exact (w.2 _ h).2⟩⟩
  change Snapshot.mk s.sto (s.res ++ []) (frame s []).pc = _
  rw [pc, List.append_nil]

/-- Reassociation is extensional on path conditions, using explicit-heap disjointness. -/
theorem frame_assoc (s : Sym) (a b : Res) :
    frame (frame s a) b = frame s (a ++ b) := by
  have pc : (frame (frame s a) b).pc = (frame s (a ++ b)).pc := by
    funext e
    apply propext
    simp only [frame, Sym.add, top, true_and, ← List.append_assoc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, (wfc_split (List.Perm.refl _) h.2).1⟩, h.2⟩⟩
  change Snapshot.mk s.sto ((s.res ++ a) ++ b) (frame (frame s a) b).pc = _
  rw [pc, List.append_assoc]
  rfl

/-- The symbolic frame principle used at the sequence step of the extended proof.
This is a property of the UX transition system, with no mention of bi-abduction. -/
@[expose] def Framing (act : Action α) (names : Names) : Prop :=
  ∀ c s t a b, UX act c (frame s a) .ok t → names.apart s t b →
    UX act c (frame (frame s a) b) .ok (frame t b)

/-- A sufficient condition for replay from the anti-frame alone. Adding the fix's
pure constraint has no further effect, as with the explicit true fix on page 21. -/
@[expose] def Neutral (act : Action α) (fix : Repair) : Prop :=
  ∀ c s o k a p, act c s o k → (o = .miss ∨ o = .abort) → fix k = some (a, p) →
    s.add a p = frame s a

/-- The retry input survives erasure exactly when the framed path entails the fix.
This characterizes input equality, not necessity for every individual command. -/
theorem erase_iff (s : Sym) (a : Res) (p : PC) :
    s.add a p = frame s a ↔ ∀ e, (frame s a).pc e → p e := by
  constructor
  · intro eq e h
    rw [← eq] at h
    exact h.2.1
  · intro h
    have pc : (s.add a p).pc = (frame s a).pc := by
      funext e
      apply propext
      exact ⟨fun t => ⟨t.1, trivial, t.2.2⟩, fun t => ⟨t.1, h e t, t.2.2⟩⟩
    exact congrArg (fun q => (⟨s.sto, s.res ++ a, q⟩ : Sym)) pc

/-- Theorem 7 with the replay requirements isolated. In particular the frame step
uses a UX lemma, not an induction hypothesis for a different bi-abductive run. -/
theorem theorem7 (wf : ∀ c s o t, act c s o t → s.wf) (stable : Framing act names)
    (neutral : Neutral act fix) (run : Biab act fix names c s o t a) :
    UX act c (frame s a) o t := by
  induction run with
  | base h _ =>
    rw [frame_nil (wf _ _ _ _ h)]
    exact .base h
  | retry h err repair _ ih =>
    rw [neutral _ _ _ _ _ _ h err repair, frame_assoc] at ih
    exact ih
  | stop _ h ih => exact .stop ih h
  | next _ _ apart ih₁ ih₂ =>
    rw [← frame_assoc]
    exact .next (stable _ _ _ _ _ ih₁ apart) ih₂

/-- The semantics of a sequence in any concrete implementation context. -/
inductive RunTree {α : Type} (run : α → Transition) :
    Tree α → State → Outcome → State → Prop where
  | base {c : α} {s t : State} {o : Outcome} (h : run c s o t) : RunTree run (.leaf c) s o t
  | next {c d : Tree α} {s t u : State} {o : Outcome} (first : RunTree run c s .ok t)
      (last : RunTree run d t o u) :
      RunTree run (.seq c d) s o u
  | stop {c d : Tree α} {s t : State} {o : Outcome} (first : RunTree run c s o t) (h : o ≠ .ok) :
      RunTree run (.seq c d) s o t

/-- The concrete UX frame principle for a disjoint heap (App. A.5). Negative cells
remain in the domain, so a disjoint final frame can be carried back to the input. -/
@[expose] def ConcreteFrame (run : α → Transition) : Prop :=
  ∀ c s t f k, RunTree run c s .ok t → Join t.heap f k →
    ∃ h, Join s.heap f h ∧ RunTree run c ⟨s.sto, h⟩ .ok ⟨t.sto, k⟩

/-- The UX direction of Theorem 3 on non-sequences, for the only outcomes retained by
the algorithm. Does not require counterfactual executions of an abort. -/
@[expose] def Under (d : Preds) (act : Action α) (run : α → Transition) : Prop :=
  ∀ c s o t e σ, act c s o t → final o → t.holds d e σ →
    ∃ τ, s.holds d e τ ∧ run c τ o σ

/-- Even if fixes add constraints, a model of the result still admits a concrete run
from the input plus the anti-frame. This weaker, semantic conclusion suffices for §8.3.
No symbolic replay, neutrality or uniqueness of predicate models is used. -/
theorem biab_semantic {d : Preds} {run : α → Transition} {e : Env} {σ : State}
    (ok : Under d act run) (fr : ConcreteFrame run)
    (bi : Biab act fix names c s o t a) (post : t.holds d e σ) :
    ∃ τ, (frame s a).holds d e τ ∧ RunTree run c τ o σ := by
  induction bi generalizing σ with
  | base hr done =>
    obtain ⟨τ, ht, h⟩ := ok _ _ _ _ _ _ hr done post
    exact ⟨τ, ⟨⟨ht.1, trivial, by rw [List.append_nil]; exact model_wfc ht.2.2⟩,
      ht.2.1, by simp only [frame, Sym.add, List.append_nil]; exact ht.2.2⟩, .base h⟩
  | @retry c s t o bad k a b p _ _ _ _ ih =>
    obtain ⟨τ, ht, h⟩ := ih post
    rw [← frame_assoc]
    exact ⟨τ, ⟨⟨⟨ht.1.1.1, trivial, ht.1.1.2.2⟩, trivial, ht.1.2.2⟩, ht.2⟩, h⟩
  | stop _ h ih =>
    obtain ⟨τ, ht, r⟩ := ih post
    exact ⟨τ, ht, .stop r h⟩
  | @next c c' s t u o a b _ _ _ ih₁ ih₂ =>
    obtain ⟨mid, hm, r₂⟩ := ih₂ post
    have parts : models d e (t.res ++ b) mid.heap := hm.2.2
    rw [models_append] at parts
    obtain ⟨h, f, j, hh, hf⟩ := parts
    obtain ⟨τ, ht, r₁⟩ := ih₁ (σ := ⟨mid.sto, h⟩) ⟨hm.1.1, hm.2.1, hh⟩
    obtain ⟨k, j', rr⟩ := fr _ _ _ f _ r₁ j
    rw [← frame_assoc]
    exact ⟨_, Sym.compose ht hf (p := top) trivial j', .next rr r₂⟩

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
