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
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.BoundedRemove

public section

namespace Papers.derivative_guided_symbolic_execution

/-! HATch syntax/srl.ml:6–19, srlexec/deriv.ml:14–25, 76–90.
An atom has a name, unlike the functions in RE.lit. Structural comparison
is needed by config.ml:305–317. Quotients keep unsimplified syntax. -/

/-- SFA syntax over named event tests, including set difference. -/
inductive SFA (A : Type) where
  | zero
  | eps
  | any
  | atom (a : A)
  | seq (r t : SFA A)
  | alt (r t : SFA A)
  | meet (r t : SFA A)
  | diff (r t : SFA A)
  | neg (r : SFA A)
  | star (r : SFA A)
  deriving DecidableEq

namespace SFA

variable {A W E : Type}

/-- Interpret names as executable tests at a fixed valuation. -/
@[expose] def denote (f : A → W → E → Bool) : SFA A → RE W E
  | .zero => .zero
  | .eps => .eps
  | .any => RE.anyEvent
  | .atom a => .lit fun s e => f a s e = true
  | .seq r t => (denote f r).cat (denote f t)
  | .alt r t => (denote f r).alt (denote f t)
  | .meet r t => (denote f r).meet (denote f t)
  | .diff r t => (denote f r).meet (denote f t).neg
  | .neg r => (denote f r).neg
  | .star r => (denote f r).star

/-- Nullable does not evaluate any tests. -/
@[expose] def nullable : SFA A → Bool
  | .zero | .any | .atom _ => false
  | .eps | .star _ => true
  | .seq r t | .meet r t => r.nullable && t.nullable
  | .alt r t => r.nullable || t.nullable
  | .diff r t => r.nullable && !t.nullable
  | .neg r => !r.nullable

/-- Evaluate the quotient at one concrete call. -/
@[expose] def step (f : A → W → E → Bool) (s : W) (e : E) : SFA A → SFA A
  | .zero | .eps => .zero
  | .any => .eps
  | .atom a => if f a s e then .eps else .zero
  | .seq r t =>
    let l := (step f s e r).seq t
    if r.nullable then l.alt (step f s e t) else l
  | .meet r t => (step f s e r).meet (step f s e t)
  | .alt r t => (step f s e r).alt (step f s e t)
  | .diff r t => (step f s e r).meet (step f s e t).neg
  | .neg r => (step f s e r).neg
  | .star r => (step f s e r).seq r.star

variable (f : A → W → E → Bool) (s : W)

/-- Agreement with the paper's structural test. -/
theorem nu (r : SFA A) : (r.denote f).nu = r.nullable := by
  induction r <;> simp [denote, RE.nu, nullable, RE.anyEvent, *]

/-- One computed quotient removes precisely the given event. -/
theorem step_iff (r : SFA A) (e : E) (w : List E) :
    ((step f s e r).denote f).lang s w ↔ (r.denote f).lang s (e :: w) := by
  induction r generalizing w with
  | zero | eps | any => simp [step, denote, RE.lang, RE.anyEvent]
  | atom a => cases h : f a s e <;> simp [step, denote, h, RE.lang, and_assoc]
  | seq r t ih ik =>
    rw [step, denote, RE.lang, SeqLang.uncons, ← RE.nullable, nu]
    cases h : r.nullable <;> simp [denote, RE.lang, SeqLang, ih, ik]
  | star r ih => simp only [step, denote, RE.lang, Many.uncons, SeqLang, ih]
  | neg r ih => simp only [step, denote, RE.lang, ih]
  | alt r t ih ik | meet r t ih ik | diff r t ih ik =>
    simp only [step, denote, RE.lang, ih, ik]

/-- Match a word, retaining the derivative for subsequent appends. -/
@[expose] def scan (r : SFA A) (p : List E) : SFA A :=
  p.foldl (fun d e => step f s e d) r

/-- Derivative correctness at every cut, including the empty prefix. -/
theorem scan_iff (r : SFA A) (p w : List E) :
    ((scan f s r p).denote f).lang s w ↔ (r.denote f).lang s (p ++ w) := by
  induction p generalizing r with
  | nil => rfl
  | cons e p ih => exact (ih _).trans (step_iff ..)

/-- Executable membership. -/
@[expose] def accepts (r : SFA A) (p : List E) : Bool := (scan f s r p).nullable

/-- Recognition uses the actual computed derivative. -/
theorem accepts_iff (r : SFA A) (p : List E) :
    accepts f s r p = true ↔ (r.denote f).lang s p := by
  rw [accepts, ← nu f, RE.nullable _ s, scan_iff, List.append_nil]

/-- Recognize a syntactic leading precondition, including a nested sequence. -/
@[expose] def split [DecidableEq A] (pre : SFA A) : SFA A → Option (SFA A)
  | .seq q t => if pre = q then some t else none
  | _ => none

/-- The extracted remainder is literally the tail of the postcondition. -/
theorem split_iff [DecidableEq A] (pre post t : SFA A) :
    split pre post = some t ↔ post = pre.seq t := by
  cases post <;> simp [split, eq_comm]

/-- The two cases of config.ml:305–317 at a fixed assignment and concrete
prefix. An over-budget or non-nullable path produces no configuration. -/
@[expose] def initConfig [DecidableEq A] (bound : Int) (pre post : SFA A)
    (p : List E) : Option (SFA A) :=
  if decide ((p.length : Int) ≤ bound) && accepts f s pre p then
    some ((split pre post).getD (scan f s post p))
  else none

/-- The fallback continues with a quotient of the entire postcondition.
A successful split instead starts the remainder from its initial state. -/
theorem initialized [DecidableEq A] (bound : Int) (pre post : SFA A) (p w : List E) :
    (∃ d, initConfig f s bound pre post p = some d ∧ accepts f s d w = true) ↔
      (p.length : Int) ≤ bound ∧ (pre.denote f).lang s p ∧
        (match split pre post with
        | none => (post.denote f).lang s (p ++ w)
        | some tail => (tail.denote f).lang s w) := by
  cases h : split pre post <;>
    simp [initConfig, h, accepts_iff, scan_iff, and_assoc]

/-- For a finite alphabet explore every letter from every residual. -/
@[expose] def edges (alphabet : List E) (r : SFA A) : List (E × SFA A) :=
  alphabet.map fun e => (e, step f s e r)

/-- Membership in the actual graph is equivalent to concrete scanning. -/
theorem walk (alphabet : List E) (r t : SFA A) (p : List E) :
    Bounded.Walk (edges f s alphabet) r p t ↔
      (∀ e ∈ p, e ∈ alphabet) ∧ scan f s r p = t := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨by simp, rfl⟩
    | snoc _ edge ih =>
      obtain ⟨e, m, eq⟩ := List.mem_map.mp edge
      cases eq
      refine ⟨?_, by rw [← ih.2]; simp [scan]⟩
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact ih.1 y h
      · rw [List.mem_singleton.mp h]
        exact m
  · rintro ⟨h, rfl⟩
    rw [← List.reverse_reverse p] at h ⊢
    generalize p.reverse = q at h ⊢
    induction q with
    | nil => exact .nil
    | cons a q ih =>
      rw [List.reverse_cons] at h ⊢
      have prev := ih (fun e m => h e (by simp [m]))
      have eq : scan f s r (q.reverse ++ [a]) = step f s a (scan f s r q.reverse) :=
        by simp [scan]
      rw [eq]
      exact .snoc prev (List.mem_map.mpr ⟨a, h a (by simp), rfl⟩)

/-- Enumerate the precondition graph and keep its nullable endpoints.
Each accepted path carries the continuation actually selected by init. -/
@[expose] def configs [DecidableEq A] (alphabet : List E) (bound : Int)
    (pre post : SFA A) : List (List E × SFA A) :=
  ((Bounded.enumerate (edges f s alphabet) pre 0 bound).filter
    (fun x => x.2.nullable)).map fun x =>
      (x.1, (split pre post).getD (scan f s post x.1))

/-- No membership test is supplied by the caller. The path-by-path decision
coincides with traversal, including when the designated alphabet is empty. -/
theorem configs_iff [DecidableEq A] (alphabet : List E) (bound : Int)
    (pre post : SFA A) (p : List E) (d : SFA A) :
    (p, d) ∈ configs f s alphabet bound pre post ↔
      (∀ e ∈ p, e ∈ alphabet) ∧ initConfig f s bound pre post p = some d := by
  unfold configs initConfig
  constructor
  · intro h
    obtain ⟨⟨q, t⟩, m, eq⟩ := List.mem_map.mp h
    cases eq
    obtain ⟨a, b⟩ := List.mem_filter.mp m
    obtain ⟨w, _, hi⟩ := (Bounded.mem_iff ..).mp a
    obtain ⟨all, rfl⟩ := (walk ..).mp w
    exact ⟨all, by simp [hi, accepts, b]⟩
  · rintro ⟨all, h⟩
    split at h
    · rename_i ok
      obtain ⟨hi, b⟩ := Bool.and_eq_true_iff.mp ok
      cases h
      exact List.mem_map.mpr ⟨(p, scan f s pre p), List.mem_filter.mpr
        ⟨(Bounded.mem_iff ..).mpr ⟨(walk ..).mpr ⟨all, rfl⟩, by simp,
          of_decide_eq_true hi⟩, b⟩, rfl⟩
    · cases h

end SFA

end Papers.derivative_guided_symbolic_execution
