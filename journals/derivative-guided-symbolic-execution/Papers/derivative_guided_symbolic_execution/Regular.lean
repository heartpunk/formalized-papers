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


public section

namespace Papers.derivative_guided_symbolic_execution

/-! ## §3. Symbolic regular expressions and left quotients -/

/-- A literal over the event alphabet `E`, with symbolic interpretation `W`. -/
abbrev Lit (W E : Type) := W → E → Prop

/-- Symbolic regular expressions. The empty language and empty trace are distinct. -/
inductive RE (W E : Type) where
  | zero
  | eps
  | lit (l : Lit W E)
  | star (r : RE W E)
  | cat (r t : RE W E)
  | neg (r : RE W E)
  | meet (r t : RE W E)
  | alt (r t : RE W E)

variable {W E : Type}

/-- Language concatenation, with an existentially chosen cut. -/
@[expose] def SeqLang (l r : List E → Prop) (w : List E) : Prop :=
  ∃ a b, w = a ++ b ∧ l a ∧ r b

/-- The least language closed under finite concatenations of words from `l`. -/
inductive Many (l : List E → Prop) : List E → Prop where
  | nil : Many l []
  | cons {x y} : l x → Many l y → Many l (x ++ y)

/-- A nonempty word in a star has a first *nonempty* factor. -/
theorem Many.uncons {l : List E → Prop} {e : E} {w : List E} :
    Many l (e :: w) ↔ SeqLang (fun x => l (e :: x)) (Many l) w := by
  constructor
  · intro h
    generalize ht : e :: w = t at h
    induction h with
    | nil => cases ht
    | @cons x y hx hy ih =>
      cases x with
      | nil => exact ih ht
      | cons a x =>
        cases ht
        exact ⟨_, _, rfl, hx, hy⟩
  · rintro ⟨a, b, rfl, h, k⟩
    exact Many.cons (x := e :: a) h k

/-- A leading event may belong to the right factor only if the left accepts ε. -/
theorem SeqLang.uncons {l r : List E → Prop} {e : E} {w : List E} :
    SeqLang l r (e :: w) ↔
      SeqLang (fun x => l (e :: x)) r w ∨ (l [] ∧ r (e :: w)) := by
  constructor
  · rintro ⟨a, b, h, ha, hb⟩
    cases a with
    | nil => cases h; exact .inr ⟨ha, hb⟩
    | cons a as => cases h; exact .inl ⟨_, _, rfl, ha, hb⟩
  · rintro (⟨a, b, rfl, ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨e :: a, b, rfl, ha, hb⟩
    · exact ⟨[], _, rfl, ha, hb⟩

namespace RE

/-- The language of an expression under a common valuation of its symbolic variables. -/
@[expose] def lang : RE W E → W → List E → Prop
  | .zero, _, _ => False
  | .eps, _, w => w = []
  | .lit l, σ, w => ∃ e, w = [e] ∧ l σ e
  | .star r, σ, w => Many (r.lang σ) w
  | .cat r t, σ, w => SeqLang (r.lang σ) (t.lang σ) w
  | .neg r, σ, w => ¬r.lang σ w
  | .meet r t, σ, w => r.lang σ w ∧ t.lang σ w
  | .alt r t, σ, w => r.lang σ w ∨ t.lang σ w

/-- Translation of the five temporal operators, including the printed weak-until clause. -/
inductive Temporal (W E : Type) where
  | next (r : RE W E)
  | until (l : Lit W E) (r : RE W E)
  | eventually (r : RE W E)
  | always (r : RE W E)
  | weakUntil (l : Lit W E) (r : RE W E)

/-- The top event of the Boolean algebra. -/
@[expose] def anyEvent : RE W E := .lit (fun _ _ => True)

/-- Section 3 treats operands as already translated. -/
@[expose] def translate : Temporal W E → RE W E
  | .next r => anyEvent.cat r
  | .until l r => (lit l).star.cat r
  | .eventually r => anyEvent.star.cat r
  | .always r => (anyEvent.star.cat r.neg).neg
  | .weakUntil l r => (anyEvent.star.cat r).neg.alt ((lit l).star.cat r)

/-- Structural test for acceptance of the empty trace. -/
@[expose] def nu : RE W E → Bool
  | .zero | .lit _ => false
  | .eps | .star _ => true
  | .cat r t | .meet r t => r.nu && t.nu
  | .alt r t => r.nu || t.nu
  | .neg r => !r.nu

/-- Lemma 5.3. No choice of valuation affects the empty trace. -/
theorem nullable (r : RE W E) (σ : W) : r.nu = true ↔ r.lang σ [] := by
  induction r with
  | star => exact iff_of_true rfl Many.nil
  | neg r ih => simp [nu, lang, ← ih]
  | cat r t ih ik =>
    simp [nu, lang, SeqLang, ih, ik, eq_comm (a := ([] : List E)), and_assoc]
  | meet _ _ ih ik | alt _ _ ih ik => simp [nu, lang, ih, ik]
  | _ => simp [nu, lang]

/-- A one-letter derivative takes a truth value for each literal. -/
@[expose] def delta (b : Lit W E → Bool) : RE W E → RE W E
  | .zero | .eps => .zero
  | .lit l => if b l then .eps else .zero
  | .star r => (delta b r).cat r.star
  | .cat r t =>
    if r.nu then ((delta b r).cat t).alt (delta b t) else (delta b r).cat t
  | .neg r => (delta b r).neg
  | .meet r t => (delta b r).meet (delta b t)
  | .alt r t => (delta b r).alt (delta b t)

/-- Correctness of the structural derivative for an oracle agreeing on the event. -/
theorem delta_correct (r : RE W E) {σ : W} {e : E} {b : Lit W E → Bool}
    (ok : ∀ l, b l = true ↔ l σ e) (w : List E) :
    (r.delta b).lang σ w ↔ r.lang σ (e :: w) := by
  induction r generalizing w with
  | zero | eps => simp [delta, lang]
  | lit l =>
    by_cases h : l σ e <;> simp [delta, ok, lang, h, and_assoc]
  | star r ih =>
    simp only [delta, lang, Many.uncons, SeqLang, ih]
  | cat r t ih ik =>
    rw [delta, lang, SeqLang.uncons, ← nullable]
    cases h : r.nu <;> simp [lang, SeqLang, ih, ik]
  | neg _ ih => simp [delta, lang, ih]
  | meet _ _ ih ik | alt _ _ ih ik => simp [delta, lang, ih, ik]

/-- Concrete derivatives relative to the given interpretation. -/
@[expose] noncomputable def deriv (σ : W) : List E → RE W E → RE W E
  | [], r => r
  | e :: w, r => deriv σ w (r.delta (fun l => @decide (l σ e) (Classical.propDecidable _)))

/-- Section 3, the language left quotient equation for any finite prefix. -/
theorem deriv_correct (r : RE W E) (σ : W) (u w : List E) :
    (deriv σ u r).lang σ w ↔ r.lang σ (u ++ w) := by
  induction u generalizing r with
  | nil => simp [deriv]
  | cons e u ih =>
    rw [deriv, ih, List.cons_append]
    exact delta_correct _ (by intro l; simp) _

/-- The derivative automaton recognizes precisely the source language. -/
theorem recognition (r : RE W E) (σ : W) (u : List E) :
    (deriv σ u r).nu = true ↔ r.lang σ u := by
  rw [nullable _ σ, deriv_correct, List.append_nil]

/-- Definitions 5.1 and 5.2, with quantification over all valuations. -/
@[expose] def Incl (r t : RE W E) : Prop :=
  ∀ σ w, r.lang σ w → t.lang σ w

/-- Language equivalence, as distinct from equality of syntax. -/
@[expose] def Equiv (r t : RE W E) : Prop :=
  ∀ σ w, r.lang σ w ↔ t.lang σ w

/-- Definition 4.2, reachability of a naïve state. -/
@[expose] def Sat (φ : W → Prop) (r : RE W E) : Prop :=
  ∃ σ w, φ σ ∧ r.lang σ w

end RE

end Papers.derivative_guided_symbolic_execution
