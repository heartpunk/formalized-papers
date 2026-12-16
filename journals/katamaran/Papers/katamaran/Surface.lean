module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Shallow

public section

namespace Papers.katamaran.Surface

/-!
Figs. 1, 3, 7 and 8. Naming an effectful subexpression in a temporary binding
must preserve writes to the old store, even across nested binders. These macros
translate into the same syntax used by both interpreters.
-/

variable {G H A B D R : Type} {L : Language}

/-- The larger store H contains the user store G and an inaccessible temporary R. -/
structure Slot (G H R : Type) where
  /-- Project out the user store. -/
  view : H → G
  /-- Retrieve the temporary. -/
  saved : H → R
  /-- Restore the temporary beside the updated user store. -/
  put : G → R → H
  /-- Splitting and rebuilding preserves the original extended store. -/
  rebuild : ∀ s, put (view s) (saved s) = s
  /-- The updated user store is visible. -/
  project : ∀ s x, view (put s x) = s
  /-- User writes preserve the temporary. -/
  keep : ∀ s x, saved (put s x) = x

/-- Introduce a temporary in the rightmost slot. -/
@[expose] def last : Slot G (G × R) R :=
  ⟨Prod.fst, Prod.snd, Prod.mk, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Descend under a user binding, leaving it accessible to the body. -/
@[expose] def Slot.under (z : Slot G H R) : Slot (G × A) (H × A) R where
  view s := (z.view s.1, s.2)
  saved s := z.saved s.1
  put s x := (z.put s.1 x, s.2)
  rebuild s := by simp [z.rebuild]
  project s x := by simp [z.project]
  keep s x := z.keep _ _

/-- Hide a temporary throughout an expression, including the update target of a write. -/
@[expose] def widen {G A H : Type} (z : Slot G H R) : Exp L G A → Exp L H A
  | .ret x => .ret (Term.sub (.app z.view .var) x)
  | .set f x =>
    .set (fun p => z.put (f (z.view p.1, p.2)) (z.saved p.1)) (Term.sub (.app z.view .var) x)
  | .letE e b => .letE (widen z e) (widen z.under b)
  | .ite b t f => .ite (Term.sub (.app z.view .var) b) (widen z t) (widen z f)
  | .split x l r => .split (Term.sub (.app z.view .var) x) (widen z.under l) (widen z.under r)
  | .call f x => .call f (Term.sub (.app z.view .var) x)

/-- Evaluation of a widened term does not read the hidden slot. -/
theorem term_view (z : Slot G H R) (s : H) (x : Term G A) :
    (Term.sub (.app z.view .var) x).eval s = x.eval (z.view s) :=
  Term.eval_sub _ _ _

/-- The projected execution agrees for arbitrary continuations. The temporary
retains its original value even if the program assigns to every user variable. -/
theorem widen_exec (z : Slot G H R) (e : Exp L G A) (k : Cont L.chunk H A)
    (s : H) (h : List L.chunk) :
    exec (widen z e) k s h =
      exec e (fun v t r => k v (z.put t (z.saved s)) r) (z.view s) h := by
  induction e generalizing H h with
  | ret | set => simp only [widen, exec, term_view, z.rebuild]
  | call => simp only [widen, exec, term_view, invoke, z.rebuild]
  | ite _ _ _ yes no => simp only [widen, exec, term_view, yes, no]
  | letE _ _ first rest =>
    simp only [widen, exec, first, rest, Slot.under, pop, z.project, z.keep]
    rfl
  | split _ _ _ left right =>
    simp only [widen, exec, term_view, left, right, Slot.under, pop]
    rfl

/-- Discard the first result while retaining its effects. -/
@[expose] def seq (e : Exp L G A) (b : Exp L G B) : Exp L G B :=
  .letE e (widen last b)

/-- Fig. 1 sequencing with a potentially effectful left side. -/
theorem seq_wp (e : Exp L G A) (b : Exp L G B) (k : Cont L.chunk G B)
    (s : G) (h : List L.chunk) :
    exec (seq e b) k s h = exec e (fun _ => exec b k) s h := by
  simp only [seq, exec, widen_exec, last, pop]

/-- Apply a pure constructor, such as an injection, to a computed value. -/
@[expose] def unary (op : A → B) (e : Exp L G A) : Exp L G B :=
  .letE e (.ret (.app op (.app Prod.snd .var)))

/-- The operator sees the result of the expression. -/
theorem unary_wp (op : A → B) (e : Exp L G A) (k : Cont L.chunk G B)
    (s : G) (h : List L.chunk) :
    exec (unary op e) k s h = exec e (fun a => k (op a)) s h := rfl

/-- Left-to-right evaluation for operators, pairs and list construction. -/
@[expose] def binary (op : A → B → D) (x : Exp L G A) (y : Exp L G B) : Exp L G D :=
  .letE x (.letE (widen last y) (.ret (.app (fun t => op t.1.2 t.2) .var)))

/-- Writes during the second operand cannot change the first result. -/
theorem binary_wp (op : A → B → D) (x : Exp L G A) (y : Exp L G B)
    (k : Cont L.chunk G D) (s : G) (h : List L.chunk) :
    exec (binary op x y) k s h =
      exec x (fun a => exec y (fun b => k (op a b))) s h := by
  simp only [binary, exec, widen_exec, last, pop, Term.eval]

/-- Name a computed argument before the call. -/
@[expose] def call (f : L.name) (x : Exp L G (L.arg f)) : Exp L G (L.result f) :=
  .letE x (.call f (.app Prod.snd .var))

/-- The call sees the updated caller store and the argument's final heap. -/
theorem call_wp (f : L.name) (x : Exp L G (L.arg f)) (k : Cont L.chunk G (L.result f))
    (s : G) (h : List L.chunk) :
    exec (call f x) k s h = exec x (fun v => invoke (L.spec f) v k) s h := rfl

/-- A conditional with a potentially effectful guard. -/
@[expose] def branch (e : Exp L G Bool) (t f : Exp L G A) : Exp L G A :=
  .letE e (.ite (.app Prod.snd .var) (widen last t) (widen last f))

/-- The demonic match of Fig. 3 after execution of the guard. -/
theorem branch_wp (e : Exp L G Bool) (t f : Exp L G A) (k : Cont L.chunk G A)
    (s : G) (h : List L.chunk) :
    exec (branch e t f) k s h = exec e (fun b u r =>
      (b = true → exec t k u r) ∧ (b = false → exec f k u r)) s h := by
  simp only [branch, exec, widen_exec, last, pop, Term.eval]

/-- Pattern match after computing a sum. Only the payload escapes into the user branch. -/
@[expose] def casesOnSum (e : Exp L G (A ⊕ B)) (l : Exp L (G × A) D)
    (r : Exp L (G × B) D) : Exp L G D :=
  .letE e (.split (.app Prod.snd .var) (widen last.under l) (widen last.under r))

/-- The two universally guarded arms of Fig. 3 with the correct pop in each case. -/
theorem sum_wp (e : Exp L G (A ⊕ B)) (l : Exp L (G × A) D) (r : Exp L (G × B) D)
    (k : Cont L.chunk G D) (s : G) (h : List L.chunk) :
    exec (casesOnSum e l r) k s h = exec e (fun x t u =>
      (∀ a, x = .inl a → exec l (pop k) (t, a) u) ∧
      (∀ b, x = .inr b → exec r (pop k) (t, b) u)) s h := by
  simp only [casesOnSum, exec, widen_exec, Slot.under, last, pop, Term.eval]
  rfl

/-- The derivation rules also admit weakening by a hidden slot. -/
theorem widen_triple {p : Prop} {e : Exp L G A} {k : Cont L.chunk G A}
    {s : G} {h : List L.chunk} (tr : Triple L p e s h k)
    (z : Slot G H R) (u : H) (hu : z.view u = s) :
    Triple L p (widen z e) u h (fun v t r => k v (z.view t) r) := by
  induction tr generalizing H with
  | ret ok => exact .ret (by simpa only [term_view, hu] using ok)
  | set ok => exact .set (by simpa only [term_view, z.project, hu] using ok)
  | letE _ _ first rest =>
    exact .letE (first z u hu) (fun v t r => rest v (z.view t) r z.under (t, v) rfl)
  | ite _ _ yes no =>
    apply Triple.ite
    · exact (yes z u hu).pre (by rw [term_view, hu]; exact id)
    · exact (no z u hu).pre (by rw [term_view, hu]; exact id)
  | split _ _ left right =>
    apply Triple.split
    · intro a
      exact (left a z.under (u, a) (by simp [Slot.under, hu])).pre
        (by rw [term_view, hu]; exact id)
    · intro b
      exact (right b z.under (u, b) (by simp [Slot.under, hu])).pre
        (by rw [term_view, hu]; exact id)
  | call i r args pre frame post =>
    exact .call i r (by simpa only [term_view, hu] using args) pre frame
      (by simpa only [hu] using post)
  | consequence pre post _ ih =>
    exact .consequence pre (fun v t r => post v (z.view t) r) (ih z u hu)
  | existsPre _ ih => exact .existsPre (fun b => ih b z u hu)

/-- Fig. 8, first rule. Branch preconditions refer to the store *after* running
the guard. Its general expression can include calls and assignments. -/
theorem branch_triple {p : Prop} {e : Exp L G Bool} {t f : Exp L G A}
    {mid : Cont L.chunk G Bool} {k : Cont L.chunk G A} {s : G} {h : List L.chunk}
    (guard : Triple L p e s h mid)
    (yes : ∀ u r, Triple L (mid true u r) t u r k)
    (no : ∀ u r, Triple L (mid false u r) f u r k) :
    Triple L p (branch e t f) s h k := by
  apply Triple.letE guard
  intro b u r
  apply Triple.ite
  · apply (widen_triple (yes u r) last (u, b) rfl).pre
    change mid b u r ∧ b = true → _
    exact fun ⟨hb, eq⟩ => eq ▸ hb
  · apply (widen_triple (no u r) last (u, b) rfl).pre
    change mid b u r ∧ b = false → _
    exact fun ⟨hb, eq⟩ => eq ▸ hb

end Papers.katamaran.Surface
