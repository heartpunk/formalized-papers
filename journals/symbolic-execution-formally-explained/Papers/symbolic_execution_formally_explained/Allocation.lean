module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.Heap

public section

namespace Papers.symbolic_execution_formally_explained.Heap

/-- Allocate a specified unused identity, resetting every field to nil. -/
@[expose] def State.alloc (s : State) (x : Nat) (o : Obj) : State where
  vars y := if y = x then .ref o else s.vars y
  live := o :: s.live
  fields p f := if p = o then .nil else s.fields p f

/-- A finite heap cannot exhaust the identities of any class. -/
theorem fresh (s : State) (c : Nat) : ∃ n, (c, n) ∉ s.live := by
  suffices ∀ l : List Obj, ∃ n, ∀ o ∈ l, o.2 < n by
    obtain ⟨n, h⟩ := this s.live
    exact ⟨n, fun bad => Nat.lt_irrefl n (h _ bad)⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨max (a.2 + 1) n, fun o ho => ?_⟩
    rcases List.mem_cons.mp ho with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (h _ ht) (Nat.le_max_right _ _)

variable {s : State} {x : Nat} {o : Obj}

/-- Allocation preserves consistency of both the variables and the field table. -/
theorem alloc_consistent (hs : Consistent s) (x : Nat) (o : Obj) :
    Consistent (s.alloc x o) := by
  constructor
  · intro y p hp
    by_cases h : y = x
    · simp [State.alloc, h] at hp
      subst p
      exact List.mem_cons_self
    · simp [State.alloc, h] at hp
      exact List.mem_cons_of_mem _ (hs.1 y _ hp)
  · intro q hq f p hp
    by_cases h : q = o
    · simp [State.alloc, h] at hp
    · simp [State.alloc, h] at hp hq
      exact List.mem_cons_of_mem _ (hs.2 q hq f p hp)

/-- The paper drops the other operand when comparing a new object with an old one.
The checked variant retains evaluation of that operand, including any failure. -/
inductive Policy where
  | printed
  | checked

/-- Both expressions are false on defined arguments. Only the second propagates ⊥. -/
@[expose] def Policy.different : Policy → Term → Term
  | .printed, _ => .bool false
  | .checked, r => .neg (.eq r r)

/-- Graph of the substitution on p. 630. A bare x is allowed only as the receiver of
a read or a direct operand of equality. No normalization under strict conditionals
is assumed. The recursive premise in the mixed equality rules checks this same domain. -/
inductive NewSub (m : Policy) (x : Nat) : Term → Term → Prop where
  | nil : NewSub m x .nil .nil
  | bool (b : Bool) : NewSub m x (.bool b) (.bool b)
  | var {y : Nat} (h : y ≠ x) : NewSub m x (.var y) (.var y)
  | here (f : Nat) : NewSub m x (.read (.var x) f) .nil
  | read {a u : Term} (f : Nat) (ha : NewSub m x a u) :
      NewSub m x (.read a f) (.read u f)
  | same : NewSub m x (.eq (.var x) (.var x)) (.bool true)
  | left {a u : Term} (ha : NewSub m x a u) :
      NewSub m x (.eq (.var x) a) (m.different u)
  | right {a u : Term} (ha : NewSub m x a u) :
      NewSub m x (.eq a (.var x)) (m.different u)
  | eq {a b u v : Term} (ha : NewSub m x a u) (hb : NewSub m x b v) :
      NewSub m x (.eq a b) (.eq u v)
  | neg {a u : Term} (ha : NewSub m x a u) : NewSub m x (.neg a) (.neg u)
  | conj {a b u v : Term} (ha : NewSub m x a u) (hb : NewSub m x b v) :
      NewSub m x (.conj a b) (.conj u v)
  | ite {g a b t u v : Term} (hg : NewSub m x g t) (ha : NewSub m x a u)
      (hb : NewSub m x b v) : NewSub m x (.ite g a b) (.ite t u v)
  | app (p : Primitive) {args us : Fin p.arity → Term}
      (h : ∀ i, NewSub m x (args i) (us i)) : NewSub m x (.app p args) (.app p us)

variable {m : Policy} {t r : Term}

private theorem old_ref (hs : Consistent s) (ho : o ∉ s.live) {v : Value}
    (h : r.eval s = some v) : v ≠ .ref o :=
  fun he => ho (eval_valid hs r h o he)

private theorem defined_args {p : Primitive} {vs : Fin p.arity → Option Value}
    (h : p.apply vs ≠ none) (i : Fin p.arity) : vs i ≠ none := by
  unfold Primitive.apply at h
  split at h
  · rename_i ok
    exact Option.isSome_iff_ne_none.mp (ok i)
  · contradiction

/-- Lemma 4.4 for allocation. The printed rules preserve every successful evaluation.
The checked rules also reflect success, giving equality even if evaluation fails. -/
theorem eval_new (hs : Consistent s) (ho : o ∉ s.live) (d : NewSub m x t r)
    (ok : t.eval (s.alloc x o) ≠ none ∨ m = .checked) :
    r.eval s = t.eval (s.alloc x o) := by
  induction d with
  | nil | bool => rfl
  | var h => simp [Term.eval, State.alloc, h]
  | here => simp [Term.eval, State.alloc, State.read]
  | same => simp [Term.eval]
  | @read a u f _ ih =>
    have ha := ih (ok.imp_left fun h e => h (by simp [Term.eval, e]))
    rw [Term.eval, Term.eval, ← ha]
    cases hu : u.eval s with
    | none => rfl
    | some v =>
      have ne := old_ref hs ho hu
      cases v with
      | ref p =>
        have np : p ≠ o := fun h => ne (congrArg Value.ref h)
        simp [State.read, State.alloc, np]
      | _ => rfl
  | @left a u _ ih | @right a u _ ih =>
    have ha := ih (ok.imp_left fun h e => h (by simp [Term.eval, e]))
    have hx : (Term.var x).eval (s.alloc x o) = some (.ref o) := by
      simp [Term.eval, State.alloc]
    rw [Term.eval, hx, ← ha]
    cases hu : u.eval s with
    | none =>
      cases m with
      | printed =>
        rw [Term.eval, hx, ← ha, hu] at ok
        simp at ok
      | checked => simp [Policy.different, Term.eval, hu]
    | some v =>
      have ne := old_ref hs ho hu
      cases m <;> simp [Policy.different, Term.eval, hu, Value.asBool, ne, Ne.symm ne]
  | eq _ _ ia ib | conj _ _ ia ib =>
    have ha := ia (ok.imp_left fun h e => h (by simp [Term.eval, e]))
    have hb := ib (ok.imp_left fun h e => h (by simp [Term.eval, e]))
    rw [Term.eval, Term.eval, ha, hb]
  | neg _ ia =>
    have ha := ia (ok.imp_left fun h e => h (by simp [Term.eval, e]))
    rw [Term.eval, Term.eval, ha]
  | @ite g a b _ _ _ _ _ _ ig ia ib =>
    have valid : (g.eval (s.alloc x o) ≠ none ∧ a.eval (s.alloc x o) ≠ none ∧
        b.eval (s.alloc x o) ≠ none) ∨ m = .checked := by
      apply ok.imp_left
      rw [Term.eval]
      cases g.eval (s.alloc x o) <;> cases a.eval (s.alloc x o) <;>
        cases b.eval (s.alloc x o) <;> simp [select]
    rw [Term.eval, Term.eval, ig (valid.imp_left And.left),
      ia (valid.imp_left fun h => h.2.1), ib (valid.imp_left fun h => h.2.2)]
  | app p h ih =>
    rw [Term.eval] at ok
    rw [Term.eval, Term.eval]
    exact congrArg p.apply (funext fun i => ih i (ok.imp_left fun h => defined_args h i))

end Papers.symbolic_execution_formally_explained.Heap
