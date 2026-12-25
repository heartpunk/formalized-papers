module

/- Source paper attribution (adapted work):
Erik Voogd, Einar Broch Johnsen, Åsmund Aqissiaq Arild Kløvstad, Jurriaan Rot and Alexandra Silva,
“Correct and Complete Symbolic Execution for Free”, arXiv:2606.21698v1 (19 June 2026).
https://arxiv.org/abs/2606.21698v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted adaptation checks the termination
convention and extensions. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2606_21698.ArraySOS

/-! # Section 7, p. 13. The defined fragment of functional update.
No total semantics for the printed safety clauses is assumed.
-/

public section

namespace Papers.arxiv_2606_21698.Arrays.SortedWrite

/-- An open signature of interpreted operations. The two program symbols are
placeholders required by Operators and are replaced by install. -/
abbrev lang (X A : Type) : Language where
  X := X ⊕ A
  V := Value
  E := Σ n : Nat, (Fin n → Value) → Value
  ar := Sigma.fst
  alg := Sigma.snd
  P := Σ n : Nat, (Fin n → Value) → Bool
  pa := Sigma.fst
  pred := Sigma.snd
  K := Empty
  la := Empty.elim
  extra := fun k => nomatch k
  F := Nat
  arity := id

variable {X A : Type}

/-- Exactly the two sorts of stores of §7. -/
abbrev pack (x : X → Int) (a : A → ArrayMap) : State (lang X A) :=
  Sum.elim (fun j => .inl (x j)) (fun j => .inr (a j))

/-- Interpret lookup on its domain and leave missing values to the completion. -/
@[expose] def readOp (miss : Value → Value → Value) (v : Fin 2 → Value) : Value :=
  match v 0, v 1 with
  | .inr a, .inl i =>
    match lookup a i with
    | some z => .inl z
    | none => miss (v 0) (v 1)
  | _, _ => miss (v 0) (v 1)

/-- Negative indices and ill-sorted arguments are outside the update equation. -/
@[expose] def putOp (other : (Fin 3 → Value) → Value) (v : Fin 3 → Value) : Value :=
  match v 0, v 1, v 2 with
  | .inr a, .inl (.ofNat i), .inl z => .inr (updateAt a i z)
  | _, _, _ => other v

variable (miss : Value → Value → Value) (other : (Fin 3 → Value) → Value)
  (δ : Value → Bool) (safe : Condition (lang X A) → Condition (lang X A))

/-- Install these two operators and a unary test, without requiring (i)–(iv). -/
abbrev ops : Operators (lang X A) :=
  ⟨⟨⟨2, readOp miss⟩, rfl⟩, ⟨⟨3, putOp other⟩, rfl⟩,
    ⟨⟨1, fun v => δ (v 0)⟩, rfl⟩, safe, ⟨0, rfl⟩, fun _ => ⟨2, rfl⟩⟩

/-- A present cell is read without consulting the completion. -/
theorem present (a : ArrayMap) (i z : Int) (h : lookup a i = some z) :
    readOp miss (While.pair (.inr a) (.inl i)) = .inl z := by
  change (match lookup a i with
    | some k => (Sum.inl k : Value)
    | none => miss (.inr a) (.inl i)) = _
  rw [h]

variable [DecidableEq X] [DecidableEq A]

/-- Every natural index with an integer RHS gives a sorted result on the success
branch, including insertion at a hole. Failure still signals Error, even if the
RHS is defined. The guard observes only the lookup, never the RHS. -/
theorem step (handler : Clauses (extended (lang X A)) 0)
    (x : X → Int) (a : A → ArrayMap) (j : A)
    (i rhs : Expr (lang X A).ar (X ⊕ A)) (n : Nat) (z : Int)
    (hi : i.eval (lang X A).alg (pack x a) = .inl (.ofNat n))
    (hz : rhs.eval (lang X A).alg (pack x a) = .inl z) :
    CStep (spec (ops miss other δ safe) handler)
      (start (.node (.write (.inr j) i rhs) Fin.elim0) (pack x a))
      (if δ (readOp miss (While.pair (.inr (a j)) (.inl (.ofNat n)))) then
        start .stop (pack x (fun k => if k = j then updateAt (a j) n z else a k))
       else start (.node .error Fin.elim0) (pack x a)) := by
  let o := ops miss other δ safe
  have guard : truth (L := extended (lang X A)) (pack x a)
      (assignment (install o) (.inr j) i rhs).guard =
      δ (readOp miss (While.pair (.inr (a j)) (.inl (.ofNat n)))) := by
    change δ (readOp miss (fun k => Expr.eval (lang X A).alg (pack x a)
      (if k.val = 0 then .var (.inr j) else i))) = _
    apply congrArg δ
    apply congrArg (readOp miss)
    funext k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact hi
  rw [← guard]
  split
  · next h =>
      have upd : (write o (.inr j) i rhs).eval (lang X A).alg (pack x a) =
          .inr (updateAt (a j) n z) := by
        change putOp other (fun k => Expr.eval (lang X A).alg (pack x a)
          (match k.val with | 0 => .var (.inr j) | 1 => i | _ => rhs)) = _
        have put (v : Fin 3 → Value) (v0 : v 0 = .inr (a j))
            (v1 : v 1 = .inl (.ofNat n)) (v2 : v 2 = .inl z) :
            putOp other v = .inr (updateAt (a j) n z) := by
          unfold putOp
          rw [v0, v1, v2]
        exact put _ rfl hi hz
      have eq : (fun y : X ⊕ A => if y = .inr j then
          (write o (.inr j) i rhs).eval (lang X A).alg (pack x a) else pack x a y) =
          pack x (fun k => if k = j then updateAt (a j) n z else a k) := by
        funext y
        rw [upd]
        cases y with
        | inl k => simp [pack]
        | inr k => by_cases e : k = j <;> simp [pack, e]
      rw [← eq]
      exact write_success o handler _ _ _ _ h
  · next h => exact write_error o handler _ _ _ _ (Bool.eq_false_iff.mpr h)

end Papers.arxiv_2606_21698.Arrays.SortedWrite
