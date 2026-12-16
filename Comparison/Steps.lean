/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Comparison.While

/-! Configurations in correspondence and the one-step theorem. -/

namespace Comparison

open King1976
open Papers.arxiv_2606_21698
open Papers.symbolic_execution_formally_explained hiding Cond Expr after eval_after

variable {p : King1976.Program} {k : Label}

/-- Only matching syntax and equal stores are required. The relation has no step premises. -/
inductive Linked (p : King1976.Program) (k : Label) :
    ConcreteConfig → IC → FC → Prop
  | done (v : ConcreteStore) : Linked p k ⟨v, k⟩ ⟨.stop, v⟩ ⟨[], v⟩
  | active {a l} (layout : Layout p a l k) (v : ConcreteStore) :
      Linked p k ⟨v, l⟩ ⟨iCode a, v⟩ ⟨fCode a, v⟩

def KStep (p : King1976.Program) (a b : ConcreteConfig) := concreteStep p a = some b

private theorem appendF {a b : FC} (s : Basic.CStep a b) (q : Basic.Program ints Nat) :
    Basic.CStep ⟨a.code ++ q, a.store⟩ ⟨b.code ++ q, b.store⟩ := by
  cases s with
  | assign => exact .assign
  | yes h => simpa only [List.cons_append, List.append_assoc] using
      (Basic.CStep.yes (p := _ ++ q) h)
  | no h => simpa only [List.cons_append, List.append_assoc] using
      (Basic.CStep.no (p := _ ++ q) h)
  | enter h => simpa only [List.cons_append, List.append_assoc] using
      (Basic.CStep.enter (p := _ ++ q) h)
  | exit h => exact .exit h

/-- From any active layout, all three systems can step. They still correspond after
that step, including when an inner command hands control to the continuation. -/
theorem advance {a : Code} {l : Label} (layout : Layout p a l k) (v : ConcreteStore) :
    ∃ u i f, KStep p ⟨v, l⟩ u ∧ CStep While.spec ⟨iCode a, v⟩ i ∧
      Basic.CStep (L := ints) (X := Nat) ⟨fCode a, v⟩ f ∧ Linked p k u i f := by
  induction layout with
  | @assign l x e k h =>
    refine ⟨_, _, _, ?_, writeI v x e, ?_, .done _⟩
    · simp [KStep, concreteStep, h]
    · rw [← evalF v e]
      exact .assign
  | @seq l m k a b _ right ih _ =>
    obtain ⟨u, i, f, sk, si, sf, link⟩ := ih
    have fi := appendF sf (fCode b)
    have ii := seqI (b := b) si
    cases link with
    | done w => exact ⟨_, _, _, sk, ii, fi, .active right w⟩
    | @active r j rest w =>
      rw [progressive r] at ii
      exact ⟨_, _, _, sk, ii, fi, .active (.seq rest right) w⟩
  | @branch l t u g a b k h yes no _ _ =>
    have si := branchI v g a b
    have hf := guardF v g
    cases hg : g.evalConcrete v <;> rw [hg] at si hf
    · refine ⟨_, _, _, ?_, si, ?_, .active no v⟩
      · simp [KStep, concreteStep, h, hg]
      · simpa only [fCode, List.append_nil] using
          (Basic.CStep.no (a := fCode a) (d := fCode b) (p := []) hf)
    · refine ⟨_, _, _, ?_, si, ?_, .active yes v⟩
      · simp [KStep, concreteStep, h, hg]
      · simpa only [fCode, List.append_nil] using
          (Basic.CStep.yes (a := fCode a) (d := fCode b) (p := []) hf)
  | @loop l t g a k h body _ =>
    have si := loopI v g a
    have hf := guardF v g
    cases hg : g.evalConcrete v <;> rw [hg] at si hf
    · refine ⟨_, _, _, ?_, si, .exit hf, .done v⟩
      simp [KStep, concreteStep, h, hg]
    · refine ⟨_, _, _, ?_, si, .enter hf, .active (.seq body (.loop h body)) v⟩
      simp [KStep, concreteStep, h, hg]

theorem detF {x y z : FC} (h : Basic.CStep x y) (j : Basic.CStep x z) : y = z := by
  cases h <;> cases j <;> first | rfl | contradiction | (rename_i h₁ h₂; simp_all)

theorem detK {x y z : ConcreteConfig} (h : KStep p x y) (j : KStep p x z) : y = z :=
  Option.some.inj (h.symm.trans j)

end Comparison
