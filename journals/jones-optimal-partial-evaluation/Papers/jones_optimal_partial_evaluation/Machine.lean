module

public import Papers.jones_optimal_partial_evaluation.Jones

/- Source paper attribution (adapted work):
Matt Brown and Jens Palsberg, “Jones-Optimal Partial Evaluation by Specialization-Safe
Normalization”, PACMPL 2, POPL, Article 14 (2018). https://doi.org/10.1145/3158102
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation uses indexed binders. No endorsement is implied.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public section

namespace Papers.jones_optimal_partial_evaluation

namespace Church
open Term

/-- Read Figure 4 under k binders. Neither handler by itself is a source variable. -/
@[expose] def readBody (k : Nat) : Term → Option Term
  | var i => if i < k then some (var i) else if i < k+2 then none else some (var (i-2))
  | app (var j) (lam b) => if j = k+1 then lam <$> readBody (k+1) b else none
  | app (app (var j) f) x =>
    if j = k then do
      let a ← readBody k f
      let b ← readBody k x
      return app a b
    else none
  | _ => none

theorem read_pre (e : Term) (k : Nat) : readBody k (pre k e) = some e := by
  induction e generalizing k with
  | var i =>
    by_cases h : i < k
    · simp [pre, h, readBody]
    · simp [pre, h, readBody, show ¬ i+2 < k by omega]
  | lam b ih => simp [pre, readBody, ih]
  | app f x ih jh => simp [pre, readBody, call, ih, jh]

/-- Accept precisely canonical two-handler encodings. -/
@[expose] def unquoteCode (code : Term) : Option Term := do
  let .lam (.lam b) := code | none
  let e ← readBody 0 b
  if rep e = code then some e else none

theorem unquoteCode_rep (e : Term) : unquoteCode (rep e) = some e := by
  simp [unquoteCode, rep, read_pre]

theorem unquoteCode_iff {code e} : unquoteCode code = some e ↔ code = rep e := by
  constructor
  · intro h
    cases code with
    | lam b =>
      cases b with
      | lam t =>
        cases h' : readBody 0 t with
        | none => simp [unquoteCode, h'] at h
        | some a =>
          by_cases eq : rep a = .lam (.lam t)
          · simp [unquoteCode, h', eq] at h
            exact h ▸ eq.symm
          · simp [unquoteCode, h', eq] at h
      | _ => contradiction
    | _ => contradiction
  · rintro rfl
    exact unquoteCode_rep _

theorem rep_injective {e f : Term} (h : rep e = rep f) : e = f := by
  simpa only [unquoteCode_rep, Option.some.injEq] using congrArg unquoteCode h

end Church

namespace Affine

/-- Observe all depths up to and including k, keeping the first normal form. -/
@[expose] def probe (f x : Term) : Nat → Option Term
  | 0 => (specializeAt 0 f x).head?
  | k+1 => match probe f x k with
    | some t => some t
    | none => (specializeAt (k+1) f x).head?

private theorem head_hit {xs : List Term} {t} (h : xs.head? = some t) : t ∈ xs := by
  cases xs <;> simp_all

theorem probe_sound {k f x t} (h : probe f x k = some t) :
    ∃ i, t ∈ specializeAt i f x := by
  induction k with
  | zero => exact ⟨0, head_hit h⟩
  | succ k ih =>
    rw [probe] at h
    split at h
    · rename_i u hu
      cases h
      exact ih hu
    · exact ⟨k+1, head_hit h⟩

theorem probe_stable {k f x t} (h : probe f x k = some t) (n : Nat) :
    probe f x (k+n) = some t := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Nat.add_succ, probe, ih]

theorem probe_complete {k f x t} (g : Ground (.app f x)) (h : t ∈ specializeAt k f x) :
    probe f x k = some t := by
  have step : (specializeAt k f x).head? = some t := by
    cases e : specializeAt k f x with
    | nil => rw [e] at h; contradiction
    | cons u us =>
      have eq := search_unique g (a := u) (k := k) (by rw [e]; exact .head _) h
      rw [eq]; rfl
  cases k with
  | zero => exact step
  | succ k =>
    rw [probe]
    split
    · rename_i u hu
      obtain ⟨i, hi⟩ := probe_sound hu
      rw [search_unique g hi h]
    · exact step

/-- Section 5 on actual Church inputs. A missing answer at k permits further observation. -/
@[expose] def mixAt (k : Nat) (a b : Term) : Option Term := do
  let f ← Church.unquoteCode a
  let x ← Church.unquoteCode b
  return Church.rep (← probe f x k)

/-- Unbounded observable behavior of the Lean machine. -/
@[expose] def Returns (a b out : Term) := ∃ k, mixAt k a b = some out

theorem mix_rep (k : Nat) (f x : Term) :
    mixAt k (Church.rep f) (Church.rep x) = (probe f x k).map Church.rep := by
  simp [mixAt, Church.unquoteCode_rep]
  cases probe f x k <;> rfl

theorem returns_iff {f x out} (g : Ground (.app f x)) :
    Returns (Church.rep f) (Church.rep x) out ↔ ∃ r, Residual f x r ∧ out = Church.rep r := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mix_rep] at hk
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨r, (search_exact _ _ _).mp (probe_sound hr), rfl⟩
  · rintro ⟨r, h, rfl⟩
    obtain ⟨k, hk⟩ := (search_exact _ _ _).mpr h
    exact ⟨k, by rw [mix_rep, probe_complete g hk]; rfl⟩

end Affine

end Papers.jones_optimal_partial_evaluation
