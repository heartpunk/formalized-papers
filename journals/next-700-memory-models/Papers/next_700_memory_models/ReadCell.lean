module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.Linear

public section

namespace Papers.next_700_memory_models.Supported

open Linear

/-- Empty input vacuously passes the old no-abort premise and has no residual split. -/
theorem missing_abort : ¬ ConsumeResOX lookupModel := by
  intro law
  have impossible : ∀ r ok q, Take (fun _ => 0) r [.lit (.nat 0)] [] ok q → False := by
    intro tag ok q h
    cases h with
    | cell add | freed add => have bad := add.2.length_eq; simp at bad
  obtain ⟨q, _, r, _⟩ := law (m := .ox) (o := fun _ => 0) (r := "cell")
    (i := [.lit (.nat 0)]) (θ := fun _ => none) (h := []) (x := FMap.empty)
    (by decide) (fun ok q h => (impossible _ ok q h).elim) rfl (vs := [.nat 0]) rfl
  exact impossible _ _ _ r

/-- Values outside the address type. -/
@[expose] def nonNat (e : Expr) : Condition :=
  ⟨[e], fun xs => ∃ v, xs = [some v] ∧ ∀ n, v ≠ .nat n⟩

/-- LinearMemoryModel.v LCR. Unknown string tags have no Rocq counterpart. -/
inductive ReadCell (o : Oracle) :
    String → List Expr → Symbolic → Bool → Read Symbolic → Prop where
  | found {r i h q} : Take o r i h true q → ReadCell o r i h true q
  | negative {e k h} : (k, none) ∈ h →
      ReadCell o "cell" [e] h false ⟨o, [], h, [], [matchesArgs [e] [k]]⟩
  | positive {e k v h} : (k, some v) ∈ h →
      ReadCell o "freed" [e] h false ⟨o, [], h, [], [matchesArgs [e] [k]]⟩
  | missing {r e h} : ReadCell o r [e] h false
      ⟨o, [.lit (.str "MissingCell"), e], h, [], [absent e h]⟩
  | typeFault {r e h} : ReadCell o r [e] h false
      ⟨o, [.lit (.str "MissingCell"), e], h, [], [nonNat e]⟩
  | length {r i h} : List.length i ≠ 1 → ReadCell o r i h false ⟨o, [], h, [], []⟩
  | unknown {r i h} : r ≠ "cell" → r ≠ "freed" →
      ReadCell o r i h false ⟨o, [], h, [], []⟩

variable {θ : Env} {h : Symbolic} {μ : Heap} {o : Oracle}

/-- Move a matched key to the front. Disjointness rules out repeated keys. -/
theorem extract {k : Expr} {z : Option Expr} (rep : Represents θ μ h) (mem : (k, z) ∈ h) :
    ∃ f n v b, AddCell k z f h ∧ k.eval θ = some (.nat n) ∧ Slot θ z v ∧
      FMap.Union (FMap.single n v) b μ ∧ Represents θ b f := by
  obtain ⟨xs, ys, rfl⟩ := List.append_of_mem mem
  have perm := List.perm_middle (a := (k, z)) (l₁ := xs) (l₂ := ys)
  obtain ⟨n, v, b, hk, hz, j, m⟩ := represents_perm perm rep
  exact ⟨_, _, _, _, ⟨fresh_key m hk j, perm⟩, hk, hz, j, m⟩

/-- A successful or aborting alternative is available for every syntactic input. -/
theorem alternatives (r : String) (i : List Expr) (h : Symbolic) (o : Oracle) :
    ∃ ok q, ReadCell o r i h ok q := by
  by_cases e : i.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp e
    exact ⟨_, _, .missing⟩
  · exact ⟨_, _, .length e⟩

/-- Stronger than mere syntactic coverage. A feasible abort or an actual split. -/
theorem consume {i : List Expr} {vs : List Val} {r : String}
    (rep : Represents θ μ h) (ev : vals θ i = some vs) :
    (∃ q, ReadCell o r i h false q ∧ SatPC θ q.added ∧ Represents θ μ q.mem) ∨
    ∃ q us a b, ReadCell o r i h true q ∧ vals θ q.out = some us ∧ Resource r vs us a ∧
      Represents θ b q.mem ∧ FMap.Union a b μ ∧ SatPC θ q.added := by
  by_cases len : i.length = 1
  case neg => exact .inl ⟨_, .length len, by simp [SatPC], rep⟩
  obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp len
  cases he : e.eval θ with
  | none => simp [vals, List.mapM_cons, he] at ev
  | some v =>
    have eq := ev.symm.trans (vals_single.mpr he)
    cases eq
    by_cases typ : ∃ n, v = .nat n
    case neg =>
      exact .inl ⟨_, .typeFault, satPC_one.mpr
        ⟨v, by simp [nonNat, he], fun n hn => typ ⟨n, hn⟩⟩, rep⟩
    obtain ⟨n, rfl⟩ := typ
    cases hv : μ.get n with
    | none =>
      exact .inl ⟨_, .missing, satPC_one.mpr ((absent_iff rep).mpr ⟨_, he, hv⟩), rep⟩
    | some value =>
      obtain ⟨k, z, mem, hk, _⟩ := binding rep hv
      obtain ⟨f, n', v', b, add, he', slot, j, m⟩ := extract rep mem
      cases hk.symm.trans he'
      have matchPC : SatPC θ [matchesArgs [e] [k]] :=
        satPC_one.mpr (matches_iff.mpr ⟨_, vals_single.mpr he, vals_single.mpr hk⟩)
      by_cases pos : r = "cell"
      · subst r
        cases slot with
        | freed => exact .inl ⟨_, .negative mem, matchPC, rep⟩
        | live ev' =>
          exact .inr ⟨_, _, _, _, .found (.cell add), vals_single.mpr ev', .cell, m, j, matchPC⟩
      by_cases neg : r = "freed"
      · subst r
        cases slot with
        | freed => exact .inr ⟨_, [], _, _, .found (.freed add), rfl, .freed, m, j, matchPC⟩
        | live => exact .inl ⟨_, .positive mem, matchPC, rep⟩
      exact .inl ⟨_, .unknown pos neg, by simp [SatPC], rep⟩

end Papers.next_700_memory_models.Supported
