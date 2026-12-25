module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.Limits

public section

namespace Papers.arxiv_2611_28916.Check.Fresh

open Enc Front Limits

/-- Raw states consumed by the linear solver interface. -/
abbrev Raw := List (String × V) × Heap

/-- No folded predicates in this instance. -/
@[expose] def own : MemoryRel Empty Heap := fun _ p => nomatch p

/-- A finite disjoint heap split, allowing permutations. -/
@[expose] def split : Join Heap :=
  fun a b m => m.Perm (a ++ b) ∧ ∀ i ∈ a.map Prod.fst, i ∉ b.map Prod.fst

/-- Separation with a shared store and no duplicated address across the split. -/
@[expose] def resources : Resources Raw where
  join a b s := a.1 = s.1 ∧ b.1 = s.1 ∧ s.2 = a.2 ++ b.2 ∧
    ∀ i ∈ a.2.map Prod.fst, i ∉ b.2.map Prod.fst
  empty s := s.2 = []
  intro s := ⟨(s.1, []), rfl, rfl, rfl, by simp, by simp⟩
  elim := by
    rintro a b s ⟨h, _, eq, _⟩ hb
    exact Prod.ext h (by simpa [hb] using eq.symm)

/-- A real incoming parameter, surviving a write to the null-initialized local. -/
@[expose] def sig : Signature Heap := ⟨["a"], ["r"], newSig.ret⟩

/-- One logical input and one new cell. No assumption on the old value of the fresh name. -/
@[expose] def contract : Contract Heap :=
  ⟨["i"], fun θ μ => μ = [] ∧ ∃ n, θ "i" = some (.nat n), newContract.post⟩

/-- Internalized A.1 contract. -/
@[expose] def spec := successSpec "make" sig contract

/-- Engine for the recursive-verification rule, without old specifications or lemmas. -/
@[expose] def engine : Engine Env Raw :=
  ⟨resources, insertSpec (fun _ => False) spec, fun _ => False, fun _ => none, .ox⟩

/-- The two store bindings after allocation. -/
@[expose] def output (n p : Nat) : Raw :=
  ([("r", .nat p), ("a", .nat n)], [(p, .null)])

/-- Initial state from the signature. -/
@[expose] def input (n : Nat) : Raw := ([("a", .nat n), ("r", .null)], [])

/-- A path before any result has been chosen. -/
@[expose] def path := image newCell (start resources spec) .ok

theorem entry_iff {θ b} :
    start resources spec θ b ↔ ∃ n, θ "i" = some (.nat n) ∧ b = input n := by
  rw [start, initial]
  constructor
  · rintro ⟨⟨empty, n, hn⟩, vs, hs, store⟩
    change [ "i" ].mapM θ = some vs at hs
    simp [hn] at hs
    subst vs
    exact ⟨n, hn, Prod.ext store empty⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨rfl, n, hn⟩, [.nat n], by simp [contract, hn], rfl⟩

theorem path_iff {θ b} : path θ b ↔ ∃ n p, θ "i" = some (.nat n) ∧ b = output n p := by
  constructor
  · rintro ⟨s, h, _, _, p, _, rfl⟩
    obtain ⟨n, hn, rfl⟩ := entry_iff.mp h
    exact ⟨n, p, hn, rfl⟩
  · rintro ⟨n, p, hn, rfl⟩
    exact ⟨_, entry_iff.mpr ⟨n, hn, rfl⟩, id, rfl, p, by simp [input], rfl⟩

/-- Agreement domains are the contract's declared parameters and the input view's free names. -/
@[expose] def support (q : Contract Heap) (s : State Cells Empty) (i : String) : Prop :=
  s.types i ≠ none ∨ i ∈ (
    q.logical ++ fv s.pc ++ (s.store.flatMap fun b => fv b.2) ++
    (s.mem.flatMap fun b => fv b.1 ++ fv b.2))

/-- Explicit symbolic input. -/
@[expose] def before : State Cells Empty :=
  ⟨[("a", .var "i"), ("r", .lit .null)], by decide, [], [],
    .test (.var "i") .nat, fun _ => none⟩

/-- Explicit symbolic output sharing the address between store and heap. -/
@[expose] def after : State Cells Empty :=
  ⟨[("r", .var "p"), ("a", .var "i")], by decide, [(.var "p", .lit .null)], [],
    .test (.var "p") .nat, fun _ => none⟩

/-- Agreement with the original support and a single model for the entire output. -/
@[expose] def Presents (D : Decl) (q : Contract Heap) (src dst : State Cells Empty)
    (entry u : Path Env Raw) (ret : Return Raw V) (x : Expr) :=
  ∀ θ b, u θ b → ∃ η, (∀ i, support q src i → η i = θ i) ∧
    (∃ s, entry θ s ∧ RepresentsState D (linear D) own split src η s) ∧
    RepresentsState D (linear D) own split dst η b ∧ ret b = eval D η x

/-- The guard tests both the path condition and the full state of every covering view.
This is a semantic interface. It never assumes the returned address is deterministic. -/
@[expose] def guard {D : Decl} {check : Checker} (ok : Reliable D check) : Guard Env Raw where
  keep u := ∀ s : State Cells Empty,
    (∀ θ b, u θ b → ∃ η, RepresentsState D (linear D) own split s η b) →
      check s.types s.pc ≠ .unsat ∧ stateSat check (linear D) .ox s ≠ .unsat
  sound := by
    intro u θ b h s cover
    obtain ⟨η, m⟩ := cover θ b h
    exact ⟨(ok _ _).ox ⟨η, m.1, m.2.1, m.2.2.1⟩,
      state_ox ok (linear_support D).1 ⟨η, b, m⟩⟩

variable {D : Decl} {check : Checker}

theorem Presents.queries {q src dst entry u ret x} (ok : Reliable D check)
    (h : Presents D q src dst entry u ret x) (keep : (guard ok).keep u) :
    stateSat check (linear D) .ox dst ≠ .unsat :=
  (keep dst (by
    intro θ b hb
    obtain ⟨η, _, _, m, _⟩ := h θ b hb
    exact ⟨η, m⟩)).2

/-- Pick the expression once per path, before quantifying over its models.
Require the A.3 obligations for every permitted evaluation. -/
theorem verified {q : Contract Heap} {a : Signature Heap} {name : String}
    {src : State Cells Empty} {returns : Returns Heap} {e : Engine Env Raw} {c : Cmd Env Raw}
    (ok : Reliable D check)
    (body : ∀ k flag u, Exec e c (start e.resources (successSpec name a q)) k flag u →
      (guard ok).keep u → k = .ok ∧
        (∃ x, returns u x) ∧
        ∀ y, returns u y →
          (∃ dst, Presents D q src dst
            (start e.resources (successSpec name a q)) u (fun b => a.ret b.1) y ∧
            entails check dst (.test y .dyn)) ∧
          Discharged e.resources (guard ok) u ((successSpec name a q).post .ok)) :
    Verified e (guard ok) (successSpec name a q) c (fun b => a.ret b.1) := by
  intro k flag u run keep
  obtain ⟨h, ⟨x, hx⟩, all⟩ := body k flag u run keep
  obtain ⟨⟨_, link, proof⟩, post⟩ := all x hx
  refine ⟨h, ?_, post⟩
  intro θ b hb
  obtain ⟨η, _, _, m, eq⟩ := link θ b hb
  obtain ⟨v, hv, _⟩ := membership.mp (entails_sound ok proof m)
  rw [eq, hv]
  rfl

/-- A canonical fresh extension of the logical input. -/
@[expose] def extendInput (n p : Nat) : Env :=
  fun x => if x = "i" then some (.nat n) else if x = "p" then some (.nat p) else none

private theorem output_model (D : Decl) :
    ∀ θ b, path θ b → ∃ η, (∀ i, support contract before i → η i = θ i) ∧
      RepresentsState D (linear D) own split after η b ∧ sig.ret b.1 = eval D η (.var "p") := by
  intro θ b h
  obtain ⟨n, p, hn, rfl⟩ := path_iff.mp h
  refine ⟨extendInput n p, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp [support, contract, before, fv] at hi
    subst i
    exact hn.symm
  · intro x v hv
    unfold extendInput at hv
    split at hv
    · cases hv; exact .dyn .nat
    · split at hv
      · cases hv; exact .dyn .nat
      · contradiction
  · intro x t ht; contradiction
  · exact membership.mpr ⟨.nat p, by rw [eval]; rfl, .nat⟩
  · simp only [after, storeValues, List.map, eval]
    exact .add (.add .empty (.dyn .nat)) (.dyn .nat)
  · refine ⟨[(p, .null)], ?_, .nil⟩
    have hnul : HasType D .null .dyn := .dyn .null
    simp only [linear, after, rowsAt, List.map, eval, ite_eq_left hnul]
    exact .add .empty (by simp) (.dyn .null)
  · rw [eval]; rfl

/-- Agreement also recovers the actual initial store and empty heap in that same model. -/
theorem joint {θ : Env} {b n} (D : Decl) (hn : θ "i" = some (V.nat n)) (h : path θ b) :
    ∃ η, (∀ i, support contract before i → η i = θ i) ∧
      RepresentsState D (linear D) own split before η (input n) ∧
      RepresentsState D (linear D) own split after η b ∧ sig.ret b.1 = eval D η (.var "p") := by
  obtain ⟨η, agree, dst, ret⟩ := output_model D θ b h
  have hi := (agree "i" (by simp [support, contract])).trans hn
  refine ⟨η, agree, ⟨dst.1, fun _ _ h => by contradiction, ?_, ?_, ?_⟩, dst, ret⟩
  · exact membership.mpr ⟨.nat n, by rw [eval]; exact hi, .nat⟩
  · have ht : HasType D .null .dyn := .dyn .null
    simp only [before, storeValues, List.map, eval, ite_eq_left ht, hi]
    exact .add (.add .empty (.dyn .null)) (.dyn .nat)
  · exact ⟨[], .empty, .nil⟩

/-- Each initialized state has a covering model, even for irrelevant ill-typed bindings. -/
theorem initialized (D : Decl) (θ : Env) (s : Raw) (h : start resources spec θ s) :
    ∃ η, (∀ i, support contract before i → η i = θ i) ∧
      RepresentsState D (linear D) own split before η s := by
  obtain ⟨n, hn, rfl⟩ := entry_iff.mp h
  obtain ⟨η, agree, src, _⟩ := joint D hn (b := output n 0) (path_iff.mpr ⟨n, 0, hn, rfl⟩)
  exact ⟨η, agree, src⟩

theorem present (D : Decl) :
    Presents D contract before after (start resources spec) path
      (fun b => sig.ret b.1) (.var "p") := by
  intro θ b h
  obtain ⟨n, _, hn, _⟩ := path_iff.mp h
  obtain ⟨η, agree, src, dst⟩ := joint D hn h
  exact ⟨η, agree, ⟨_, entry_iff.mpr ⟨n, hn, rfl⟩, src⟩, dst⟩

end Papers.arxiv_2611_28916.Check.Fresh
