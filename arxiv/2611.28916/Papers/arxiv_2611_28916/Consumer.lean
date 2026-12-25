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

public import Papers.arxiv_2611_28916.Allocation

public section

namespace Papers.arxiv_2611_28916.Check.Fresh
open Enc Limits Front

variable {D : Decl}

/-- Call the verified function with the same parameter and initialized local.
Restore the caller's parameter and expose only the returned pointer. -/
@[expose] def call : Site Env Raw where
  spec := spec
  enter s := s
  args θ _ := θ
  leave s _ t := (("r", (sig.ret t.1).getD .null) ::
    s.1.filter (fun kv => kv.1 != "r"), t.2)

theorem call_ready : Ready engine (start resources spec) call :=
  ⟨Or.inr rfl, fun _ _ h => initial.mp h, fun h => by contradiction⟩

theorem call_path :
    summarize (start resources spec) call .ok = path := by
  funext θ b
  apply propext
  rw [path_iff]
  constructor
  · rintro ⟨s, t, h, ⟨_, v, ret, _, p, eq, heap⟩, rfl⟩
    obtain ⟨n, hn, rfl⟩ := entry_iff.mp h
    change v = .nat p at eq
    change sig.ret t.1 = some v at ret
    change t.2 = [(p, .null)] at heap
    refine ⟨n, p, hn, ?_⟩
    simp only [call, ret, heap, eq]
    rfl
  · rintro ⟨n, p, hn, rfl⟩
    exact ⟨input n, output n p, entry_iff.mpr ⟨_, hn, rfl⟩,
      ⟨rfl, .nat p, rfl, rfl, p, rfl, rfl⟩, rfl⟩

/-- One summary, including both fresh choices at every original argument. -/
theorem call_queries (hd : Good D) (n : Nat) :
    Exec engine (.call call) (start resources spec) .ok false path ∧
    path (extendInput n 37) (output n 0) ∧ path (extendInput n 37) (output n 1) ∧
    Presents D contract before after (start resources spec) path
      (fun b => sig.ret b.1) (.var "p") ∧
    entails (test D) after (.test (.var "p") .dyn) := by
  obtain ⟨a, b, _, h⟩ := two_results hd n
  exact ⟨call_path ▸ (Exec.call call_ready (.inl rfl)), a, b, present D, h⟩

/-- Body and call both have concrete runs for every model of the summary.
No postcondition realizability premise is used. -/
theorem replay {γ : Impl Env Raw} (found : γ "make" = some (.prim newCell))
    {θ b} (h : path θ b) :
    ∃ s, spec.pre θ s ∧ Run γ none s (.prim newCell) .ok b ∧
      Run γ none s (.call call) .ok b := by
  obtain ⟨n, p, hn, rfl⟩ := path_iff.mp h
  have r : Run γ none (input n) (.prim newCell) .ok (output n p) :=
    .prim ⟨rfl, p, by simp [input], rfl⟩
  exact ⟨input n, initial.mp (entry_iff.mpr ⟨_, hn, rfl⟩), r,
    Run.call (s := input n) (f := call) (q := output n p) .plain found r⟩

/-- The actual typed allocation instruction. -/
@[expose] def instruction (D : Decl) :=
  Linear.allocate (D := D) "r" (.lit (natV 1))

/-- Typed entry with the same parameter and initialized local as sig. -/
@[expose] def beginState (D : Decl) (n : Nat) : Linear.State D :=
  (Linear.entry sig.params sig.locals [natV n], Linear.emptyMem D)

/-- Typed output retains the shadowed local. -/
@[expose] def finish (D : Decl) (n p : Nat) : Linear.State D :=
  Linear.put ((beginState D n).1, (Linear.emptyMem D).alloc p 1) "r" (natV p)

theorem steps {n k t} :
    (instruction D).step (beginState D n) k t ↔ k = .ok ∧ ∃ p, t = finish D n p := by
  constructor
  · rintro ⟨p, h, _⟩
    exact ⟨h.1, p, h.2⟩
  · rintro ⟨rfl, p, rfl⟩
    exact ⟨p, ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩

/-- Erase values and remove the overwritten r, retaining every other binding. -/
@[expose] def flatten (s : Linear.Store D) : List (String × V) :=
  match s with
  | [] => []
  | (x, v) :: tail => (x, v.val) ::
      ((tail.filter (fun kv => kv.1 != x)).map fun kv => (kv.1, kv.2.val))

theorem bridge (n p : Nat) :
    flatten (beginState D n).1 = (input n).1 ∧
    flatten (finish D n p).1 = (output n p).1 ∧
    (finish D n p).2 = Linear.decode D (output n p).2 ∧
    ∀ x, ((finish D n p).1.lookup x).map Subtype.val = (output n p).1.lookup x := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · apply Linear.Mem.ext
    intro i
    have e : Data.checked D .null = some (nullV (D := D)) := Data.checked_val nullV
    change (if p ≤ i ∧ i < p + 1 then some nullV else none) =
      (Linear.decode D [(p, .null)]).get i
    rw [Linear.decode, Linear.decode, Linear.Mem.set, e]
    by_cases h : i = p
    · subst i; simp
    · simp [h, show ¬ (p ≤ i ∧ i < p+1) by omega, Linear.emptyMem]
  · intro x
    change (([("r", natV p), ("a", natV n), ("r", nullV)] :
      Linear.Store D).lookup x).map Subtype.val = _
    by_cases h : x = "r"
    · subst x; rfl
    · by_cases a : x = "a"
      · subst x; rfl
      · simp [output, List.lookup, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr a]

/-- The raw post used here is obtained from the encoded checker and recursive verification.
The concrete heap is decoded from that post and the visible return is read from the typed store. -/
theorem typed_client (hd : Good D) {n k t}
    (step : (instruction D).step (beginState D n) k t) :
    k = .ok ∧ ∃ p, (t.1.lookup "r").map Subtype.val = some (.nat p) ∧
      t.2 = Linear.decode D [(p, .null)] ∧
      contract.post k (extendInput n 37) (.nat p, (output n p).2) := by
  obtain ⟨rfl, p, rfl⟩ := steps.mp step
  let γ : Impl Env Raw := fun _ => some (.prim newCell)
  have valid := recursive_verification (Γ := fun _ => False) (γ := γ)
    (fun _ h => h.elim) (by rfl) (e := engine) (f := spec) rfl
    (fun _ h => False.elim h) (Fresh.checked hd)
  obtain ⟨c, hc, sl⟩ := valid spec (Or.inr rfl)
  cases hc
  have h : path (extendInput n 37) (output n p) := path_iff.mpr ⟨n, p, rfl, rfl⟩
  obtain ⟨s, pre, run, _⟩ := replay (γ := γ) rfl h
  obtain ⟨_, _, v, eq, post⟩ := sl _ _ _ _ pre run
  have ret := (bridge (D := D) n p).2.2.2 "r"
  change some (V.nat p) = some v at eq
  cases eq
  exact ⟨rfl, p, ret, (bridge n p).2.2.1, post⟩

end Papers.arxiv_2611_28916.Check.Fresh
