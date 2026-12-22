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

public import Papers.next_700_memory_models.Blocks

public section

namespace Papers.next_700_memory_models

/-- Symbolic block-offset memory, §6.3. -/
abbrev SymbolicBlocks := BlockHeap Expr Expr

/-- The freshly allocated array contains exactly the offsets below the bound. -/
@[expose] def nulls (n : Nat) : FMap Nat Val where
  get k := if k < n then some .null else none
  finite := by
    refine ⟨List.range n, fun k hk => List.mem_range.mpr ?_⟩
    exact Classical.byContradiction fun bad => hk (ite_eq_right bad)

/-- §6.3. Successful allocation of a complete block at a fresh address. -/
@[expose] def New (μ : BlockHeap Nat Val) (n k : Nat) (μ' : BlockHeap Nat Val) : Prop :=
  μ.get k = none ∧ μ' = μ.put k (some ⟨nulls n, some n⟩)

/-- §6.3. A complete block has all its in-bound cells and no others.
For a well-formed bounded block this is the cardinality test in the free rule. -/
@[expose] def Free (μ : BlockHeap Nat Val) (k : Nat) (μ' : BlockHeap Nat Val) : Prop :=
  ∃ cells n, μ.get k = some (some ⟨cells, some n⟩) ∧
    (∀ i, cells.get i ≠ none ↔ i < n) ∧ μ' = μ.put k none

/-- Allocation followed by deallocation leaves a distinguished deallocation marker. -/
theorem free_after_new {μ μ' : BlockHeap Nat Val} {n k : Nat} (h : New μ n k μ') :
    Free μ' k (μ'.put k none) ∧ (μ'.put k none).get k = some none := by
  obtain ⟨_, rfl⟩ := h
  refine ⟨⟨nulls n, n, FMap.get_put _ _ _, ?_, rfl⟩, FMap.get_put _ _ _⟩
  intro i
  by_cases hi : i < n <;> simp [nulls, hi]

/-- The three individual resource assertions of §6.3. -/
inductive BlockResource : String → List Val → List Val → BlockHeap Nat Val → Prop where
  | cell {k i v} : BlockResource "cell" [.nat k, .nat i] [v]
      (FMap.single k (some ⟨FMap.single i v, none⟩))
  | bound {k n} : BlockResource "Bound" [.nat k] [.nat n]
      (FMap.single k (some ⟨.empty, some n⟩))
  | freed {k} : BlockResource "freed" [.nat k] [] (FMap.single k none)

/-- The prohibited empty unbounded block would compose even with a fresh complete
allocation at the same identifier. The input framing that allocates it is impossible. -/
theorem empty_block_witness (n : Nat) :
    let b : Block Nat Val := ⟨nulls n, some n⟩
    let e : Block Nat Val := ⟨.empty, none⟩
    ¬ e.WF ∧ b.Join e b ∧ ∀ μ', ¬ New (FMap.single 0 (some e)) n 0 μ' := by
  intro b e
  refine ⟨fun h => h.2.elim (fun p => p rfl) (fun p => p rfl),
    ⟨fun _ => Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
      fun _ _ _ h => (by cases h), fun _ _ h => (h rfl).elim⟩, ?_⟩
  intro μ' h
  cases (FMap.get_put _ _ _).symm.trans h.1

namespace Figure4

/-- The second block, parameterized by the first cell's contents. -/
@[expose] def partialBlock (v : Nat) : Block Nat Val :=
  ⟨(FMap.single 1 (.nat v)).put 2 (.bool false), none⟩

/-- The frame fills in the missing offsets and supplies the bound. -/
@[expose] def extra : Block Nat Val :=
  ⟨(FMap.single 0 (.nat 1)).put 3 (.nat 0), some 4⟩

/-- The composition shown in the text, parameterized by the same cell. -/
@[expose] def together (v : Nat) : Block Nat Val :=
  ⟨((partialBlock v).cells.put 0 (.nat 1)).put 3 (.nat 0), some 4⟩

/-- The left display has 2 at offset 1, the picture and the resource list have 3.
No composition at a different offset can change this value. -/
theorem different : partialBlock 2 ≠ partialBlock 3 ∧ together 2 ≠ together 3 := by
  constructor <;> intro h <;> cases congrArg (fun b => b.cells.get 1) h

/-- The indicated frame composes for either reading of the figure. -/
theorem compose (v : Nat) : (partialBlock v).Join extra (together v) := by
  refine ⟨?_, Or.inl ⟨rfl, rfl⟩, ?_, fun _ _ _ h => by cases h⟩
  · intro k
    by_cases h₀ : k = 0
    · subst k; exact Or.inl ⟨rfl, rfl⟩
    by_cases h₃ : k = 3
    · subst k; exact Or.inl ⟨rfl, rfl⟩
    right
    simp [extra, together, FMap.single, FMap.put, FMap.empty, h₀, h₃]
  · intro k n hk hn
    cases hn
    by_cases h₁ : k = 1
    · subst k; decide
    by_cases h₂ : k = 2
    · subst k; decide
    exact (hk (by simp [partialBlock, FMap.single, FMap.put, FMap.empty, h₁, h₂])).elim

/-- The rejected frame overlaps at offset 1 and bounds out offset 2. -/
theorem conflict (v : Nat) :
    let bad : Block Nat Val := ⟨FMap.single 1 (.nat 12), some 2⟩
    (¬ ∃ c, (partialBlock v).Join bad c) ∧ ¬ Block.Within (partialBlock v).cells bad.bound := by
  intro bad
  constructor
  · rintro ⟨c, h⟩
    rcases h.1 1 with ⟨eq, _⟩ | ⟨eq, _⟩ <;> cases eq
  · intro h
    exact Nat.lt_irrefl _ (h 2 2 (by intro bad; cases bad) rfl)

end Figure4

namespace Objects

/-- §6.4. Each object may own a domain, independently of its field cells. -/
structure Object (K V : Type) where
  /-- Field values and explicit negative cells. -/
  cells : FMap K (Option V)
  /-- Owned object domain, when present. -/
  domain : Option (K → Prop)

/-- Unlike a block, an object cannot be deallocated. -/
abbrev Heap := FMap Nat (Object String Val)

/-- Symbolic lifting replaces addresses, keys and values by logical expressions. -/
abbrev Symbolic := FMap Expr (Object Expr Expr)

/-- An owned domain contains all recorded properties, including negative cells. -/
@[expose] def WF (b : Object String Val) : Prop :=
  (∀ d, b.domain = some d → ∀ k, b.cells.get k ≠ none → d k) ∧
    (b.cells ≠ .empty ∨ b.domain ≠ none)

/-- A negative cell produces undefined. With no owned cell the lookup needs either
an excluding domain witness or another resource. -/
inductive Lookup (b : Object String Val) (k : String) : Outcome → Option Val → Prop where
  | read {v} : b.cells.get k = some v → Lookup b k .ok v
  | outside {d} : b.domain = some d → ¬ d k → Lookup b k .ok none
  | missing : b.cells.get k = none → (∀ d, b.domain = some d → d k) →
      Lookup b k .miss none

/-- Create a fresh object owning its initially empty domain. -/
@[expose] def NewObject (μ : Heap) (n : Nat) (μ' : Heap) : Prop :=
  μ.get n = none ∧ μ' = μ.put n ⟨.empty, some (fun _ => False)⟩

/-- Updating a field records its key in the domain when that domain is owned. -/
@[expose] def mutate (b : Object String Val) (k : String) (v : Val) : Object String Val :=
  ⟨b.cells.put k (some v), b.domain.map (fun d x => x = k ∨ d x)⟩

/-- The previous translation could put a negative cell outside the owned domain. -/
@[expose] def unchecked (b : Object String Val) (k : String) : Object String Val :=
  {b with cells := b.cells.put k none}

/-- The object allocated by newObj. -/
@[expose] def fresh : Object String Val := ⟨.empty, some (fun _ => False)⟩

theorem fresh_wf : WF fresh := by
  refine ⟨?_, .inr (by decide)⟩
  intro d h k ne
  exact (ne rfl).elim

theorem broken (k : String) : ¬ WF (unchecked fresh k) := by
  intro h
  exact h.1 _ rfl k (by rw [unchecked, FMap.get_put]; simp)

/-- §6.4 requires an explicit negative cell. Extend any owned domain as in mutate. -/
@[expose] def deleteField (b : Object String Val) (k : String) : Object String Val :=
  ⟨b.cells.put k none, b.domain.map (fun d x => x = k ∨ d x)⟩

/-- Without an owned cell or proof of absence deletion misses. -/
inductive Delete (b : Object String Val) (k : String) :
    Outcome → Object String Val → Prop where
  | owned {v} : b.cells.get k = some v → Delete b k .ok (deleteField b k)
  | excluded {d} : b.domain = some d → ¬ d k → Delete b k .ok (deleteField b k)
  | unknown : Lookup b k .miss none → Delete b k .miss b

theorem delete_wf {b : Object String Val} (wf : WF b) (k : String) :
    WF (deleteField b k) := by
  constructor
  · intro d hd x hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
    by_cases e : x = k
    · exact Or.inl e
    · exact Or.inr (wf.1 a ha x (by
        rw [deleteField, FMap.get_other _ _ e] at hx
        exact hx))
  · left
    intro h
    have eq := congrArg (fun m : FMap String (Option Val) => m.get k) h
    rw [deleteField, FMap.get_put] at eq
    cases eq

theorem fresh_delete (k : String) :
    Delete fresh k .ok (deleteField fresh k) ∧ WF (deleteField fresh k) :=
  ⟨.excluded rfl id, delete_wf fresh_wf k⟩

theorem after_delete {b b' : Object String Val} {k : String} (wf : WF b)
    (step : Delete b k .ok b') :
    WF b' ∧ Lookup b' k .ok none ∧ ¬ Lookup b' k .miss none := by
  have eq : b' = deleteField b k := by cases step <;> rfl
  subst b'
  refine ⟨delete_wf wf k, .read (FMap.get_put _ _ _), ?_⟩
  intro h
  cases h with
  | missing he _ => cases (FMap.get_put _ _ _).symm.trans he

/-- The fresh-object rule really supplies the object in the counterexample. -/
theorem new_delete {μ n μ'} (created : NewObject μ n μ') (k : String) :
    μ'.get n = some fresh ∧ Delete fresh k .ok (deleteField fresh k) ∧
      WF (deleteField fresh k) := by
  rw [created.2]
  exact ⟨FMap.get_put _ _ _, fresh_delete k⟩

theorem owned_delete (k : String) (v : Val) :
    Delete (mutate fresh k v) k .ok (deleteField (mutate fresh k v) k) :=
  .owned (FMap.get_put _ _ _)

theorem unknown_delete {b : Object String Val} {k : String}
    (miss : Lookup b k .miss none) :
    Delete b k .miss b ∧ ∀ b', ¬ Delete b k .ok b' := by
  refine ⟨.unknown miss, ?_⟩
  intro b' step
  cases miss with
  | missing h d =>
    cases step with
    | owned v => cases h.symm.trans v
    | excluded eq bad => exact bad (d _ eq)

end Objects

end Papers.next_700_memory_models
