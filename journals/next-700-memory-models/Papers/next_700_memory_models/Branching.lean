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

namespace Papers.next_700_memory_models

namespace Linear

/-- §6.1. The last strategy is the variant discussed in the paragraph following
the diagram. It checks the match but omits it from the resulting path. -/
inductive Strategy where
  | all | uniqueMatch | cut | forget
  deriving DecidableEq

/-- The four choices for splitting required and retained guards. -/
@[expose] def guards (b : Strategy) (eq : Condition) : Path × Path :=
  match b with
  | .all | .cut => ([], [eq])
  | .uniqueMatch => ([eq], [eq])
  | .forget => ([eq], [])

/-- The first strategy branches over the entire domain. The rest select one
entry angelically and advance the oracle. -/
@[expose] def Select (b : Strategy) (o : Oracle) (h : Symbolic)
    (k v : Expr) (o' : Oracle) : Prop :=
  if b = .all then o' = o
  else choose o h = some (k, some v) ∧ o' = shift o

/-- All displayed successful positive cell reads. In every case the selected cell is
removed. The guard pair determines which branches are checked and which are retained. -/
inductive Branch (b : Strategy) (o : Oracle) (e : Expr) (h : Symbolic) :
    Read Symbolic → Prop where
  | take {k v f o'} : AddCell k (some v) f h → Select b o h k v o' →
      Branch b o e h ⟨o', [v], f, (guards b (matchesArgs [e] [k])).1,
        (guards b (matchesArgs [e] [k])).2⟩

/-- The three displayed choices preserve enough information for UX reconstruction.
The first component of the implication guard is recovered along with the input heap. -/
theorem branch_ux {b : Strategy} {o : Oracle} {e : Expr} {h : Symbolic} {q : Read Symbolic}
    {θ : Env} {i u : List Val} {x y w : Heap}
    (ok : b ≠ .forget) (branch : Branch b o e h q) (hi : vals θ [e] = some i)
    (hu : vals θ q.out = some u) (hp : SatPC θ q.added) (rep : Represents θ y q.mem)
    (res : Resource "cell" i u x) (j : FMap.Union x y w) :
    SatPC θ q.required ∧ Represents θ w h := by
  cases branch with
  | @take k v f o' add _ =>
    have eq : SatPC θ [matchesArgs [e] [k]] := by
      cases b with
      | forget => exact (ok rfl).elim
      | all | uniqueMatch | cut => exact hp
    refine ⟨?_, ?_⟩
    · cases b with
      | all | cut => simp [guards, SatPC]
      | uniqueMatch | forget => exact eq
    · exact (take_ux (m := .ux) (o := o) (Take.cell add) hi hu eq rep res j).2

/-- The two literal cells in the branching example. -/
@[expose] def address (n : Nat) : Expr := .lit (.nat n)

/-- The symbolic two-cell heap. -/
@[expose] def two : Symbolic :=
  [(address 1, some (address 1)), (address 2, some (address 1))]

/-- An interpretation in which x is a concrete address. -/
@[expose] def atX (n : Nat) : Env := fun x => if x = "x" then some (.nat n) else none

/-- Match the unknown address against one candidate. -/
@[expose] def matchAt (k : Nat) : Condition := matchesArgs [.var "x"] [address k]

/-- The guard reduces to ordinary address equality. -/
theorem match_at_iff (k n : Nat) : (matchAt k).holds (atX n) ↔ n = k := by
  simp [matchAt, matches_iff, vals, Expr.eval, atX, address]
  exact eq_comm

/-- The unrestricted strategy has both branches. Each frame consists of the other cell. -/
theorem both_branches (o : Oracle) :
    Branch .all o (.var "x") two
      ⟨o, [address 1], [(address 2, some (address 1))], [], [matchAt 1]⟩ ∧
    Branch .all o (.var "x") two
      ⟨o, [address 1], [(address 1, some (address 1))], [], [matchAt 2]⟩ := by
  constructor
  · exact .take (k := address 1) ⟨by simp [address], List.Perm.refl _⟩ rfl
  · exact .take (k := address 2) ⟨by simp [address], List.Perm.swap _ _ []⟩ rfl

/-- Neither single equality is implied by 1 ≤ x ≤ 2. A cut selecting the first
address loses the second, even though the union of both branches covers the interval. -/
theorem branch_coverage :
    (∀ n, 1 ≤ n → n ≤ 2 → (matchAt 1).holds (atX n) ∨ (matchAt 2).holds (atX n)) ∧
    (¬ ∀ n, 1 ≤ n → n ≤ 2 → (matchAt 1).holds (atX n)) ∧
    (¬ ∀ n, 1 ≤ n → n ≤ 2 → (matchAt 2).holds (atX n)) := by
  simp only [match_at_iff]
  exact ⟨fun n _ _ => by omega, fun h => by have := h 2 (by decide) (by decide); omega,
    fun h => by have := h 1 (by decide) (by decide); omega⟩

/-- Omitting the equality from the output guard loses the UX implication in IProp. 4. -/
theorem forgetting_guard :
    let g := guards .forget (matchAt 1)
    SatPC (atX 2) g.2 ∧ ¬ SatPC (atX 2) g.1 := by
  exact ⟨by simp [guards, SatPC], fun h =>
    (by decide : (2 : Nat) ≠ 1) ((match_at_iff 1 2).mp (satPC_one.mp h))⟩

/-- Fig. 3. The successful mutate branch records that the old contents were defined.
The replacement key is the selected symbolic key, independent of the query syntax. -/
inductive Mutate (e v : Expr) (h : Symbolic) : Symbolic → Path → Prop where
  | write {k old f h'} : AddCell k (some old) f h → AddCell k (some v) f h' →
      Mutate e v h h' [matchesArgs [e] [k], defined [old]]

/-- Why the old-value conjunct is necessary for backwards reasoning. -/
theorem old_value_guard (θ : Env) :
    SatPC θ [matchesArgs [address 1] [address 1]] ∧
    ¬ SatPC θ [matchesArgs [address 1] [address 1], defined [.fail]] := by
  refine ⟨satPC_one.mpr (matches_iff.mpr ⟨[.nat 1], rfl, rfl⟩), fun h => ?_⟩
  obtain ⟨_, bad⟩ := defined_iff.mp (h (defined [.fail]) (by simp))
  cases bad

/-- With no negative cell, freeing the sole cell returns empty. The same-address frame
then fits the final heap but no initial heap, contradicting UX framing. -/
theorem no_negative_frame (k : Nat) (v : Val) :
    let a := FMap.single k v
    FMap.Union .empty a a ∧ ¬ ∃ w, FMap.Union a a w := by
  intro a
  refine ⟨(FMap.pcm Nat Val).unit a, ?_⟩
  rintro ⟨w, j⟩
  rcases j k with ⟨h, _⟩ | ⟨h, _⟩ <;> cases (FMap.get_put _ _ _).symm.trans h

end Linear

end Papers.next_700_memory_models
