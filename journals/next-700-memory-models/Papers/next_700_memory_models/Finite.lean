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

public import Papers.next_700_memory_models.Model

public section

namespace Papers.next_700_memory_models

/-- A partial map with finite support. Absence is distinct from a stored negative cell. -/
structure FMap (K V : Type) where
  /-- Optional binding at each key. -/
  get : K → Option V
  finite : ∃ keys : List K, ∀ k, get k ≠ none → k ∈ keys

namespace FMap

variable {K V : Type}

/-- Finite maps are determined by their lookups. -/
theorem ext {m n : FMap K V} (h : ∀ k, m.get k = n.get k) : m = n := by
  cases m
  cases n
  congr
  exact funext h

/-- Empty map. -/
@[expose] def empty : FMap K V :=
  ⟨fun _ => none, [], fun _ h => (h rfl).elim⟩

/-- Insert or replace one binding. -/
@[expose] def put [DecidableEq K] (m : FMap K V) (k : K) (v : V) : FMap K V where
  get x := if x = k then some v else m.get x
  finite := by
    obtain ⟨keys, h⟩ := m.finite
    refine ⟨k :: keys, fun x hx => ?_⟩
    by_cases eq : x = k
    · exact List.mem_cons.mpr (.inl eq)
    · rw [ite_eq_right eq] at hx
      exact List.mem_cons.mpr (.inr (h x hx))

/-- Map containing a single binding. -/
@[expose] def single [DecidableEq K] (k : K) (v : V) : FMap K V := empty.put k v

/-- Reading the updated address returns the new value. -/
theorem get_put [DecidableEq K] (m : FMap K V) (k : K) (v : V) :
    (m.put k v).get k = some v := ite_eq_left rfl

/-- Other addresses are unchanged. -/
theorem get_other [DecidableEq K] (m : FMap K V) {k x : K} (v : V) (h : x ≠ k) :
    (m.put k v).get x = m.get x := ite_eq_right h

/-- Extend with the second map wherever the first map is absent. -/
@[expose] def overlay (m n : FMap K V) : FMap K V where
  get k := (m.get k).or (n.get k)
  finite := by
    obtain ⟨u, hu⟩ := m.finite
    obtain ⟨v, hv⟩ := n.finite
    refine ⟨u ++ v, fun x hx => ?_⟩
    by_cases e : m.get x = none
    · rw [e] at hx
      exact List.mem_append_right _ (hv x hx)
    · exact List.mem_append_left _ (hu x e)

/-- Pointwise disjoint union, where the two empty alternatives coincide. -/
@[expose] def Split (a b c : Option V) : Prop :=
  (a = none ∧ c = b) ∨ (b = none ∧ c = a)

/-- Disjoint union of finite maps. -/
@[expose] def Union (a b c : FMap K V) : Prop := ∀ k, Split (a.get k) (b.get k) (c.get k)

/-- IProp. 1 for the running example, independently of the payload type. -/
@[expose] def pcm (K V : Type) : PCM (FMap K V) where
  emp := empty
  join := Union
  unit _ _ := Or.inl ⟨rfl, rfl⟩
  comm h k := Or.symm (h k)
  unique h h' := by
    apply ext
    intro k
    rcases h k with ⟨ha, hc⟩ | ⟨hb, hc⟩ <;>
      rcases h' k with ⟨ha', hd⟩ | ⟨hb', hd⟩ <;> simp_all
  assoc := by
    intro a b c ab abc h j
    refine ⟨overlay b c, ?_, ?_⟩
    · intro k
      specialize h k
      specialize j k
      simp only [Split, overlay] at h j ⊢
      rcases h with ⟨ha, he⟩ | ⟨hb, he⟩
      · rcases j with ⟨he', hj⟩ | ⟨hc, hj⟩
        · rw [← he, he']
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hc, by rw [hc]; cases b.get k <;> rfl⟩
      · rw [hb]
        exact Or.inl ⟨rfl, rfl⟩
    · intro k
      specialize h k
      specialize j k
      simp only [Split, overlay] at h j ⊢
      rcases h with ⟨ha, he⟩ | ⟨hb, he⟩
      · left
        refine ⟨ha, ?_⟩
        rw [← he]
        rcases j with ⟨he', hj⟩ | ⟨hc, hj⟩
        · rw [he', hj]; rfl
        · rw [hc, hj]; cases ab.get k <;> rfl
      · rw [hb, ← he]
        exact j

end FMap

end Papers.next_700_memory_models
