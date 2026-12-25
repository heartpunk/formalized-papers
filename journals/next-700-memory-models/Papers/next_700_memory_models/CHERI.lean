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

namespace CHERI

/-- Figure 5. Permissions other than those tested by Figure 7 remain abstract. -/
structure Cap where
  /-- Block identifier. -/
  blo : Nat
  /-- Current offset. -/
  off : Nat
  /-- First permitted offset. -/
  base : Nat
  /-- Length of the authorized region. -/
  len : Nat
  /-- Permission to store data. -/
  store : Bool
  /-- Permission to store a tagged capability. -/
  storeCap : Bool
  /-- Remaining permission bits indexed by name. -/
  other : String → Bool
  /-- Validity bit. -/
  tag : Bool

/-- Byte number within a capability, with the fragment's tag stored in `cap.tag`. -/
structure Frag where
  /-- Fragment payload including its individual tag bit. -/
  cap : Cap
  /-- Zero-based index in the capability representation. -/
  nth : Nat

/-- Ordinary values and capability fragments share a block. -/
abbrev Byte := Sum Val Frag

/-- Figure 5. A separate register file and a block-offset memory. -/
structure Mem where
  /-- Capability registers. -/
  regs : FMap Nat Cap
  /-- Memory addressed by block and offset. -/
  heap : BlockHeap Nat Byte

/-- The fragment well-formedness test also applies to isolated resources. -/
@[expose] def Aligned (width off : Nat) (f : Frag) : Prop :=
  (f.cap.tag = true → off % width = f.nth) ∧ f.nth < width

/-- Register resource on page 373:22. -/
@[expose] def Reg (m : Mem) (r : Nat) (c : Cap) : Prop :=
  m = ⟨FMap.single r c, FMap.empty⟩

/-- Singleton capability fragment without a bound resource. -/
@[expose] def fragment (b off : Nat) (f : Frag) : Mem :=
  ⟨FMap.empty, FMap.single b (some ⟨FMap.single off (.inr f), none⟩)⟩

/-- Satisfaction of the capability-fragment assertion on page 373:22. -/
@[expose] def Points (width : Nat) (m : Mem) (b off : Nat) (f : Frag) : Prop :=
  m = fragment b off f ∧ Aligned width off f

/-- Figure 6, left block. Its second byte may hold fragment one at either tag. -/
theorem second (w b : Nat) (c : Cap) (hw : 1 < w) :
    Points w (fragment b 1 ⟨c, 1⟩) b 1 ⟨c, 1⟩ :=
  ⟨rfl, fun _ => Nat.mod_eq_of_lt hw, hw⟩

/-- Replacing fragment one by a tagged fragment four makes the assertion unsatisfiable. -/
theorem misplaced (w b : Nat) (c : Cap) (tag : c.tag = true) (m : Mem) :
    ¬ Points w m b 1 ⟨c, 4⟩ := by
  rintro ⟨_, h, hi⟩
  have hw : 4 < w := hi
  have eq : 1 % w = 4 := h tag
  rw [Nat.mod_eq_of_lt (by omega : 1 < w)] at eq
  contradiction

/-- A capability has a valid tag exactly when every constituent tag is set. -/
@[expose] def Tagged (w : Nat) (bytes : FMap Nat Byte) (off : Nat) : Prop :=
  ∀ i, i < w → ∃ f : Frag, bytes.get (off + i) = some (.inr f) ∧ f.cap.tag = true

/-- The helper in Figure 7 writes successive byte fragments. -/
@[expose] def write (bytes : FMap Nat Byte) (off : Nat) (c : Cap) :
    Nat → FMap Nat Byte
  | 0 => bytes
  | n + 1 => (write bytes off c n).put (off + n) (.inr ⟨c, n⟩)

/-- Figure 7. Natural numbers index registers, so register typing is implicit.
This judgment represents just the ok branch with empty return vector. -/
inductive StoreCap (w : Nat) (m : Mem) (rs rd : Nat) : Mem → Prop where
  | ok {s d : Cap} {bytes : FMap Nat Byte} {limit : Nat} :
      m.regs.get rs = some s → s.tag = true → s.store = true →
      m.regs.get rd = some d → (s.storeCap = true ∨ d.tag = false) →
      s.off + w ≤ s.base + s.len → s.off ≥ s.base → s.off % w = 0 →
      m.heap.get s.blo = some (some ⟨bytes, some limit⟩) →
      s.off + w ≤ limit → (∀ i, i < w → (bytes.get (s.off + i)).isSome) →
      StoreCap w m rs rd
        ⟨m.regs, m.heap.put s.blo (some ⟨write bytes s.off d w, some limit⟩)⟩


/-- Combined memory well-formedness. -/
@[expose] def WF (w : Nat) (m : Mem) : Prop :=
  BlockHeap.WF m.heap ∧ ∀ b blk off f, m.heap.get b = some (some blk) →
    blk.cells.get off = some (.inr f) → Aligned w off f

/-- The register file and heap split independently. -/
@[expose] def Join (a b c : Mem) : Prop :=
  FMap.Union a.regs b.regs c.regs ∧ BlockHeap.Join a.heap b.heap c.heap

/-- Iterated separating conjunction from the end of §6.5, for the first n fragments. -/
@[expose] def Pieces (w b off : Nat) (d : Cap) : Nat → Mem → Prop
  | 0, m => m = ⟨FMap.empty, FMap.empty⟩
  | n + 1, m => ∃ a r, Join a r m ∧ Pieces w b off d n a ∧ Points w r b (off+n) ⟨d, n⟩

/-- The full-capability resource carries exactly w fragments. -/
@[expose] def Full (w : Nat) (m : Mem) (b off : Nat) (d : Cap) : Prop :=
  Pieces w b off d w m

/-- Extract each of the fragment guards from the separating conjunction. -/
theorem pieces_aligned {w b off n : Nat} {m : Mem} {d : Cap}
    (h : Pieces w b off d n m) : ∀ i, i < n → Aligned w (off + i) ⟨d, i⟩ := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, _, _, ha, _, hr⟩ := h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih ha i lt
    · exact hr

/-- A tagged full-capability assertion at a positive width forces base alignment. -/
theorem base_aligned {w b off : Nat} {m : Mem} {d : Cap} (hw : 0 < w)
    (h : Full w m b off d) (tag : d.tag = true) : off % w = 0 :=
  (pieces_aligned h 0 hw).1 tag


/-- All overwritten positions contain the right fragment, in the right order. -/
theorem write_get (bytes : FMap Nat Byte) (off : Nat) (c : Cap)
    (w i : Nat) (hi : i < w) :
    (write bytes off c w).get (off + i) = some (.inr ⟨c, i⟩) := by
  induction w with
  | zero => omega
  | succ n ih =>
    rw [write]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · rw [FMap.get_other _ _ (by omega)]
      exact ih lt
    · exact FMap.get_put _ _ _

/-- The store helper only changes the destination range. -/
theorem write_other (bytes : FMap Nat Byte) (off : Nat) (c : Cap)
    (w j : Nat) (outside : j < off ∨ off + w ≤ j) :
    (write bytes off c w).get j = bytes.get j := by
  induction w with
  | zero => rfl
  | succ n ih =>
    rw [write, FMap.get_other _ _ (by omega)]
    exact ih (by omega)

/-- A stored capability has the fragment tags of its source, provided the width is positive. -/
theorem write_tag (bytes : FMap Nat Byte) (off : Nat) (c : Cap) (w : Nat) (hw : 0 < w) :
    Tagged w (write bytes off c w) off ↔ c.tag = true := by
  constructor
  · intro h
    obtain ⟨f, hf, ht⟩ := h 0 hw
    rw [write_get _ _ _ _ _ hw] at hf
    cases hf
    exact ht
  · intro h i hi
    exact ⟨⟨c, i⟩, write_get _ _ _ _ _ hi, h⟩

/-- The alignment check for a store discharges each fragment guard, including tagged data. -/
theorem aligned_at (w off i : Nat) (c : Cap) (ha : off % w = 0) (hi : i < w) :
    Aligned w (off + i) ⟨c, i⟩ := by
  refine ⟨fun _ => ?_, hi⟩
  rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]

/-- The successful action places the value of rd in a contiguous, aligned region
of the selected block and preserves both its bound and the register file. -/
theorem store_layout {w rs rd : Nat} {m m' : Mem} (r : StoreCap w m rs rd m') :
    m'.regs = m.regs ∧ ∃ s d bytes limit,
      m.regs.get rs = some s ∧ m.regs.get rd = some d ∧
      m.heap.get s.blo = some (some ⟨bytes, some limit⟩) ∧
      m'.heap.get s.blo = some (some ⟨write bytes s.off d w, some limit⟩) ∧
      ∀ i, i < w →
        (write bytes s.off d w).get (s.off + i) = some (.inr ⟨d, i⟩) ∧
        Aligned w (s.off + i) ⟨d, i⟩ := by
  cases r with
  | ok hs _ _ hd _ _ _ ha hb _ _ =>
    exact ⟨rfl, _, _, _, _, hs, hd, hb, FMap.get_put _ _ _,
      fun i hi => ⟨write_get _ _ _ _ _ hi, aligned_at _ _ _ _ ha hi⟩⟩

/-- Figure 6, right block without the bound token. The empty product owns no block. -/
@[expose] def region (b off : Nat) (d : Cap) (n : Nat) : Mem :=
  if n = 0 then ⟨.empty, .empty⟩
  else ⟨.empty, .single b (some ⟨write .empty off d n, none⟩)⟩

/-- Appending the next byte gives a genuine resource split. -/
theorem split_region (b off : Nat) (d : Cap) (n : Nat) :
    Join (region b off d n) (fragment b (off + n) ⟨d, n⟩) (region b off d (n + 1)) := by
  by_cases hz : n = 0
  · subst n
    exact ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl (.inl ⟨rfl, rfl⟩)⟩
  simp only [region, hz, Nat.succ_ne_zero, ite_false, fragment]
  refine ⟨fun _ => .inl ⟨rfl, rfl⟩, fun k => ?_⟩
  by_cases e : k = b
  · subst k
    simp only [FMap.single, FMap.get_put]
    right
    refine ⟨_, _, _, rfl, rfl, rfl, ?_, .inl ⟨rfl, rfl⟩,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    intro j
    by_cases hj : j = off + n
    · subst j
      exact .inl ⟨write_other _ _ _ _ _ (.inr (Nat.le_refl _)), by
        rw [write, FMap.get_put, FMap.get_put]⟩
    · exact .inr ⟨FMap.get_other _ _ hj, FMap.get_other _ _ hj⟩
  · left
    simp only [FMap.single, FMap.get_other _ _ e]
    exact .inl ⟨rfl, rfl⟩

/-- All aligned stored capabilities can be decomposed into singleton resources. -/
theorem full_region (b off w : Nat) (c : Cap) (h : off % w = 0) :
    Full w (region b off c w) b off c := by
  suffices ∀ n, n ≤ w → Pieces w b off c n (region b off c n) from this w (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hi
    exact ⟨_, _, split_region _ _ _ _, ih (by omega), rfl, aligned_at _ _ _ _ h hi⟩

/-- Figure 7 preserves the block bound and fragment well-formedness of §6.5. -/
theorem store_wf {w rs rd : Nat} {m m' : Mem} (r : StoreCap w m rs rd m') (h : WF w m) :
    WF w m' := by
  cases r with
  | @ok s d bytes limit _ _ _ _ _ _ _ ha hb hl _ =>
    constructor
    · intro b blk e
      by_cases eq : b = s.blo
      · subst b
        rw [FMap.get_put] at e
        cases e
        refine ⟨?_, .inr (by simp)⟩
        intro j n hj en
        cases en
        by_cases out : j < s.off ∨ s.off + w ≤ j
        · rw [write_other _ _ _ _ _ out] at hj
          exact (h.1 _ _ hb).1 j _ hj rfl
        · omega
      · rw [FMap.get_other _ _ eq] at e
        exact h.1 _ _ e
    · intro b blk j f e he
      by_cases eq : b = s.blo
      · subst b
        rw [FMap.get_put] at e
        cases e
        by_cases out : j < s.off ∨ s.off + w ≤ j
        · rw [write_other _ _ _ _ _ out] at he
          exact h.2 _ _ _ _ hb he
        · obtain ⟨i, hi, eqi⟩ : ∃ i, i < w ∧ j = s.off + i :=
            ⟨j - s.off, by omega, by omega⟩
          subst j
          rw [write_get _ _ _ _ _ hi] at he
          cases he
          exact aligned_at _ _ _ _ ha hi
      · rw [FMap.get_other _ _ eq] at e
        exact h.2 _ _ _ _ e he

end CHERI

end Papers.next_700_memory_models
