module

/- Baumgartner, Kutsia, Levy, Villaret (2017), Complexity, Lemmas 5–6.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent implementation of finite vocabulary indexing for the Mer phase.
-/
public import Papers.higher_order_pattern_anti_unification.KeySerialization

public section
namespace Papers.higher_order_pattern_anti_unification.Indexed

/-- Bijective binary digits, each preceded by a continuation flag. -/
@[expose] def number : Nat → List Bool → List Bool
  | 0, tail => false :: tail
  | n+1, tail => true :: decide (n % 2 = 1) :: number (n/2) tail
termination_by n _ => n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem number_inj (n m : Nat) (a b : List Bool) (h : number n a = number m b) :
    n = m ∧ a = b := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    cases n with
    | zero => cases m <;> simp [number] at h ⊢ <;> assumption
    | succ n =>
      cases m with
      | zero => simp [number] at h
      | succ m =>
        rw [number, number] at h
        obtain ⟨digit, rest⟩ := List.cons.inj (List.cons.inj h).2
        have same : n % 2 = m % 2 := by
          rcases Nat.mod_two_eq_zero_or_one n with a | a <;>
            rcases Nat.mod_two_eq_zero_or_one m with b | b <;> simp [a, b] at digit ⊢
        obtain ⟨eq, t⟩ := ih (n/2) (Nat.lt_succ_of_le (Nat.div_le_self _ _)) (m/2) rest
        have z := Nat.mod_add_div n 2
        rw [same, eq, Nat.mod_add_div] at z
        exact ⟨congrArg Nat.succ z.symm, t⟩

/-- Prefix-free UTF-8 byte sequence. -/
@[expose] def chars : List UInt8 → List Bool → List Bool
  | [], tail => false :: tail
  | c :: cs, tail => true :: number c.toNat (chars cs tail)

theorem chars_inj (s t : List UInt8) (a b : List Bool) (h : chars s a = chars t b) :
    s = t ∧ a = b := by
  induction s generalizing t with
  | nil => cases t <;> simp [chars] at h ⊢ <;> assumption
  | cons c cs ih =>
    cases t with
    | nil => cases h
    | cons d ds =>
      obtain ⟨e, k⟩ := number_inj _ _ _ _ (List.cons.inj h).2
      exact ⟨by rw [UInt8.toNat_inj.mp e, (ih ds k).1], (ih ds k).2⟩

private theorem names_inj (s t : String)
    (h : s.toByteArray.data.toList = t.toByteArray.data.toList) : s = t := by
  apply String.toByteArray_inj.mp
  exact ByteArray.ext (Array.toList_inj.mp h)

/-- Serialize both children of each arrow into a single accumulator. -/
@[expose] def ty : Ty → List Bool → List Bool
  | .base s, tail => false :: chars s.toByteArray.data.toList tail
  | .arr l r, tail => true :: ty l (ty r tail)

theorem ty_inj (x y : Ty) (a b : List Bool) (h : ty x a = ty y b) :
    x = y ∧ a = b := by
  induction x generalizing y a b with
  | base s =>
    cases y with
    | arr => cases h
    | base t =>
      obtain ⟨e, k⟩ := chars_inj _ _ _ _ (List.cons.inj h).2
      exact ⟨congrArg Ty.base (names_inj _ _ e), k⟩
  | arr l r ih jh =>
    cases y with
    | base => cases h
    | arr u v =>
      obtain ⟨e, k⟩ := ih u _ _ (List.cons.inj h).2
      obtain ⟨f, t⟩ := jh v _ _ k
      exact ⟨by rw [e, f], t⟩

/-- No hashing or name-only identification of symbols. -/
@[expose] def symbol (s : Symbol) : List Bool := chars s.name.toByteArray.data.toList (ty s.ty [])

theorem symbol_inj (x y : Symbol) (h : symbol x = symbol y) : x = y := by
  cases x; cases y
  unfold symbol at h
  obtain ⟨e, k⟩ := chars_inj _ _ _ _ h
  simp only at e k
  rw [names_inj _ _ e, (ty_inj _ _ _ _ k).1]

/-- A three-bit tag separates namespaces. -/
@[expose] def key : KeyToken → List Bool
  | .result t => false :: false :: false :: ty t []
  | .bound n => false :: false :: true :: number n []
  | .free s => false :: true :: false :: symbol s
  | .const s => false :: true :: true :: symbol s
  | .lam t => true :: false :: false :: ty t []
  | .app => [true, false, true]

theorem key_inj (x y : KeyToken) (h : key x = key y) : x = y := by
  cases x <;> cases y <;> simp [key] at h ⊢
  all_goals first
    | exact (ty_inj _ _ _ _ h).1
    | exact (number_inj _ _ _ _ h).1
    | exact symbol_inj _ _ h

/-- Fixed-width rank word, allocated at insertion. -/
@[expose] def word (w i : Nat) : List Bool :=
  let v := BitVec.ofNat w i
  List.ofFn fun j : Fin w => v.getLsbD j

/-- Allocate a rank word only at an unoccupied terminal. Reuse both
subtries when the key is already interned. -/
@[expose] def intern (w i : Nat) (d : BitTrie (List Bool)) :
    List Bool → BitTrie (List Bool) × Nat
  | [] =>
    match d with
    | .empty => (.node [word w i] .empty .empty, 1)
    | .node [] l r => (.node [word w i] l r, 1)
    | .node (_ :: _) _ _ => (d, 1)
  | false :: ks =>
    match d with
    | .empty =>
      let t := intern w i .empty ks
      (.node [] t.1 .empty, t.2 + 1)
    | .node vs l r =>
      let t := intern w i l ks
      (.node vs t.1 r, t.2 + 1)
  | true :: ks =>
    match d with
    | .empty =>
      let t := intern w i .empty ks
      (.node [] .empty t.1, t.2 + 1)
    | .node vs l r =>
      let t := intern w i r ks
      (.node vs l t.1, t.2 + 1)

theorem intern_visits (w i : Nat) (d : BitTrie (List Bool)) (k : List Bool) :
    (intern w i d k).2 = k.length + 1 := by
  induction k generalizing d with
  | nil =>
    cases d with
    | empty => rfl
    | node vs _ _ => cases vs <;> rfl
  | cons b ks ih => cases b <;> cases d <;> simp [intern, ih]

theorem lookup_intern (w i : Nat) (d : BitTrie (List Bool)) (k u : List Bool) :
    (intern w i d k).1.lookup u =
      if k = u ∧ d.lookup u = [] then [word w i] else d.lookup u := by
  induction k generalizing d u with
  | nil =>
    cases d with
    | empty =>
      cases u with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    | node vs l r =>
      cases vs <;> cases u with
      | nil => rfl
      | cons b bs => cases b <;> rfl
  | cons b ks ih =>
    cases b <;> cases d <;> cases u with
    | nil => rfl
    | cons a us =>
      cases a <;> simp [intern, BitTrie.lookup, ih]

/-- Left-to-right traversal of the shared vocabulary. -/
@[expose] def fill (w : Nat) : Nat → BitTrie (List Bool) → List KeyToken →
    BitTrie (List Bool) × Nat
  | _, d, [] => (d, 0)
  | i, d, t :: ts =>
    let r := intern w i d (key t)
    let tail := fill w (i+1) r.1 ts
    (tail.1, r.2 + tail.2)

/-- Intern the alphabet from scratch, starting ranks at i. -/
@[expose] def build (w i : Nat) (ts : List KeyToken) := fill w i .empty ts

/-- Key volume includes the end position of every token. -/
@[expose] def volume (ts : List KeyToken) : Nat :=
  (ts.map fun t => (key t).length + 1).sum

theorem fill_visits (w i : Nat) (d : BitTrie (List Bool)) (ts : List KeyToken) :
    (fill w i d ts).2 = volume ts := by
  induction ts generalizing i d with
  | nil => rfl
  | cons x xs ih =>
    simp only [fill, intern_visits, ih, volume, List.map_cons, List.sum_cons]

theorem build_visits (w i : Nat) (ts : List KeyToken) :
    (build w i ts).2 = volume ts := fill_visits w i .empty ts

theorem reuse (w i : Nat) (d : BitTrie (List Bool)) (ts : List KeyToken)
    (k : List Bool) (v : List Bool) (h : d.lookup k = [v]) :
    (fill w i d ts).1.lookup k = [v] := by
  induction ts generalizing i d with
  | nil => exact h
  | cons y ys ih =>
    rw [fill]
    apply ih
    simp [lookup_intern, h]

theorem first_rank (w i : Nat) (d : BitTrie (List Bool)) (ts : List KeyToken)
    (x : KeyToken) (m : x ∈ ts) (h : d.lookup (key x) = []) :
    (fill w i d ts).1.lookup (key x) =
      [word w (i + ts.findIdx (fun z => decide (z = x)))] := by
  induction ts generalizing i d with
  | nil => cases m
  | cons y ys ih =>
    simp only [fill, List.findIdx_cons]
    by_cases e : y = x
    · subst y
      simp only [decide_true, ↓reduceIte, Nat.add_zero]
      apply reuse
      simp [lookup_intern, h]
    · have ne : key y ≠ key x := fun eq => e (key_inj _ _ eq)
      have k := ih (i+1) (intern w i d (key y)).1
        ((List.mem_cons.mp m).resolve_left (Ne.symm e)) (by simp [lookup_intern, ne, h])
      simp [e, k, Nat.add_assoc, Nat.add_comm 1]

theorem first_word (w i : Nat) (ts : List KeyToken) (x : KeyToken) (m : x ∈ ts) :
    ((build w i ts).1.lookup (key x)).head? =
      some (word w (i + ts.findIdx (fun z => decide (z = x)))) := by
  rw [build, first_rank w i .empty ts x m rfl]
  rfl

/-- Count exactly the nodes inspected by a dictionary probe. -/
@[expose] def probe (d : BitTrie (List Bool)) (k : List Bool) : Option (List Bool) × Nat :=
  match d, k with
  | .empty, _ => (none, 1)
  | .node labels _ _, [] => (labels.head?, 1)
  | .node _ l _, false :: ks =>
    let r := probe l ks
    (r.1, r.2 + 1)
  | .node _ _ r, true :: ks =>
    let s := probe r ks
    (s.1, s.2 + 1)

theorem probe_spec (d : BitTrie (List Bool)) (k : List Bool) (v : List Bool)
    (h : (d.lookup k).head? = some v) :
    probe d k = (some v, k.length + 1) := by
  induction k generalizing d with
  | nil => cases d <;> simp_all [probe, BitTrie.lookup]
  | cons b k ih =>
    cases d with
    | empty => cases h
    | node labels l r =>
      cases b
      · simp [probe, ih l h]
      · simp [probe, ih r h]

/-- Consume a row with one probe per token. An absent key gives no bits.
The coverage proof below excludes this case at every actual lookup. -/
@[expose] def emit (d : BitTrie (List Bool)) : List KeyToken → List Bool × Nat
  | [] => ([], 0)
  | x :: xs =>
    let r := probe d (key x)
    let rest := emit d xs
    (r.1.getD [] ++ rest.1, r.2 + rest.2)

theorem emit_spec (a ts : List KeyToken) (covered : ∀ t ∈ ts, t ∈ a) :
    emit (build (a.length.log2 + 1) 0 a).1 ts =
      ((WordEncoding.ofAlphabet a).words ts, volume ts) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    have h := first_word (a.length.log2 + 1) 0 a x (covered _ List.mem_cons_self)
    rw [Nat.zero_add] at h
    rw [emit, probe_spec _ _ _ h, ih (fun t m => covered t (List.mem_cons_of_mem _ m))]
    simp only [WordEncoding.words, WordEncoding.ofAlphabet, List.flatMap_cons, word,
      Option.getD_some, volume, List.map_cons, List.sum_cons]

end Papers.higher_order_pattern_anti_unification.Indexed
