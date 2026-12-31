module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 5.
Binary-trie partitioning kernel and exact structural operation counts.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.TrimmedArguments

public section
namespace Papers.higher_order_pattern_anti_unification

/-- Trie keyed by finite bit strings. Node payloads collect labels of
all items whose complete key ends at that node. -/
inductive BitTrie (α : Type) where
  | empty
  | node (labels : List α) (zero one : BitTrie α)
  deriving Repr
variable {α : Type}

/-- Number of allocated nonempty trie nodes. -/
@[expose] def BitTrie.nodes : BitTrie α → Nat
  | .empty => 0
  | .node _ l r => 1 + l.nodes + r.nodes

/-- Lookup the labels whose exact key is the supplied bit sequence. -/
@[expose] def BitTrie.lookup (t : BitTrie α) (key : List Bool) : List α :=
  match t,key with
  | .empty,_ => []
  | .node labels _ _,[] => labels
  | .node _ l _,false :: ks => l.lookup ks
  | .node _ _ r,true :: ks => r.lookup ks

/-- Insert a label at the exact key, returning the number of node
visits, including an allocated node for an absent prefix. Existing
label lists are preserved by cons and other branches by sharing. -/
@[expose] def BitTrie.insert (t : BitTrie α) (key : List Bool) (label : α) : BitTrie α × Nat :=
  match key with
  | [] =>
    match t with
    | .empty => (.node [label] .empty .empty,1)
    | .node labels l r => (.node (label :: labels) l r,1)
  | false :: ks =>
    match t with
    | .empty =>
      let (l,c) := BitTrie.insert .empty ks label
      (.node [] l .empty,c+1)
    | .node labels l r =>
      let (l',c) := l.insert ks label
      (.node labels l' r,c+1)
  | true :: ks =>
    match t with
    | .empty =>
      let (r,c) := BitTrie.insert .empty ks label
      (.node [] .empty r,c+1)
    | .node labels l r =>
      let (r',c) := r.insert ks label
      (.node labels l r',c+1)

theorem BitTrie.insert_visits (t : BitTrie α) (key : List Bool) (label : α) :
    (t.insert key label).2 = key.length+1 := by
  induction key generalizing t with
  | nil => cases t <;> rfl
  | cons b ks ih =>
    cases b <;> cases t <;> simp [BitTrie.insert,ih]

theorem BitTrie.insert_nodes_le (t : BitTrie α) (key : List Bool) (label : α) :
    (t.insert key label).1.nodes ≤ t.nodes + key.length+1 := by
  induction key generalizing t with
  | nil => cases t <;> simp [BitTrie.insert,BitTrie.nodes]
  | cons b ks ih =>
    cases b <;> cases t <;> simp only [BitTrie.insert,BitTrie.nodes,List.length_cons]
    all_goals first
      | have h := ih (BitTrie.empty : BitTrie α); simp only [BitTrie.nodes] at h; omega
      | rename_i labels l r; have h := ih l; omega
      | rename_i labels l r; have h := ih r; omega

/-- Insertion changes just the matching exact key. -/
theorem BitTrie.lookup_insert (t : BitTrie α) (key other : List Bool) (label : α) :
    (t.insert key label).1.lookup other =
      if key = other then label :: t.lookup other else t.lookup other := by
  induction key generalizing t other with
  | nil =>
    cases t <;> cases other with
    | nil => rfl
    | cons b ks => cases b <;> rfl
  | cons b ks ih =>
    cases b <;> cases t <;> cases other with
    | nil => rfl
    | cons a os =>
      cases a <;> simp only [BitTrie.insert,BitTrie.lookup,List.cons.injEq,
        Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,ite_false,ih]

/-- Insert all keyed labels, accumulating exact node visits. -/
@[expose] def BitTrie.insertAll (t : BitTrie α) : List (List Bool × α) → BitTrie α × Nat
  | [] => (t,0)
  | (key,label) :: rest =>
    let (t',c) := t.insert key label
    let (u,d) := t'.insertAll rest
    (u,c+d)

/-- Total number of bit positions plus one terminal position per item. -/
@[expose] def inputBitCharge (xs : List (List Bool × α)) : Nat :=
  (xs.map (fun p => p.1.length+1)).sum

theorem BitTrie.insertAll_visits (t : BitTrie α) (xs : List (List Bool × α)) :
    (t.insertAll xs).2 = inputBitCharge xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨key,label⟩ := p
    simp only [BitTrie.insertAll,inputBitCharge,List.map_cons,List.sum_cons]
    rw [BitTrie.insert_visits,ih]
    rfl

theorem BitTrie.insertAll_nodes_le (t : BitTrie α) (xs : List (List Bool × α)) :
    (t.insertAll xs).1.nodes ≤ t.nodes + inputBitCharge xs := by
  induction xs generalizing t with
  | nil => simp [BitTrie.insertAll,inputBitCharge]
  | cons p xs ih =>
    obtain ⟨key,label⟩ := p
    simp only [BitTrie.insertAll,inputBitCharge,List.map_cons,List.sum_cons]
    have h := t.insert_nodes_le key label
    have i := ih (t.insert key label).1
    unfold inputBitCharge at i
    omega

/-- The exact labels stored at a key after all insertions, in reverse
insertion order, followed by the labels already present. -/
theorem BitTrie.lookup_insertAll (t : BitTrie α) (xs : List (List Bool × α)) (key : List Bool) :
    (t.insertAll xs).1.lookup key =
      ((xs.filter (fun p => decide (p.1 = key))).map Prod.snd).reverse ++ t.lookup key := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,label⟩ := p
    simp only [BitTrie.insertAll]
    rw [ih,BitTrie.lookup_insert]
    by_cases e : k = key
    · simp [e,List.reverse_cons,List.append_assoc]
    · simp [e]

/-- Enumerate nonempty groups with an accumulator, avoiding concatenation
of subtree output lists. Count every inspected node or empty child. -/
@[expose] def BitTrie.collect (t : BitTrie α) (acc : List (List α)) : List (List α) × Nat :=
  match t with
  | .empty => (acc,1)
  | .node labels l r =>
    let acc' := if labels.isEmpty then acc else labels :: acc
    let (groups,c) := l.collect acc'
    let (groups',d) := r.collect groups
    (groups',1+c+d)

theorem BitTrie.collect_visits (t : BitTrie α) (acc : List (List α)) :
    (t.collect acc).2 = 2*t.nodes+1 := by
  induction t generalizing acc with
  | empty => rfl
  | node labels l r ihl ihr =>
    simp only [BitTrie.collect,BitTrie.nodes]
    rw [ihr,ihl]
    omega

/-- A collected group is either a previous accumulator entry or the
nonempty payload at some exact trie key. Conversely, every such
payload is collected. -/
theorem BitTrie.collect_mem (t : BitTrie α) (acc : List (List α)) (group : List α) :
    group ∈ (t.collect acc).1 ↔ group ∈ acc ∨ ∃ key, t.lookup key = group ∧ group ≠ [] := by
  induction t generalizing acc with
  | empty =>
    change group ∈ acc ↔ group ∈ acc ∨ ∃ key, [] = group ∧ group ≠ []
    constructor
    · exact Or.inl
    · rintro (hm | ⟨key,e,ne⟩)
      · exact hm
      · exact False.elim (ne e.symm)
  | node labels l r ihl ihr =>
    simp only [BitTrie.collect]
    rw [ihr,ihl]
    have hl : group ∈ (if labels.isEmpty then acc else labels :: acc) ↔
        group ∈ acc ∨ labels = group ∧ group ≠ [] := by
      cases labels with
      | nil =>
        simp only [List.isEmpty_nil,ite_true]
        constructor
        · exact Or.inl
        · rintro (hm | ⟨e,ne⟩)
          · exact hm
          · exact False.elim (ne e.symm)
      | cons x xs =>
        rw [show (x :: xs).isEmpty = false from rfl]
        change group ∈ ((x :: xs) :: acc) ↔ _
        rw [List.mem_cons]
        constructor
        · rintro (e | hm)
          · exact Or.inr ⟨e.symm,by rw [e]; intro ne; cases ne⟩
          · exact Or.inl hm
        · rintro (hm | ⟨e,_⟩)
          · exact Or.inr hm
          · exact Or.inl e.symm
    rw [hl]
    constructor
    · rintro (((hm | ⟨eq,ne⟩) | ⟨k,e,n⟩) | ⟨k,e,n⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨[],eq,ne⟩
      · exact Or.inr ⟨false :: k,e,n⟩
      · exact Or.inr ⟨true :: k,e,n⟩
    · rintro (hm | ⟨k,e,ne⟩)
      · exact Or.inl (Or.inl (Or.inl hm))
      · cases k with
        | nil => exact Or.inl (Or.inl (Or.inr ⟨e,ne⟩))
        | cons b ks =>
          cases b
          · exact Or.inl (Or.inr ⟨ks,e,ne⟩)
          · exact Or.inr ⟨ks,e,ne⟩

/-- Execute the paper's binary-key grouping kernel, returning groups
and instrumentation counting insertion and collection node visits. -/
@[expose] def bitGroups (xs : List (List Bool × α)) : List (List α) × Nat :=
  let (t,c) := (BitTrie.empty : BitTrie α).insertAll xs
  let (groups,d) := t.collect []
  (groups,c+d)

/-- Every returned group consists exactly of labels for one key, and
every nonempty equal-key class is represented in the result. -/
theorem bitGroups_mem (xs : List (List Bool × α)) (g : List α) :
    g ∈ (bitGroups xs).1 ↔
      ∃ key, ((xs.filter (fun p => decide (p.1 = key))).map Prod.snd).reverse = g ∧ g ≠ [] := by
  unfold bitGroups
  rw [BitTrie.collect_mem]
  simp only [List.not_mem_nil,false_or]
  constructor
  · rintro ⟨key,e,ne⟩
    rw [BitTrie.lookup_insertAll,BitTrie.lookup,List.append_nil] at e
    exact ⟨key,e,ne⟩
  · rintro ⟨key,e,ne⟩
    refine ⟨key,?_,ne⟩
    rw [BitTrie.lookup_insertAll,BitTrie.lookup,List.append_nil]
    exact e

/-- In the node-visit cost model, bit-key partitioning uses at most
three times the sum of key lengths plus one terminal visit. This
excludes label serialization, as made explicit in Lemma 5's bit-cost
discussion, and requires no hashing or collision assumptions. -/
theorem bitGroups_visits_le (xs : List (List Bool × α)) :
    (bitGroups xs).2 ≤ 3*inputBitCharge xs + 1 := by
  unfold bitGroups
  change ((BitTrie.empty : BitTrie α).insertAll xs).2 +
    (((BitTrie.empty : BitTrie α).insertAll xs).1.collect []).2 ≤ _
  rw [BitTrie.insertAll_visits,BitTrie.collect_visits]
  have h := (BitTrie.empty : BitTrie α).insertAll_nodes_le xs
  simp only [BitTrie.nodes,Nat.zero_add] at h
  omega

end Papers.higher_order_pattern_anti_unification
