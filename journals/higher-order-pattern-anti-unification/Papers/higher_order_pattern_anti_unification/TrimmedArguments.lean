module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemma 3.
Size of occurrence-restricted argument vectors and a functional
rank-indexed reconstruction of the original subsequence.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.ExtendedSize

public section
namespace Papers.higher_order_pattern_anti_unification

theorem select_symbol {α : Type} {xs : List α} {v : α} (hm : v ∈ xs) :
    ∃ rest, xs.Perm (v :: rest) := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with e | hm
    · subst x; exact ⟨xs,.refl _⟩
    · obtain ⟨rest,perm⟩ := ih hm
      exact ⟨x :: rest,(List.Perm.cons x perm).trans (.swap _ _ _)⟩

/-- Constructive cardinality bound for a distinct selected symbol list. -/
theorem symbol_subset_length {α : Type} {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := sub List.mem_cons_self
    obtain ⟨rest,perm⟩ := select_symbol hx
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    have hsub : xs ⊆ rest := by
      intro v hv
      rcases List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem _ hv))) with e | he
      · subst v; exact False.elim (hn hv)
      · exact he
    have le := ih hnd hsub
    have len := perm.length_eq
    simp only [List.length_cons] at len ⊢
    omega

/-- Constructive equality of finite sets represented by distinct symbol
lists, as a permutation. -/
theorem distinct_symbol_perm {xs ys : List Symbol} (nd : xs.Nodup) (nd' : ys.Nodup)
    (mem : ∀ v, v ∈ xs ↔ v ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl _
    | cons y ys => exact False.elim (List.not_mem_nil ((mem y).mpr List.mem_cons_self))
  | cons x xs ih =>
    obtain ⟨rest,p⟩ := select_symbol ((mem x).mp List.mem_cons_self)
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨hn',hnd'⟩ := List.nodup_cons.mp (p.nodup_iff.mp nd')
    have same (v : Symbol) : v ∈ xs ↔ v ∈ rest := by
      constructor
      · intro hv
        rcases List.mem_cons.mp (p.mem_iff.mp ((mem v).mp (List.mem_cons_of_mem _ hv))) with e | hr
        · subst v; exact False.elim (hn hv)
        · exact hr
      · intro hv
        rcases List.mem_cons.mp ((mem v).mpr (p.mem_iff.mpr
          (List.mem_cons_of_mem _ hv))) with e | hr
        · subst v; exact False.elim (hn' hv)
        · exact hr
    exact (List.Perm.cons x (ih hnd hnd' same)).trans p.symm

theorem Term.freeOccurrences_length_le (t : Term) : t.freeOccurrences.length ≤ t.nodeSize := by
  induction t with
  | free _ => exact Nat.le_refl _
  | bound _ | const _ => exact Nat.zero_le _
  | lam _ t ih => simp only [Term.freeOccurrences,Term.nodeSize]; omega
  | app f x ihf ihx =>
    simp only [Term.freeOccurrences,Term.nodeSize,List.length_append]
    omega

/-- The trimmed binder vector has at most one entry per input symbol
occurrence, irrespective of the length of the original opening vector. -/
theorem sol_args_length_le (q : AUP) (Y : Symbol) (nd : q.args.Nodup) :
    (solChild q Y).args.length ≤ q.weight := by
  have a : (solChild q Y).args.Nodup := nodup_filter_symbol q.args _ nd
  have sub : (solChild q Y).args ⊆ q.left.freeOccurrences ++ q.right.freeOccurrences := by
    intro v hv
    exact List.mem_append.mpr (of_decide_eq_true (List.mem_filter.mp hv).2)
  have len := symbol_subset_length a sub
  have l := q.left.freeOccurrences_length_le
  have r := q.right.freeOccurrences_length_le
  simp only [List.length_append] at len
  unfold AUP.weight
  exact Nat.le_trans len (Nat.add_le_add l r)

theorem store_args_total_le (st : State) (hw : st.wellFormed) :
    (st.store.map fun q => q.args.length).sum ≤ weight st.store := by
  have aux (qs : List AUP) (sub : ∀ q ∈ qs, q ∈ st.store) :
      (qs.map fun q => q.args.length).sum ≤ weight qs := by
    induction qs with
    | nil => exact Nat.le_refl _
    | cons q qs ih =>
      have hq := sub q List.mem_cons_self
      have qw := hw.1 q (List.mem_append_right _ hq)
      have present := store_args_present st hw q hq
      have len := symbol_subset_length qw.2.1 present
      have l := q.left.freeOccurrences_length_le
      have r := q.right.freeOccurrences_length_le
      simp only [List.length_append] at len
      simp only [List.map_cons,List.sum_cons,weight_cons,AUP.weight]
      have b := ih (fun q hm => sub q (List.mem_cons_of_mem _ hm))
      omega
  exact aux st.store (fun _ h => h)

/-- Retain the last occurrence of each symbol, using list membership.
A simple functional specification of distinct occurrence collection;
the cost of this list implementation is not claimed linear. -/
@[expose] def distinctOccurrences : List Symbol → List Symbol
  | [] => []
  | x :: xs => if x ∈ xs then distinctOccurrences xs else x :: distinctOccurrences xs

theorem distinctOccurrences_mem (xs : List Symbol) (v : Symbol) :
    v ∈ distinctOccurrences xs ↔ v ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold distinctOccurrences
    by_cases h : x ∈ xs
    · rw [ite_eq_left h,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | hm); exact e ▸ h; exact hm
    · rw [ite_eq_right h,List.mem_cons,List.mem_cons,ih]

theorem distinctOccurrences_nodup (xs : List Symbol) :
    (distinctOccurrences xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold distinctOccurrences
    by_cases h : x ∈ xs
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h]; exact List.nodup_cons.mpr ⟨fun hm => h
        ((distinctOccurrences_mem xs x).mp hm),ih⟩

/-- Candidate trimmed symbols from the input occurrences only. The
membership oracle identifies which names were opened by this AUP. -/
@[expose] def occurrenceCandidates (q : AUP) (opened : Symbol → Bool) : List Symbol :=
  distinctOccurrences ((q.left.freeOccurrences ++ q.right.freeOccurrences).filter opened)

theorem occurrenceCandidates_mem (q : AUP) (opened : Symbol → Bool)
    (correct : ∀ v, opened v = true ↔ v ∈ q.args) (v : Symbol) :
    v ∈ occurrenceCandidates q opened ↔ v ∈ q.args ∧
      v ∈ q.left.freeOccurrences ++ q.right.freeOccurrences := by
  unfold occurrenceCandidates
  rw [distinctOccurrences_mem,List.mem_filter,correct]
  exact and_comm

/-- Reconstruct the exact original-order trimmed vector from distinct
occurrences using an externally supplied rank lookup. The reference
sort is comparison-based and no linear-time claim is made for it. -/
@[expose] def occurrenceOrderedArgs (q : AUP) (opened : Symbol → Bool) (rank : Symbol → Nat) :
    List Symbol :=
  (occurrenceCandidates q opened).mergeSort (fun a b => decide (rank b ≤ rank a))

theorem binderIndex_forward (vs : List Symbol) (nd : vs.Nodup) (i : Nat) (hi : i < vs.length) :
    binderIndex vs vs[i] = vs.length - 1 - i := by
  let j := vs.length - 1 - i
  have lt : j < vs.reverse.length := by simp [j]; omega
  have ej : vs.length - 1 - j = i := by dsimp [j]; omega
  have ev : vs.reverse[j]? = some vs[i] := by
    rw [List.getElem?_eq_getElem lt,List.getElem_reverse lt]
    congr 2
  exact binderIndex_of_lookup vs nd j vs[i] ev

theorem binderIndex_injective (vs : List Symbol) {a b : Symbol}
    (ha : a ∈ vs) (hb : b ∈ vs) (e : binderIndex vs a = binderIndex vs b) : a = b := by
  have ea := binderIndex_lookup vs a ha
  have eb := binderIndex_lookup vs b hb
  rw [e,eb] at ea
  exact Option.some.inj ea.symm

theorem occurrenceOrderedArgs_eq (q : AUP) (Y : Symbol) (nd : q.args.Nodup)
    (opened : Symbol → Bool) (rank : Symbol → Nat)
    (correct : ∀ v, opened v = true ↔ v ∈ q.args)
    (ranked : ∀ v ∈ q.args, rank v = binderIndex q.args v) :
    occurrenceOrderedArgs q opened rank = (solChild q Y).args := by
  let xs := occurrenceCandidates q opened
  let cmp := fun a b : Symbol => decide (rank b ≤ rank a)
  let ys := xs.mergeSort cmp
  have yperm := List.mergeSort_perm xs cmp
  have yn : ys.Nodup := (yperm.nodup_iff).mpr (distinctOccurrences_nodup _)
  have zn : (solChild q Y).args.Nodup := nodup_filter_symbol q.args _ nd
  have mem (v : Symbol) : v ∈ ys ↔ v ∈ (solChild q Y).args := by
    change v ∈ ys ↔ v ∈ q.args.filter _
    rw [yperm.mem_iff,occurrenceCandidates_mem q opened correct,List.mem_filter]
    simp only [List.mem_append,decide_eq_true_eq]
  have perm := distinct_symbol_perm yn zn mem
  have pairwise : List.Pairwise (fun a b => rank b ≤ rank a) ys := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c ab bc => decide_eq_true (Nat.le_trans
        (of_decide_eq_true bc) (of_decide_eq_true ab)))
      (fun a b => by
        rcases Nat.le_total (rank b) (rank a) with h | h
        · simp [cmp,h]
        · simp [cmp,h]) xs
    simpa [cmp,decide_eq_true_eq] using h
  have all : List.Pairwise (fun a b => rank b ≤ rank a) q.args := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [ranked _ (List.getElem_mem hj),ranked _ (List.getElem_mem hi),
      binderIndex_forward q.args nd j hj,binderIndex_forward q.args nd i hi]
    omega
  have zp : List.Pairwise (fun a b => rank b ≤ rank a) (solChild q Y).args :=
    all.filter _
  have eq := perm.eq_of_pairwise (fun a b ha hb ab ba => by
    have hma := (List.mem_filter.mp ((mem a).mp ha)).1
    have hmb := (List.mem_filter.mp hb).1
    have e := Nat.le_antisymm ba ab
    rw [ranked a hma,ranked b hmb] at e
    exact binderIndex_injective q.args hma hmb e) pairwise zp
  exact eq

end Papers.higher_order_pattern_anti_unification
