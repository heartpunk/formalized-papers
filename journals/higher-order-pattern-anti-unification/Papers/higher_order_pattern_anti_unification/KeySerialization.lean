module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Lemmas 4–6.
Injective preorder tokenization of canonical paired closures and
parameterized fixed-width word serialization.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
-/
public import Papers.higher_order_pattern_anti_unification.BitTrie

public section
namespace Papers.higher_order_pattern_anti_unification

/-- Token alphabet for a typed preorder traversal. Labels and types
are exact payloads, not hashes. A finite-word representation must
intern these payloads or give an injective word encoding. -/
inductive KeyToken where
  | result (a : Ty)
  | bound (i : Nat)
  | free (v : Symbol)
  | const (v : Symbol)
  | lam (a : Ty)
  | app
  deriving DecidableEq, Repr

/-- Prefix-coded preorder traversal. The constructor tags determine
the number of following subtrees, so no arity guess is needed. -/
@[expose] def Term.tokensAcc : Term → List KeyToken → List KeyToken
  | .bound i, acc => .bound i :: acc
  | .free v, acc => .free v :: acc
  | .const v, acc => .const v :: acc
  | .lam a t, acc => .lam a :: t.tokensAcc acc
  | .app f x, acc => .app :: f.tokensAcc (x.tokensAcc acc)

/-- Preorder serialization into typed structural tokens. -/
@[expose] def Term.tokens (t : Term) : List KeyToken := t.tokensAcc []

theorem Term.tokensAcc_append (t : Term) (acc : List KeyToken) :
    t.tokensAcc acc = t.tokens ++ acc := by
  induction t generalizing acc with
  | bound _ | free _ | const _ => rfl
  | lam a t ih =>
    simp only [Term.tokensAcc,Term.tokens,List.cons_append]
    rw [ih acc]
    rfl
  | app f x ihf ihx =>
    simp only [Term.tokensAcc,Term.tokens,List.cons_append]
    rw [ihf (x.tokensAcc acc),ihx acc,ihf (x.tokensAcc [])]
    simp [Term.tokens,List.append_assoc]

/-- A complete serialized term can be cancelled from the front of
two token streams, identifying both original terms and suffixes. -/
theorem Term.tokensAcc_injective (t u : Term) (acc acc' : List KeyToken)
    (h : t.tokensAcc acc = u.tokensAcc acc') : t = u ∧ acc = acc' := by
  induction t generalizing u acc acc' with
  | bound i =>
    cases u <;> simp only [Term.tokensAcc,List.cons.injEq] at h
    · exact ⟨congrArg Term.bound (KeyToken.bound.inj h.1),h.2⟩
    all_goals cases h.1
  | free v =>
    cases u <;> simp only [Term.tokensAcc,List.cons.injEq] at h
    · cases h.1
    · exact ⟨congrArg Term.free (KeyToken.free.inj h.1),h.2⟩
    all_goals cases h.1
  | const v =>
    cases u <;> simp only [Term.tokensAcc,List.cons.injEq] at h
    · cases h.1
    · cases h.1
    · exact ⟨congrArg Term.const (KeyToken.const.inj h.1),h.2⟩
    all_goals cases h.1
  | lam a t ih =>
    cases u with
    | lam b u =>
      obtain ⟨e,body⟩ := List.cons.inj h
      obtain ⟨et,ea⟩ := ih u acc acc' body
      exact ⟨by rw [KeyToken.lam.inj e,et],ea⟩
    | bound _ | free _ | const _ | app _ _ => exact False.elim (by cases (List.cons.inj h).1)
  | app f x ihf ihx =>
    cases u with
    | app g y =>
      obtain ⟨_,body⟩ := List.cons.inj h
      obtain ⟨ef,rest⟩ := ihf g _ _ body
      obtain ⟨ex,ea⟩ := ihx y _ _ rest
      exact ⟨by rw [ef,ex],ea⟩
    | bound _ | free _ | const _ | lam _ _ => exact False.elim (by cases (List.cons.inj h).1)

theorem Term.tokens_injective {t u : Term} (h : t.tokens = u.tokens) : t = u :=
  (t.tokensAcc_injective u [] [] h).1

theorem Term.tokens_length (t : Term) :
    t.tokens.length = t.nodeSize + t.appCount := by
  induction t with
  | bound _ | free _ | const _ => rfl
  | lam _ t ih =>
    simp only [Term.tokens,Term.tokensAcc,List.length_cons,Term.nodeSize,Term.appCount] at ih ⊢
    omega
  | app f x ihf ihx =>
    simp only [Term.tokens,Term.tokensAcc,List.length_cons,Term.nodeSize,Term.appCount]
    rw [f.tokensAcc_append]
    change (f.tokens ++ x.tokens).length + 1 = _
    simp only [List.length_append,ihf,ihx]
    omega

/-- Include the result type before the canonical paired closure's
preorder tokens. This is an injective representation of mergeKey. -/
@[expose] def mergeTokens (key : Ty × Term) : List KeyToken :=
  .result key.1 :: key.2.tokens

theorem mergeTokens_injective {a b : Ty × Term} (h : mergeTokens a = mergeTokens b) : a = b := by
  obtain ⟨ha,hb⟩ := List.cons.inj h
  exact Prod.ext (KeyToken.result.inj ha) (Term.tokens_injective hb)

/-- The bit representation of the finite token alphabet for a particular
workload. The paper treats each token as a constant-size word. The
width and injectivity are explicit here rather than an assumed hash. -/
structure WordEncoding where
  /-- The finite token vocabulary covered by this encoding. -/
  alphabet : List KeyToken
  /-- Encode one token as a fixed-width bit word. -/
  encode : KeyToken → List Bool
  /-- The positive bit width shared by all encoded tokens. -/
  width : Nat
  positive : 0 < width
  fixedWidth : ∀ v, (encode v).length = width
  injective : ∀ a ∈ alphabet, ∀ b ∈ alphabet, encode a = encode b → a = b

/-- Concatenate the fixed-width token words. -/
@[expose] def WordEncoding.words (enc : WordEncoding) (ts : List KeyToken) : List Bool :=
  ts.flatMap enc.encode

theorem WordEncoding.words_length (enc : WordEncoding) (ts : List KeyToken) :
    (enc.words ts).length = enc.width * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [WordEncoding.words,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    rw [enc.fixedWidth,ih,Nat.mul_succ]
    omega

theorem WordEncoding.words_injective (enc : WordEncoding) {ts us : List KeyToken}
    (ht : ∀ t ∈ ts, t ∈ enc.alphabet) (hu : ∀ u ∈ us, u ∈ enc.alphabet)
    (h : enc.words ts = enc.words us) : ts = us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      have e := congrArg List.length h
      rw [enc.words_length,enc.words_length] at e
      simp only [List.length_nil,List.length_cons,Nat.mul_zero,Nat.mul_succ] at e
      have := enc.positive
      omega
  | cons t ts ih =>
    cases us with
    | nil =>
      have e := congrArg List.length h
      rw [enc.words_length,enc.words_length] at e
      simp only [List.length_nil,List.length_cons,Nat.mul_zero,Nat.mul_succ] at e
      have := enc.positive
      omega
    | cons u us =>
      have ⟨eq,rest⟩ := List.append_inj h ((enc.fixedWidth t).trans (enc.fixedWidth u).symm)
      rw [enc.injective t (ht t List.mem_cons_self) u (hu u List.mem_cons_self) eq,
        ih (fun t hm => ht t (List.mem_cons_of_mem _ hm))
          (fun u hm => hu u (List.mem_cons_of_mem _ hm)) rest]

/-- Bit-key of a stored disagreement: injective serialization of the
proved canonical simultaneous-pair closure, not independent terms. -/
@[expose] def AUP.mergeBits (q : AUP) (enc : WordEncoding) : List Bool :=
  enc.words (mergeTokens q.mergeKey)

theorem AUP.mergeBits_iff (q r : AUP) (enc : WordEncoding)
    (hq : ∀ t ∈ mergeTokens q.mergeKey, t ∈ enc.alphabet)
    (hr : ∀ t ∈ mergeTokens r.mergeKey, t ∈ enc.alphabet) :
    q.mergeBits enc = r.mergeBits enc ↔ q.mergeKey = r.mergeKey := by
  constructor
  · intro h
    exact mergeTokens_injective (enc.words_injective hq hr h)
  · intro h
    unfold AUP.mergeBits
    rw [h]

/-- Group actual stored AUPs by their canonical paired keys, using the
proved executable trie kernel. The count is the trie visit count only. -/
@[expose] def State.groupedStore (st : State) (enc : WordEncoding) : List (List AUP) × Nat :=
  bitGroups (st.store.map fun q => (q.mergeBits enc,q))

theorem State.groupedStore_exact (st : State) (enc : WordEncoding) (g : List AUP) :
    g ∈ (st.groupedStore enc).1 ↔
      ∃ key, (st.store.filter (fun q => decide (q.mergeBits enc = key))).reverse = g ∧ g ≠ [] := by
  unfold State.groupedStore
  rw [bitGroups_mem]
  simp [List.filter_map,List.map_map,Function.comp_def]

/-- Actual store members belong to the same trie group exactly when
the corrected Lemma 4 gives a simultaneous permuting matcher. -/
theorem State.groupedStore_match (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (enc : WordEncoding) (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store)
    (covers : ∀ q ∈ st.store, ∀ t ∈ mergeTokens q.mergeKey, t ∈ enc.alphabet) :
    (∃ g ∈ (st.groupedStore enc).1, q ∈ g ∧ r ∈ g) ↔
      ∃ f, PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f := by
  rw [← store_mergeKey_iff st hw hs q r hq hr,← q.mergeBits_iff r enc (covers q hq) (covers r hr)]
  constructor
  · rintro ⟨g,hg,hqg,hrg⟩
    obtain ⟨k,e,_⟩ := (st.groupedStore_exact enc g).mp hg
    rw [← e] at hqg hrg
    have qe := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hqg)).2
    have re := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hrg)).2
    exact qe.trans re.symm
  · intro e
    let g := (st.store.filter (fun z => decide (z.mergeBits enc = q.mergeBits enc))).reverse
    have qmem : q ∈ g := List.mem_reverse.mpr (List.mem_filter.mpr ⟨hq,decide_eq_true rfl⟩)
    have rmem : r ∈ g := List.mem_reverse.mpr (List.mem_filter.mpr ⟨hr,decide_eq_true e.symm⟩)
    exact ⟨g,(st.groupedStore_exact enc g).mpr ⟨q.mergeBits enc,rfl,fun eq =>
      List.not_mem_nil (eq ▸ qmem)⟩,qmem,rmem⟩

/-- Reference finite-alphabet encoding using binary ranks. The width
is logarithmic in the number of listed symbols. The list lookup is a
reference implementation, not a constant-time interning claim. -/
@[expose] def WordEncoding.ofAlphabet (alphabet : List KeyToken) : WordEncoding where
  alphabet := alphabet
  width := alphabet.length.log2+1
  encode := fun t =>
    List.ofFn (fun i : Fin (alphabet.length.log2+1) =>
      (BitVec.ofNat (alphabet.length.log2+1) (alphabet.findIdx
        (fun z => decide (z = t)))).getLsbD i)
  positive := Nat.zero_lt_succ _
  fixedWidth := fun _ => List.length_ofFn
  injective := by
    intro a ha b hb e
    let w := alphabet.length.log2+1
    have la := List.findIdx_lt_length_of_exists (p := fun z => decide
      (z = a)) ⟨a,ha,decide_eq_true rfl⟩
    have lb := List.findIdx_lt_length_of_exists (p := fun z => decide
      (z = b)) ⟨b,hb,decide_eq_true rfl⟩
    have ln : alphabet.length ≠ 0 := by omega
    have upper := (Nat.log2_lt ln).mp (Nat.lt_succ_self alphabet.length.log2)
    let av : BitVec w := BitVec.ofNat w (alphabet.findIdx (fun z => decide (z = a)))
    let bv : BitVec w := BitVec.ofNat w (alphabet.findIdx (fun z => decide (z = b)))
    have eqv : av = bv := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h1 : i < (List.ofFn (fun j : Fin w => av.getLsbD j)).length := by simpa using hi
      have h2 : i < (List.ofFn (fun j : Fin w => bv.getLsbD j)).length := by simpa using hi
      have e' : List.ofFn (fun j : Fin w => av.getLsbD j) =
          List.ofFn (fun j : Fin w => bv.getLsbD j) := e
      have eg := congrArg (fun xs : List Bool => xs[i]?) e'
      rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,
        List.getElem_ofFn,List.getElem_ofFn] at eg
      exact Option.some.inj eg
    have eq := congrArg BitVec.toNat eqv
    change (BitVec.ofNat w (alphabet.findIdx (fun z => decide (z = a)))).toNat =
      (BitVec.ofNat w (alphabet.findIdx (fun z => decide (z = b)))).toNat at eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans la upper),Nat.mod_eq_of_lt (Nat.lt_trans lb upper)] at eq
    have ea : alphabet[alphabet.findIdx (fun z => decide (z = a))]? = some a :=
      (List.getElem?_eq_getElem la).trans
        (congrArg some (of_decide_eq_true (List.findIdx_getElem (w := la))))
    have eb : alphabet[alphabet.findIdx (fun z => decide (z = b))]? = some b :=
      (List.getElem?_eq_getElem lb).trans
        (congrArg some (of_decide_eq_true (List.findIdx_getElem (w := lb))))
    rw [eq,eb] at ea
    exact Option.some.inj ea.symm

/-- The finite vocabulary needed for this store's canonical key tokens.
Duplicate tokens are harmless: their first ranks are still distinct
for distinct token values. -/
@[expose] def State.keyAlphabet (st : State) : List KeyToken :=
  st.store.flatMap (fun q => mergeTokens q.mergeKey)

/-- A concrete finite encoding of the current store's exact keys. -/
@[expose] def State.keyEncoding (st : State) : WordEncoding :=
  WordEncoding.ofAlphabet st.keyAlphabet

theorem State.keyEncoding_covers (st : State) :
    ∀ q ∈ st.store, ∀ t ∈ mergeTokens q.mergeKey, t ∈ st.keyEncoding.alphabet :=
  fun q hq _t ht => List.mem_flatMap.mpr ⟨q,hq,ht⟩

/-- Concrete grouping of a finite store, with no injectivity assumption
on an infinite token alphabet. -/
@[expose] def State.groupedStoreConcrete (st : State) : List (List AUP) × Nat :=
  st.groupedStore st.keyEncoding

theorem State.groupedStoreConcrete_match (st : State) (hw : st.wellFormed) (hs : st.scoped)
    (q r : AUP) (hq : q ∈ st.store) (hr : r ∈ st.store) :
    (∃ g ∈ st.groupedStoreConcrete.1, q ∈ g ∧ r ∈ g) ↔
      ∃ f, PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f :=
  st.groupedStore_match hw hs st.keyEncoding q r hq hr st.keyEncoding_covers

theorem abstractFree_nodeSize (v : Symbol) (t : Term) (k : Nat) :
    (abstractFree v k t).nodeSize = t.nodeSize := by
  induction t generalizing k with
  | bound i => simp only [abstractFree]; split <;> rfl
  | free w => simp only [abstractFree]; split <;> rfl
  | const _ => rfl
  | lam a t ih => simp only [abstractFree,Term.nodeSize,ih]
  | app f x ihf ihx => simp only [abstractFree,Term.nodeSize,ihf,ihx]

theorem close_nodeSize (vs : List Symbol) (t : Term) :
    (close vs t).nodeSize = vs.length + t.nodeSize := by
  induction vs with
  | nil => simp [close]
  | cons v vs ih =>
    simp only [close,List.foldr_cons,Term.nodeSize,abstractFree_nodeSize,List.length_cons]
    change 1 + (close vs t).nodeSize = _
    rw [ih]
    omega

/-- The first-occurrence closure's argument count never exceeds the
original pair's size, even if the opening vector was much longer. -/
theorem mergeKey_binders_le (q : AUP) :
    (selectedOrder q.args [paired q.result q.left q.right]).length ≤ q.weight := by
  let ts := [paired q.result q.left q.right]
  let vs := selectedOrder q.args ts
  have nd : vs.Nodup := eraseDups_nodup _
  have sub : vs ⊆ q.left.freeOccurrences ++ q.right.freeOccurrences := by
    intro v hv
    have hm := (mem_selectedOrder q.args ts v).mp hv |>.1
    simpa [ts,occurrences,paired_occurrences] using hm
  have len := symbol_subset_length nd sub
  have l := q.left.freeOccurrences_length_le
  have r := q.right.freeOccurrences_length_le
  simp only [List.length_append] at len
  unfold AUP.weight
  exact Nat.le_trans len (Nat.add_le_add l r)

/-- Canonical paired closure serialization needs only linearly many
typed tokens, counting a symbol/type payload as one token. -/
theorem mergeTokens_size_bound (q : AUP) : (mergeTokens q.mergeKey).length ≤ 5*q.weight := by
  have t : (q.mergeKey.2).nodeSize ≤ 2*q.weight+1 := by
    unfold AUP.mergeKey
    simp only [close_nodeSize,paired,Term.nodeSize]
    have := mergeKey_binders_le q
    simp only [paired] at this
    unfold AUP.weight at *
    omega
  have size := q.mergeKey.2.appCount_lt_size
  have hleft := q.left.nodeSize_pos
  have hright := q.right.nodeSize_pos
  simp only [mergeTokens,List.length_cons,Term.tokens_length]
  unfold AUP.weight at *
  omega

theorem State.keyAlphabet_length_le (st : State) : st.keyAlphabet.length ≤ 5*weight st.store := by
  unfold State.keyAlphabet
  let qs := st.store
  change (qs.flatMap (fun q => mergeTokens q.mergeKey)).length ≤ 5*weight qs
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.length_append,weight_cons]
    have := mergeTokens_size_bound q
    omega

/-- The exact trie insertion charge for serialized words is the word
width times the number of typed tokens plus one per item. -/
theorem State.groupedStore_bitCharge (st : State) (enc : WordEncoding) :
    inputBitCharge (st.store.map fun q => (q.mergeBits enc,q)) ≤
      enc.width * (5*weight st.store) + st.store.length := by
  have aux (qs : List AUP) : inputBitCharge (qs.map fun q => (q.mergeBits enc,q)) ≤
      enc.width * (5*weight qs) + qs.length := by
    induction qs with
    | nil => simp [inputBitCharge,weight]
    | cons q qs ih =>
      simp only [List.map_cons,inputBitCharge,List.sum_cons,weight_cons,List.length_cons,
        AUP.mergeBits,WordEncoding.words_length] at ih ⊢
      have h := Nat.mul_le_mul_left enc.width (mergeTokens_size_bound q)
      rw [Nat.mul_add,Nat.mul_add]
      omega
  exact aux st.store

/-- Grouping is linear in serialized bit size, with an explicit
logarithmic-width token encoding available for the finite vocabulary.
This bound applies to trie visits after key construction, not to the
current list-based interning or closure-building implementation. -/
theorem State.groupedStore_visits_bound (st : State) (enc : WordEncoding) :
    (st.groupedStore enc).2 ≤ 3*(enc.width*(5*weight st.store)+st.store.length)+1 := by
  unfold State.groupedStore
  have h := bitGroups_visits_le (st.store.map fun q => (q.mergeBits enc,q))
  have b := st.groupedStore_bitCharge enc
  omega

end Papers.higher_order_pattern_anti_unification
