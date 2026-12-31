module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Remark 2 and Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Any bounded collision-free input numbering works. No dictionary is
required by the word algorithm. -/
public import Papers.higher_order_pattern_anti_unification.Projected

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- Recover one inverse slot for the proof. App is never an input atom. -/
@[expose] def inverse (id : KeyToken → Nat) (i : Nat) : List KeyToken → KeyToken
  | [] => .app
  | x :: xs => if id x = i then x else inverse id i xs

theorem no_app (t : Term) (acc : List KeyToken) (h : KeyToken.app ∉ acc) :
    KeyToken.app ∉ atoms t acc := by
  induction t generalizing acc with
  | lam a t ih => simp [atoms,ih acc h]
  | app f x ih jh => exact ih _ (jh _ h)
  | _ => simp [atoms,h]

theorem inverse_hit (id : KeyToken → Nat) (i : Nat) (xs : List KeyToken)
    (x : KeyToken) (hx : x ∈ xs) (hit : id x = i)
    (inj : ∀ y ∈ xs, id y = i → y = x) : inverse id i xs = x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [inverse]
    split
    · exact inj _ List.mem_cons_self (by assumption)
    · rename_i ne
      exact ih ((List.mem_cons.mp hx).resolve_left (fun e => ne (e ▸ hit)))
        (fun v m => inj v (List.mem_cons_of_mem _ m))

theorem inverse_index (id : KeyToken → Nat) (i : Nat) (xs : List KeyToken)
    (x : KeyToken) (hx : x ≠ .app) (hit : inverse id i xs = x) : id x = i := by
  induction xs with
  | nil => exact False.elim (hx hit.symm)
  | cons y ys ih =>
    rw [inverse] at hit
    split at hit
    · subst y; assumption
    · exact ih hit

theorem annotate_agree (id rank : KeyToken → Nat) (t : Term)
    (h : ∀ x ∈ atoms t [], id x = rank x) : annotate id t = annotate rank t := by
  induction t with
  | bound => rfl
  | const v => rw [annotate,annotate,h (.const v) List.mem_cons_self]
  | free v => rw [annotate,annotate,h (.free v) List.mem_cons_self]
  | lam a t ih =>
    rw [annotate,annotate,h (.lam a) List.mem_cons_self,
      ih (fun x m => h x (List.mem_cons_of_mem _ m))]
  | app f x ih jh =>
    rw [atoms,atoms_append] at h
    rw [annotate,annotate,ih (fun z m => h z (List.mem_append_left _ m)),
      jh (fun z m => h z (List.mem_append_right _ m))]

/-- Invert the numbering in the proof only. The implementation consumes
the supplied words directly and never runs this potentially expensive search. -/
theorem layout (id : KeyToken → Nat) (n : Nat) (t s : Term)
    (bound : ∀ x ∈ vocabulary t s, id x < n)
    (inj : ∀ x ∈ vocabulary t s, ∀ y ∈ vocabulary t s, id x = id y → x = y) :
    ∃ xs : List KeyToken, xs.length = n ∧ Covers xs t s ∧
      (t,annotate id t) = ref xs t ∧ (s,annotate id s) = ref xs s := by
  let vs := vocabulary t s
  let xs := (List.range n).map (fun i => inverse id i vs)
  have read (i : Nat) (lt : i < n) : xs[i]? = some (inverse id i vs) := by
    simp [xs,lt]
  have hit (x : KeyToken) (hx : x ∈ vs) : xs[id x]? = some x := by
    rw [read _ (bound x hx),inverse_hit id (id x) vs x hx rfl (fun y h => inj y h x hx)]
  have incl : vs ⊆ xs := fun {_} m => List.mem_of_getElem? (hit _ m)
  have eq (x : KeyToken) (h : x ∈ vs) : id x = code xs x := by
    have ne : x ≠ .app := by
      intro e; subst x
      exact no_app t _ (no_app s _ (by simp)) h
    have lt := code_lt xs x (incl h)
    have size : xs.length = n := by simp [xs]
    have he := code_get xs x (incl h)
    rw [read _ (by omega)] at he
    exact inverse_index _ _ _ _ ne (Option.some.inj he)
  obtain ⟨l,r⟩ := canonical_covers t s
  refine ⟨xs,by simp [xs],⟨fun _ h => incl (l h),fun _ h => incl (r h)⟩,?_,?_⟩
  · rw [annotate_agree id (code xs) t (fun x h => eq x (l h))]; rfl
  · rw [annotate_agree id (code xs) s (fun x h => eq x (r h))]; rfl

/-- For arbitrary bounded IDs injective on the two input alphabets jointly.
The count is linear in input nodes plus address range. -/
theorem compute_labelled (id : KeyToken → Nat) (n : Nat) {a : Ty} {t s : Term}
    (ht : LongNormal [] t a) (hs : LongNormal [] s a)
    (bound : ∀ x ∈ vocabulary t s, id x < n)
    (inj : ∀ x ∈ vocabulary t s, ∀ y ∈ vocabulary t s, id x = id y → x = y) :
    let r := compute (t,annotate id t) (s,annotate id s)
    r.2 ≤ 144*(t.nodeSize+s.nodeSize)+4*n+7 ∧
    ∃ tree, r.1 = some tree ∧
      let p := tree.render (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences))
      Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨xs,len,cover,l,r⟩ := layout id n t s bound inj
  rw [l,r,← len]
  exact compute_least xs ht hs cover

/-- The supplied encoder uses at most N slots. The theorem starts at the
encoded trees, ending after the local calls are in the output tree. -/
theorem compute_encoded {a : Ty} {t s : Term} (ht : LongNormal [] t a)
    (hs : LongNormal [] s a) :
    let input := encode t s
    let r := compute input.1 input.2
    r.2 ≤ 148*(t.nodeSize+s.nodeSize)+7 ∧
    ∃ tree, r.1 = some tree ∧
      let p := tree.render (maxNameBytes (t.freeOccurrences ++ s.freeOccurrences))
      Pattern [] p a ∧ Generalizes a p t ∧ Generalizes a p s ∧
      ∀ u, Pattern [] u a → Generalizes a u t → Generalizes a u s → Generalizes a u p := by
  obtain ⟨cost,least⟩ := compute_least _ ht hs (canonical_covers _ _)
  have size := vocabulary_size t s
  rw [(encode_spec t s).1]
  exact ⟨by dsimp only; omega,least⟩

end Papers.higher_order_pattern_anti_unification.Compact.Words
