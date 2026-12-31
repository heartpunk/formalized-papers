module

/- Baumgartner, Kutsia, Levy, Villaret (2017), §5, Theorem 5.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Construct the word-input representation separately from the RAM traversal. -/
public import Papers.higher_order_pattern_anti_unification.LinkCost

public section
namespace Papers.higher_order_pattern_anti_unification.Compact.Words

/-- One dictionary entry per symbol or binder annotation occurrence.
The result code for a live binder shares its lambda's type index. -/
@[expose] def atoms : Term → List KeyToken → List KeyToken
  | .bound _, acc => acc
  | .const v, acc => .const v :: acc
  | .free v, acc => .free v :: acc
  | .lam a t, acc => .lam a :: atoms t acc
  | .app f x, acc => atoms f (atoms x acc)

theorem atoms_append (t : Term) (acc : List KeyToken) :
    atoms t acc = atoms t [] ++ acc := by
  induction t generalizing acc with
  | lam a t ih => simp only [atoms,List.cons_append,ih acc]
  | app f x ih jh =>
    rw [atoms,atoms,ih,ih (atoms x []),jh acc,List.append_assoc]
  | _ => rfl

theorem atoms_size (t : Term) (acc : List KeyToken) :
    (atoms t acc).length ≤ t.nodeSize + acc.length := by
  induction t generalizing acc with
  | lam a t ih =>
    have := ih acc
    simp only [atoms,List.length_cons,Term.nodeSize]
    omega
  | app f x ih jh =>
    have := ih (atoms x acc)
    have := jh acc
    rw [atoms,Term.nodeSize]
    omega
  | _ => simp [atoms,Term.nodeSize] <;> omega

/-- The two trees share one namespace. No allocation indexed by the
largest character code, type size or external symbol number. -/
@[expose] def vocabulary (t s : Term) := atoms t (atoms s [])

theorem vocabulary_size (t s : Term) :
    (vocabulary t s).length ≤ t.nodeSize + s.nodeSize := by
  have h := atoms_size s []
  simp only [List.length_nil,Nat.add_zero] at h
  exact Nat.le_trans (atoms_size _ _) (Nat.add_le_add_left h _)

/-- Record occurrence offsets by exact type and symbol keys. A right-to-left
insertion order exposes the first offset at every terminal. -/
@[expose] def build : List KeyToken → Nat → BitTrie Nat × Nat
  | [], _ => (.empty,0)
  | x :: xs, n =>
    let d := build xs (n+1)
    let r := d.1.insert (Indexed.key x) n
    (r.1,d.2 + r.2)

theorem build_visits (xs : List KeyToken) (n : Nat) :
    (build xs n).2 = Indexed.volume xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [build]
    simp only [BitTrie.insert_visits, ih, Indexed.volume,List.map_cons,List.sum_cons]
    exact Nat.add_comm _ _

theorem offset (xs : List KeyToken) (n : Nat) (x : KeyToken) :
    ((build xs n).1.lookup (Indexed.key x)).head? =
      if x ∈ xs then some (n + xs.findIdx (fun z => decide (z = x))) else none := by
  induction xs generalizing n with
  | nil => simp [build,BitTrie.lookup]
  | cons y ys ih =>
    rw [build]
    simp only [BitTrie.lookup_insert,List.findIdx_cons]
    by_cases e : y = x
    · subst y; simp
    · have ne : Indexed.key y ≠ Indexed.key x := fun h => e (Indexed.key_inj _ _ h)
      simp [ne,ih,e,Ne.symm e,Nat.add_assoc,Nat.add_comm 1]

/-- A total extension for proofs involving subterms outside a dictionary.
Input occurrences always take the bounded branch of rank. -/
@[expose] def escape : List Bool → Nat
  | [] => 0
  | false :: bs => 2*escape bs + 1
  | true :: bs => 2*escape bs + 2

theorem escape_inj (xs ys : List Bool) (h : escape xs = escape ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp only [escape] at h <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp only [escape] at h <;> omega
    | cons y ys =>
      cases x <;> cases y <;> simp only [escape] at h <;>
        first | omega | exact congrArg _ (ih ys (by omega))

/-- Natural-number pointer lookup, with the full payload read only at ingestion. -/
@[expose] def rank (d : BitTrie Nat) (len : Nat) (x : KeyToken) :=
  let k := Indexed.key x
  match (d.lookup k).head? with
  | some i => i
  | none => len + escape k

/-- Semantic name for reading an identifier from the completed dictionary. -/
@[expose] def code (xs : List KeyToken) := rank (build xs 0).1 xs.length

theorem code_lt (xs : List KeyToken) (x : KeyToken) (h : x ∈ xs) :
    code xs x < xs.length := by
  simp only [code,rank,offset,h,↓reduceIte,Nat.zero_add]
  exact List.findIdx_lt_length_of_exists (p := fun z => decide (z = x)) ⟨x,h,decide_eq_true rfl⟩

theorem code_get (xs : List KeyToken) (x : KeyToken) (h : x ∈ xs) :
    xs[code xs x]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [code,rank,offset,h,↓reduceIte,Nat.zero_add,List.findIdx_cons]
    by_cases e : y = x
    · subst y; simp
    · have m := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have eq := ih m
      simp only [code,rank,offset,m,↓reduceIte,Nat.zero_add] at eq
      simpa [e] using eq

theorem code_inj (xs : List KeyToken) (x y : KeyToken) (h : code xs x = code xs y) : x = y := by
  by_cases u : x ∈ xs
  · have lt := code_lt xs x u
    by_cases v : y ∈ xs
    · have eq := code_get xs x u
      rw [h,code_get xs y v] at eq
      exact Option.some.inj eq.symm
    · rw [h] at lt
      simp only [code,rank,offset,v,↓reduceIte] at lt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) lt)
  · by_cases v : y ∈ xs
    · have lt := code_lt xs y v
      rw [← h] at lt
      simp only [code,rank,offset,u,↓reduceIte] at lt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) lt)
    · simp only [code,rank,offset,u,v,↓reduceIte] at h
      exact Indexed.key_inj _ _ (escape_inj _ _ (Nat.add_left_cancel h))

/-- A sidecar following the syntax tree. All labels here are words.
Symbols and types themselves stay reachable through the unmodified tree. -/
inductive Tags where
  | bound
  | symbol (id : Nat)
  | lam (id : Nat) (body : Tags)
  | app (fn arg : Tags)

/-- Annotate occurrences once at the raw input boundary. -/
@[expose] def annotate (id : KeyToken → Nat) : Term → Tags
  | .bound _ => .bound
  | .const v => .symbol (id (.const v))
  | .free v => .symbol (id (.free v))
  | .lam a t => .lam (id (.lam a)) (annotate id t)
  | .app f x => .app (annotate id f) (annotate id x)

/-- Bound the alphabet of an actual annotated tree. -/
@[expose] def Fits (n : Nat) : Tags → Prop
  | .bound => True
  | .symbol i => i < n
  | .lam i t => i < n ∧ Fits n t
  | .app f x => Fits n f ∧ Fits n x

theorem annotate_fits (xs : List KeyToken) (t : Term) (h : atoms t [] ⊆ xs) :
    Fits xs.length (annotate (code xs) t) := by
  induction t with
  | bound i => exact True.intro
  | const v | free v => exact code_lt xs _ (h List.mem_cons_self)
  | lam a t ih =>
    exact ⟨code_lt xs _ (h List.mem_cons_self),ih (fun _ m => h (List.mem_cons_of_mem _ m))⟩
  | app f x ih jh =>
    rw [atoms,atoms_append] at h
    exact ⟨ih (fun _ m => h (List.mem_append_left _ m)),
      jh (fun _ m => h (List.mem_append_right _ m))⟩

theorem annotate_rename (id : KeyToken → Nat) (t : Term) (ρ : BinderMap) :
    annotate id (t.renameBound ρ) = annotate id t := by
  induction t generalizing ρ with
  | lam a t ih => simp only [Term.renameBound,annotate,ih]
  | app f x ih jh => simp only [Term.renameBound,annotate,ih,jh]
  | _ => rfl

/-- A subtree pointer and its matching word tree pointer. -/
abbrev Ref := Term × Tags

/-- Canonical reference; proofs only use the dictionary at this boundary. -/
@[expose] def ref (xs : List KeyToken) (t : Term) : Ref := (t,annotate (code xs) t)

/-- Ingest arbitrary strings and recursive arrow types, retaining the original
tree pointers and caching the ranks for the subsequent word operations. -/
@[expose] def encode (t s : Term) : Ref × Ref :=
  let xs := vocabulary t s
  let d := build xs 0
  let id := rank d.1 xs.length
  ((t,annotate id t),(s,annotate id s))

theorem encode_spec (t s : Term) :
    let xs := vocabulary t s
    let r := encode t s
    r = (ref xs t,ref xs s) ∧ xs.length ≤ t.nodeSize + s.nodeSize ∧
      Fits xs.length r.1.2 ∧ Fits xs.length r.2.2 := by
  refine ⟨rfl,vocabulary_size t s,annotate_fits _ _ ?_,annotate_fits _ _ ?_⟩
  · rw [vocabulary,atoms_append t (atoms s [])]
    exact fun _ m => List.mem_append_left _ m
  · rw [vocabulary,atoms_append t (atoms s [])]
    exact fun _ m => List.mem_append_right _ m

end Papers.higher_order_pattern_anti_unification.Compact.Words
