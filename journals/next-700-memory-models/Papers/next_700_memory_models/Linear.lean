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

public import Papers.next_700_memory_models.Finite
public import Papers.next_700_memory_models.Symbolic

public section

namespace Papers.next_700_memory_models.Linear

/-- Example 1. All finite heaps are well formed. At a given key `none` means absent,
`some none` means freed and `some (some v)` means allocated. -/
abbrev Heap := FMap Nat (Option Val)

/-- Example 4. An enumeration of the finite symbolic map. Duplicate addresses after
evaluation make its disjoint-union interpretation unsatisfiable. -/
abbrev Symbolic := List (Expr × Option Expr)

/-- A freed marker interprets as itself and an allocated cell must evaluate. -/
inductive Slot (θ : Env) : Option Expr → Option Val → Prop where
  | freed : Slot θ none none
  | live {e : Expr} {v} : e.eval θ = some v → Slot θ (some e) (some v)

/-- Example 5. Interpretation as the disjoint union of evaluated singleton maps. -/
@[expose] def Represents (θ : Env) (μ : Heap) : Symbolic → Prop
  | [] => μ = FMap.empty
  | (e, z) :: h => ∃ n v f, e.eval θ = some (.nat n) ∧ Slot θ z v ∧
      FMap.Union (FMap.single n v) f μ ∧ Represents θ f h

/-- Example 2, the two concrete lookup rules on p. 373:8. -/
inductive Lookup (μ : Heap) : String → List Val → Outcome → Heap → List Val → Prop where
  | hit {n v} : μ.get n = some (some v) → Lookup μ "lookup" [.nat n] .ok μ [v]
  | miss {n} : μ.get n = none →
      Lookup μ "lookup" [.nat n] .miss μ [.str "MissingCell", .nat n]

/-- Example 3, positive and negative resources. -/
inductive Resource : String → List Val → List Val → Heap → Prop where
  | cell {n v} : Resource "cell" [.nat n] [v] (FMap.single n (some v))
  | freed {n} : Resource "freed" [.nat n] [] (FMap.single n none)

/-- The missing-cell branch checks membership after evaluating all addresses. -/
@[expose] def absent (e : Expr) (h : Symbolic) : Condition :=
  ⟨e :: h.map Prod.fst, fun vs => ∃ n tail,
    vs = some (.nat n) :: tail ∧ some (.nat n) ∉ tail⟩

/-- Example 6. The successful rule branches over *all* entries.
Only the two lookup rules displayed on p. 373:12 are included here. -/
inductive SLookup (h : Symbolic) :
    String → List Expr → Outcome → Symbolic → Path → List Expr → Prop where
  | hit {e k v} : (k, some v) ∈ h →
      SLookup h "lookup" [e] .ok h [matchesArgs [e] [k]] [v]
  | miss {e} : SLookup h "lookup" [e] .miss h [absent e h] [.lit (.str "MissingCell"), e]

/-- Symbolic disjoint insertion, up to order of enumeration. -/
@[expose] def AddCell (k : Expr) (v : Option Expr) (f h : Symbolic) : Prop :=
  k ∉ f.map Prod.fst ∧ h.Perm ((k, v) :: f)

/-- Example 7. The required guard is true. The added guard remembers the match.
The freed case has no out-parameter. -/
inductive Take (o : Oracle) :
    String → List Expr → Symbolic → Bool → Read Symbolic → Prop where
  | cell {k v f h e} : AddCell k (some v) f h →
      Take o "cell" [e] h true ⟨o, [v], f, [], [matchesArgs [e] [k]]⟩
  | freed {k f h e} : AddCell k none f h →
      Take o "freed" [e] h true ⟨o, [], f, [], [matchesArgs [e] [k]]⟩

/-- Example 7. Production adds a fresh symbolic key with no extra path constraint. -/
inductive Give : String → List Expr → List Expr → Symbolic → Symbolic → Path → Prop where
  | cell {k v f h} : AddCell k (some v) f h → Give "cell" [k] [v] f h []
  | freed {k f h} : AddCell k none f h → Give "freed" [k] [] f h []

/-- §5.5 defines one nullary predicate with body `1 ↦ 1`. -/
@[expose] def foo (p : String) (i u : List Val) (μ : Heap) : Prop :=
  p = "foo" ∧ i = [] ∧ u = [] ∧ Resource "cell" [.nat 1] [.nat 1] μ

/-- Assemble the displayed examples. This instance isolates the two printed lookup
rules and successful consume/produce rules. In particular, no coverage claim about
the unprinted abort cases is needed for the §5.5 example. -/
@[expose] def lookupModel : Model Heap Symbolic where
  toPCM := FMap.pcm Nat (Option Val)
  action := Lookup
  concrete h := by cases h <;> decide
  resource := Resource
  pred := foo
  empty := []
  models := Represents
  modelsEmpty _ _ := Iff.rfl
  lv h := h.flatMap fun p => p.1.vars ++ p.2.toList.flatMap Expr.vars
  symbolic := SLookup
  stable h _ := by cases h <;> rfl
  consumeRes _ := Take
  produceRes := Give

variable {θ : Env} {μ : Heap} {h h' : Symbolic}

/-- Any enumeration gives the same concrete interpretation. -/
theorem represents_perm (p : h.Perm h') (a : Represents θ μ h) :
    Represents θ μ h' := by
  induction p generalizing μ with
  | nil => exact a
  | cons _ _ ih =>
    obtain ⟨n, v, f, e, s, j, rest⟩ := a
    exact ⟨n, v, f, e, s, j, ih rest⟩
  | swap =>
    obtain ⟨n, v, f, e, s, j, m, w, g, d, t, k, rest⟩ := a
    obtain ⟨x, jx, jw⟩ := lookupModel.swap k j
    exact ⟨m, w, x, d, t, jw, n, v, g, e, s, jx, rest⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ a)

/-- Lookup on a disjoint union preserves a present binding. -/
theorem lookup_left {a b w : Heap} {n : Nat} {v : Option Val}
    (j : FMap.Union a b w) (hv : a.get n = some v) : w.get n = some v := by
  rcases j n with ⟨h, _⟩ | ⟨_, h⟩
  · cases hv.symm.trans h
  · exact h.trans hv

/-- Each symbolic binding has a defined address and identifies its concrete binding. -/
theorem entry {e : Expr} {z : Option Expr} (r : Represents θ μ h) (mem : (e, z) ∈ h) :
    ∃ n v, e.eval θ = some (.nat n) ∧ Slot θ z v ∧ μ.get n = some v := by
  induction h generalizing μ with
  | nil => cases mem
  | cons a h ih =>
    obtain ⟨k, v, f, hk, hv, j, hf⟩ := r
    rcases List.mem_cons.mp mem with eq | rest
    · subst a
      exact ⟨k, v, hk, hv, lookup_left j (FMap.get_put _ _ _)⟩
    · obtain ⟨m, u, hm, hu, he⟩ := ih hf rest
      exact ⟨m, u, hm, hu, lookup_left (lookupModel.comm j) he⟩

/-- Conversely every concrete binding is explained by a symbolic cell. -/
theorem binding {n : Nat} {v : Option Val} (r : Represents θ μ h) (hv : μ.get n = some v) :
    ∃ k z, (k, z) ∈ h ∧ k.eval θ = some (.nat n) ∧ Slot θ z v := by
  induction h generalizing μ with
  | nil =>
    change μ = FMap.empty at r
    subst μ
    cases hv
  | cons a h ih =>
    obtain ⟨m, u, f, hm, hu, j, hf⟩ := r
    by_cases eq : n = m
    · subst m
      have h' := lookup_left j (FMap.get_put _ _ _)
      have eq := Option.some.inj (hv.symm.trans h')
      subst v
      exact ⟨a.1, a.2, List.mem_cons_self, hm, hu⟩
    · have no : (FMap.single m u).get n = none := FMap.get_other _ _ eq
      have present : f.get n = some v := by
        rcases j n with ⟨_, he⟩ | ⟨_, he⟩
        · exact he.symm.trans hv
        · cases hv.symm.trans (he.trans no)
      obtain ⟨k, z, mem, hk, hz⟩ := ih hf present
      exact ⟨k, z, List.mem_cons_of_mem _ mem, hk, hz⟩

/-- The missing-branch guard is equivalent to concrete absence, even with freed cells. -/
theorem absent_iff {e : Expr} (r : Represents θ μ h) :
    (absent e h).holds θ ↔ ∃ n, e.eval θ = some (.nat n) ∧ μ.get n = none := by
  simp only [Condition.holds, absent, List.map_cons, List.cons.injEq]
  constructor
  · rintro ⟨n, tail, ⟨he, rfl⟩, htail⟩
    refine ⟨n, he, ?_⟩
    cases hv : μ.get n with
    | none => rfl
    | some v =>
      obtain ⟨k, z, mem, hk, _⟩ := binding r hv
      exact (htail (List.mem_map.mpr ⟨k, List.mem_map.mpr ⟨(k, z), mem, rfl⟩, hk⟩)).elim
  · rintro ⟨n, he, hn⟩
    refine ⟨n, _, ⟨he, rfl⟩, ?_⟩
    intro htail
    obtain ⟨k, mem, hk⟩ := List.mem_map.mp htail
    obtain ⟨⟨l, z⟩, hl, rfl⟩ := List.mem_map.mp mem
    obtain ⟨m, u, hm, _, hu⟩ := entry r hl
    have eq : n = m := Val.nat.inj (Option.some.inj (hk.symm.trans hm))
    subst m
    cases hn.symm.trans hu

/-- The displayed rules satisfy the OX frame property by allowing a smaller miss. -/
theorem frame_ox : FrameOX lookupModel := by
  intro a f w n i o b u j act
  cases act with
  | @hit k v hv =>
    rcases j k with ⟨ha, _⟩ | ⟨_, h⟩
    · exact ⟨_, _, _, Lookup.miss ha, fun bad => (bad rfl).elim⟩
    · exact ⟨_, _, _, Lookup.hit (h.symm.trans hv), fun _ => ⟨rfl, rfl, j⟩⟩
  | @miss k hv =>
    have ha : a.get k = none := by
      rcases j k with ⟨ha, _⟩ | ⟨_, h⟩
      · exact ha
      · exact h.symm.trans hv
    exact ⟨_, _, _, Lookup.miss ha, fun _ => ⟨rfl, rfl, j⟩⟩

/-- A successful lookup survives adding a frame. -/
theorem frame_ux : FrameUX lookupModel := by
  intro a n i o b u f w act ok j
  cases act with
  | hit hv => exact ⟨w, j, Lookup.hit (lookup_left j hv)⟩
  | miss => exact (ok rfl).elim

/-- Evaluation of a singleton list. -/
theorem vals_single {e : Expr} {v : Val} :
    vals θ [e] = some [v] ↔ e.eval θ = some v := by
  cases he : e.eval θ <;> simp [vals, List.mapM_cons, he]

/-- Inversion of a singleton result. -/
theorem vals_one {es : List Expr} {v : Val} (h : vals θ es = some [v]) :
    ∃ e, es = [e] ∧ e.eval θ = some v := by
  match es with
  | [] => cases h
  | [e] => exact ⟨e, rfl, vals_single.mp h⟩
  | e :: f :: rest =>
    simp only [vals, List.mapM_cons] at h
    cases he : e.eval θ <;> cases hf : f.eval θ <;> cases hrest : rest.mapM (Expr.eval θ) <;>
      simp_all

/-- IProp. 3, OX for the displayed action rules. No new variables are needed. -/
theorem lookup_ox : ActionOX lookupModel := by
  intro θ a n vi k b vu h i act rep hi _
  cases act with
  | hit hv =>
    obtain ⟨e, rfl, he⟩ := vals_one hi
    obtain ⟨l, z, mem, hl, hz⟩ := binding rep hv
    cases hz with
    | live hu =>
      exact ⟨_, _, _, θ, SLookup.hit mem, fun _ _ => rfl,
        satPC_one.mpr (matches_iff.mpr ⟨_, vals_single.mpr he, vals_single.mpr hl⟩),
        rep, vals_single.mpr hu⟩
  | miss hv =>
    obtain ⟨e, rfl, he⟩ := vals_one hi
    refine ⟨_, _, _, θ, SLookup.miss, fun _ _ => rfl,
      satPC_one.mpr ((absent_iff rep).mpr ⟨_, he, hv⟩), rep, ?_⟩
    simp [vals, List.mapM_cons, Expr.eval, he]

/-- IProp. 3, UX. Both branches reconstruct the start from the output heap. -/
theorem lookup_ux : ActionUX lookupModel := by
  intro θ h n i k h' p u vi b vu act _ hi hp rep hu
  cases act with
  | hit mem =>
    obtain ⟨m, v, hk, hz, hv⟩ := entry rep mem
    cases hz with
    | live hv' =>
      obtain ⟨_, hi', hk'⟩ := matches_iff.mp (satPC_one.mp hp)
      have ei := Option.some.inj (hi.symm.trans (hi'.trans (hk'.symm.trans (vals_single.mpr hk))))
      have eu := Option.some.inj (hu.symm.trans (vals_single.mpr hv'))
      subst vi vu
      exact ⟨_, rep, Lookup.hit hv⟩
  | miss =>
    obtain ⟨m, he, hm⟩ := (absent_iff rep).mp (satPC_one.mp hp)
    have ei := Option.some.inj (hi.symm.trans (vals_single.mpr he))
    simp [vals, List.mapM_cons, Expr.eval, he] at hu
    subst vi vu
    exact ⟨_, rep, Lookup.miss hm⟩


/-- The only spatial component in this symbolic state is the folded predicate `foo`. -/
@[expose] def folded : Sym Symbolic := ⟨[], [], [⟨"foo", [], []⟩], []⟩

/-- Concrete interpretation of the body of `foo`. -/
@[expose] def oneCell : Heap := FMap.single 1 (some (.nat 1))

/-- §5.5. The folded predicate owns the entire heap. -/
theorem folded_models (θ : Env) : Models lookupModel θ [] oneCell folded := by
  refine ⟨?_, ?_, _, _, lookupModel.unit oneCell, rfl,
    oneCell, _, lookupModel.comm (lookupModel.unit _),
    ⟨[], [], rfl, rfl, rfl, rfl, rfl, Resource.cell⟩, rfl⟩
  · intro x e h
    cases h
  · simp [folded, SatPC]

/-- The concrete heap gives exactly the successful lookup. -/
theorem only_ok {k : Outcome} {w : Heap} {vs : List Val} :
    Lookup oneCell "lookup" [.nat 1] k w vs ↔ k = .ok ∧ w = oneCell ∧ vs = [.nat 1] := by
  constructor
  · intro act
    cases act with
    | hit hv =>
      change some (some (Val.nat 1)) = _ at hv
      cases hv
      exact ⟨rfl, rfl, rfl⟩
    | miss hm => cases hm
  · rintro ⟨rfl, rfl, rfl⟩
    exact .hit rfl

/-- An empty visible memory gives exactly the missing branch. -/
theorem only_miss {k : Outcome} {w : Symbolic} {p : Path} {vs : List Expr} :
    SLookup folded.mem "lookup" [.lit (.nat 1)] k w p vs ↔
      k = .miss ∧ w = [] ∧ p = [absent (.lit (.nat 1)) []] ∧
        vs = [.lit (.str "MissingCell"), .lit (.nat 1)] := by
  constructor
  · intro act
    cases act with
    | hit h => cases h
    | miss => exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact .miss

/-- The §5.5 example at the action boundary. The symbolic miss has a true guard yet
the concrete lookup succeeds. At command level the literal printed non-ok rule
changes the tag to err, an independent discrepancy. -/
theorem hidden_predicate (θ : Env) :
    Models lookupModel θ [] oneCell folded ∧
    Lookup oneCell "lookup" [.nat 1] .ok oneCell [.nat 1] ∧
    SLookup folded.mem "lookup" [.lit (.nat 1)] .miss []
      [absent (.lit (.nat 1)) []] [.lit (.str "MissingCell"), .lit (.nat 1)] ∧
    SatPC θ [absent (.lit (.nat 1)) []] ∧ ¬ Allowed .miss folded := by
  refine ⟨folded_models _, .hit rfl, .miss, satPC_one.mpr ⟨1, [], rfl, ?_⟩, ?_⟩
  · simp
  · simp [Allowed, folded]


/-- Evaluation to the empty list requires the empty tuple of expressions. -/
theorem vals_nil {es : List Expr} (h : vals θ es = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es =>
    cases he : e.eval θ <;> cases hv : es.mapM (Expr.eval θ) <;>
      simp [vals, List.mapM_cons, he, hv] at h

/-- Adding a concrete singleton requires a fresh symbolic address. -/
theorem fresh_key {k : Expr} {n : Nat} {v : Option Val} {w : Heap}
    (rep : Represents θ μ h) (hk : k.eval θ = some (.nat n))
    (j : FMap.Union (FMap.single n v) μ w) : k ∉ h.map Prod.fst := by
  intro mem
  obtain ⟨⟨l, z⟩, hl, rfl⟩ := List.mem_map.mp mem
  obtain ⟨m, u, hm, _, hu⟩ := entry rep hl
  have eq : n = m := Val.nat.inj (Option.some.inj (hk.symm.trans hm))
  subst m
  rcases j n with ⟨bad, _⟩ | ⟨bad, _⟩
  · rw [FMap.single, FMap.get_put] at bad
    cases bad
  · cases hu.symm.trans bad

/-- IProp. 4. Production covers every compatible singleton, including freed cells. -/
theorem give_ox : ProduceResOX lookupModel := by
  intro θ a b w h n i u vi vu rep hi hu res j
  cases res with
  | cell =>
    obtain ⟨k, rfl, hk⟩ := vals_one hi
    obtain ⟨v, rfl, hv⟩ := vals_one hu
    exact ⟨_, [], Give.cell ⟨fresh_key rep hk j, List.Perm.refl _⟩,
      ⟨_, _, _, hk, .live hv, j, rep⟩, by simp [SatPC]⟩
  | freed =>
    obtain ⟨k, rfl, hk⟩ := vals_one hi
    obtain rfl := vals_nil hu
    exact ⟨_, [], Give.freed ⟨fresh_key rep hk j, List.Perm.refl _⟩,
      ⟨_, _, _, hk, .freed, j, rep⟩, by simp [SatPC]⟩

/-- IProp. 4. A model of the produced heap supplies a compatible input and resource. -/
theorem give_ux : ProduceResUX lookupModel := by
  intro n i u h h' p θ vi vu w prod hi hu _ rep
  cases prod with
  | cell add =>
    obtain ⟨m, v, f, hm, hv, j, hf⟩ := represents_perm add.2 rep
    cases hv with
    | live he =>
      have ei := Option.some.inj (hi.symm.trans (vals_single.mpr hm))
      have eu := Option.some.inj (hu.symm.trans (vals_single.mpr he))
      subst vi vu
      exact ⟨_, _, j, Resource.cell, hf⟩
  | freed add =>
    obtain ⟨m, v, f, hm, hv, j, hf⟩ := represents_perm add.2 rep
    cases hv
    have ei := Option.some.inj (hi.symm.trans (vals_single.mpr hm))
    subst vi
    cases hu
    exact ⟨_, _, j, Resource.freed, hf⟩

/-- Positive-resource inversion. -/
theorem cell_inv {r : String} {i u : List Val} (h : Resource r i u μ) (hr : r = "cell") :
    ∃ n v, i = [.nat n] ∧ u = [v] ∧ μ = FMap.single n (some v) := by
  cases h with
  | cell => exact ⟨_, _, rfl, rfl, rfl⟩
  | freed => contradiction

/-- Negative-resource inversion. -/
theorem freed_inv {r : String} {i u : List Val} (h : Resource r i u μ) (hr : r = "freed") :
    ∃ n, i = [.nat n] ∧ u = [] ∧ μ = FMap.single n none := by
  cases h with
  | freed => exact ⟨_, rfl, rfl, rfl⟩
  | cell => contradiction

/-- IProp. 4. The equality retained by successful consumption suffices to reconstruct
the symbolic heap, even when the requested expression and chosen key differ. -/
theorem take_ux : ConsumeResUX lookupModel := by
  intro m o r i h q θ vs us a b w read hi hu hp rep res j
  cases read with
  | cell add =>
    obtain ⟨_, hi', hk'⟩ := matches_iff.mp (satPC_one.mp hp)
    have hk := hk'.trans (hi'.symm.trans hi)
    obtain ⟨_, _, rfl, rfl, rfl⟩ := cell_inv res rfl
    exact ⟨by simp [SatPC], represents_perm add.2.symm
      ⟨_, _, _, vals_single.mp hk, .live (vals_single.mp hu), j, rep⟩⟩
  | freed add =>
    obtain ⟨_, hi', hk'⟩ := matches_iff.mp (satPC_one.mp hp)
    have hk := hk'.trans (hi'.symm.trans hi)
    obtain ⟨_, rfl, rfl, rfl⟩ := freed_inv res rfl
    exact ⟨by simp [SatPC], represents_perm add.2.symm
      ⟨_, _, _, vals_single.mp hk, .freed, j, rep⟩⟩

end Papers.next_700_memory_models.Linear
