module

/- Source paper attribution (adapted work):
Åsmund Aqissiaq Arild Kløvstad, Eduard Kamburjan and Einar Broch Johnsen,
“Compositional Correctness and Completeness for Symbolic Partial Order Reduction”,
CONCUR 2023, article 9. https://doi.org/10.4230/LIPIcs.CONCUR.2023.9
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties.
This AI-assisted adaptation gives Lean definitions, proofs and checks. No endorsement
by the authors is implied. See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_por.Direct

public section

namespace Papers.compositional_symbolic_por

namespace Search

/-! A separate executable check of Example 2.9. The search counts trace values
rather than schedules of the silent administrative steps. -/

/-- Enumerate the non-contextual successors. -/
@[expose] def heads (t : Sym) : Stmt → List (Stmt × Sym)
  | .assign x e => [(.skip, t.snoc (.write ⟨x, e⟩))]
  | .cond b p q => [(p, t.snoc (.test b)), (q, t.snoc (.test (.neg b)))]
  | .loop b p => [(.seq p (.loop b p), t.snoc (.test b)), (.skip, t.snoc (.test (.neg b)))]
  | .seq .skip p => [(p, t)]
  | .par .skip .skip => [(.skip, t)]
  | _ => []

variable {s r : Stmt} {t u : Sym}

/-- Membership among the heads is exactly a Figure 3 head step. -/
theorem heads_iff : (r, u) ∈ heads t s ↔ SHead s t r u := by
  constructor
  · intro h
    unfold heads at h
    split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    · rcases h with ⟨rfl, rfl⟩
      exact .assign
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .yes
      · exact .no
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .enter
      · exact .exit
    · rcases h with ⟨rfl, rfl⟩
      exact .seq
    · rcases h with ⟨rfl, rfl⟩
      exact .par
  · intro h
    cases h <;> simp [heads]

/-- Head steps at all allowed positions. -/
@[expose] def nextSteps (t : Sym) (s : Stmt) : List (Stmt × Sym) :=
  heads t s ++ match s with
  | .seq p q => (nextSteps t p).map (fun z => (.seq z.1 q, z.2))
  | .par p q =>
    (nextSteps t p).map (fun z => (.par z.1 q, z.2)) ++
    (nextSteps t q).map (fun z => (.par p z.1, z.2))
  | _ => []

/-- Every Figure 3 symbolic step is enumerated. -/
theorem next_complete (step : SStep s t r u) : (r, u) ∈ nextSteps t s := by
  cases step with
  | ctx c head =>
    induction c with
    | hole =>
      unfold nextSteps
      exact List.mem_append.mpr (.inl (heads_iff.mpr head))
    | seq c b ih =>
      rw [Context.plug, nextSteps]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | left c b ih =>
      rw [Context.plug, nextSteps]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))))
    | right a c ih =>
      rw [Context.plug, nextSteps]
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))))

/-- Every enumerated successor comes from a Figure 3 symbolic step. -/
theorem next_sound (h : (r, u) ∈ nextSteps t s) : SStep s t r u := by
  induction s generalizing r with
  | seq a b ih _ =>
    rw [nextSteps] at h
    rcases List.mem_append.mp h with d | d
    · exact .ctx .hole (heads_iff.mp d)
    · obtain ⟨⟨p, q⟩, k, eq⟩ := List.mem_map.mp d
      cases eq
      cases ih k with
      | ctx c e => exact .ctx (.seq c b) e
  | par a b ih jh =>
    rw [nextSteps] at h
    rcases List.mem_append.mp h with d | d
    · exact .ctx .hole (heads_iff.mp d)
    rcases List.mem_append.mp d with m | m
    · obtain ⟨⟨p, q⟩, k, eq⟩ := List.mem_map.mp m
      cases eq
      cases ih k with
      | ctx c e => exact .ctx (.left c b) e
    · obtain ⟨⟨p, q⟩, k, eq⟩ := List.mem_map.mp m
      cases eq
      cases jh k with
      | ctx c e => exact .ctx (.right a c) e
  | _ =>
    unfold nextSteps at h
    exact .ctx .hole (heads_iff.mp (by simpa only [List.append_nil] using h))

/-- True exactly when no path continues past the budget. -/
@[expose] def bounded : Nat → Stmt → Sym → Bool
  | 0, p, a => (nextSteps a p).isEmpty
  | n + 1, p, a => (nextSteps a p).all (fun z => bounded n z.1 z.2)

/-- Include the trace of a zero-step terminating path, if present. -/
@[expose] def finish (t : Sym) : Stmt → List Sym
  | .skip => [t]
  | _ => []

/-- Accumulate the traces of terminating symbolic runs up to the given depth. -/
@[expose] def terminals : Nat → Stmt → Sym → List Sym
  | 0, p, a => finish a p
  | n + 1, p, a =>
    finish a p ++ (nextSteps a p).flatMap (fun z => terminals n z.1 z.2)

/-- Splitting a run by its first step. -/
theorem split_run (d : Run SStep s t r u) :
    (s = r ∧ t = u) ∨ ∃ p w, SStep s t p w ∧ Run SStep p w r u := by
  induction d with
  | refl => exact .inl ⟨rfl, rfl⟩
  | snoc _ last ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨p, w, h, d⟩
    · exact .inr ⟨_, _, last, .refl⟩
    · exact .inr ⟨_, _, h, .snoc d last⟩

/-- Prepending a step. -/
theorem prepend {p : Stmt} {w : Sym} (d : SStep s t p w) (path : Run SStep p w r u) :
    Run SStep s t r u := by
  induction path with
  | refl => exact .snoc .refl d
  | snoc _ h ih => exact .snoc (ih d) h

/-- Zero-step success requires skip and the same trace. -/
theorem finish_iff : u ∈ finish t s ↔ s = .skip ∧ t = u := by
  cases s <;> simp [finish, eq_comm]

/-- Soundness does not require a sufficient search bound. -/
theorem terminals_sound {n : Nat} (h : u ∈ terminals n s t) : Run SStep s t .skip u := by
  induction n generalizing s t with
  | zero =>
    obtain ⟨rfl, rfl⟩ := finish_iff.mp h
    exact .refl
  | succ n ih =>
    rcases List.mem_append.mp h with k | k
    · obtain ⟨rfl, rfl⟩ := finish_iff.mp k
      exact .refl
    obtain ⟨⟨p, w⟩, d, z⟩ := List.mem_flatMap.mp k
    exact prepend (next_sound d) (ih z)

/-- A checked bound makes the search complete for all terminating paths. -/
theorem terminals_complete {n : Nat} (b : bounded n s t = true) (d : Run SStep s t .skip u) :
    u ∈ terminals n s t := by
  induction n generalizing s t with
  | zero =>
    rcases split_run d with h | ⟨p, w, step, _⟩
    · exact finish_iff.mpr h
    · have he : nextSteps t s = [] := List.isEmpty_iff.mp b
      have hm := next_complete step
      simp [he] at hm
  | succ n ih =>
    rcases split_run d with h | ⟨p, w, step, path⟩
    · exact List.mem_append.mpr (.inl (finish_iff.mpr h))
    have hm := next_complete step
    have bound := List.all_eq_true.mp b (p, w) hm
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(p, w), hm, ih bound path⟩))

end Search

end Papers.compositional_symbolic_por
