module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Consumption

@[expose] public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning

mutual
  /-- Structural equality descends through every nested list value. -/
  def valueEq (a b : Val) : Decidable (a = b) := by
    cases a <;> cases b <;> try (apply isFalse; intro h; contradiction)
    case null.null => exact isTrue rfl
    case list.list xs ys =>
      exact match valuesEq xs ys with
      | .isTrue h => isTrue (congrArg Val.list h)
      | .isFalse h => isFalse (fun eq => h (Val.list.inj eq))
    all_goals
      rename_i x y
      exact if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)

  /-- Equality of the contents of a nested list value. -/
  def valuesEq (xs ys : List Val) : Decidable (xs = ys) :=
    match xs, ys with
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | a :: l, b :: r =>
      match valueEq a b, valuesEq l r with
      | .isTrue e, .isTrue f => isTrue (by rw [e, f])
      | .isFalse e, _ => isFalse (fun h => e (List.cons.inj h).1)
      | _, .isFalse f => isFalse (fun h => f (List.cons.inj h).2)
end

/-- Equality for the package's value language, including lists. -/
instance : DecidableEq Val := valueEq
deriving instance DecidableEq for Cell

namespace CSE.PlanSearch

deriving instance DecidableEq for Piece
deriving instance DecidableEq for Key

/-- The supplied list denotes the entire path condition, without a fuel bound. -/
structure Cursor where
  /-- Active logical substitution, including all outputs learned so far. -/
  sub : Sub
  /-- Store carried through matching. -/
  sto : Env → Option Store
  /-- Remaining resource occurrences. -/
  res : Res
  /-- All valuations satisfying the path condition. -/
  worlds : List Env

/-- Interpret a cursor in the symbolic semantics. -/
def Cursor.state (c : Cursor) : Sym := ⟨c.sto, c.res, fun z => z ∈ c.worlds⟩

/-- Select an occurrence, preserving order among the others. -/
def spatial {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (spatial xs).map (fun r => (r.1, x :: r.2))

/-- Include the virtual unit of the pure rule. -/
def choices (xs : Res) : List (Chunk × Res) :=
  ((fun _ => some .pure), xs) :: spatial xs

/-- Executable version of the strict target evaluation in checkOut. -/
def strict (i : Instr) (σ : Logic) : Option Piece :=
  if i.target.vars.all (fun n => (σ n).isSome) then
    i.target.run (restrict σ i.target.vars)
  else none

/-- Check ins without assuming the chosen resource is defined. -/
def fits (i : Instr) (θ : Sub) (x : Chunk) (z : Env) : Bool :=
  match x z with
  | none => false
  | some v => decide (i.ins (θ.val z) = some v.key)

/-- Evaluate the target after computing the new substitution. -/
def agrees (i : Instr) (θ : Sub) (x : Chunk) (z : Env) : Bool :=
  decide (strict i ((i.learn θ x).val z) = x z)

/-- OX checks for a missing key or any incompatible matching output. -/
def safe (i : Instr) (c : Cursor) (z : Env) : Bool :=
  let xs := choices c.res
  (i.ins (c.sub.val z)).isSome &&
    xs.any (fun r => fits i c.sub r.1 z) &&
    xs.all (fun r => !(fits i c.sub r.1 z) || agrees i c.sub r.1 z)

/-- The candidate path after testing ins and learned outs. -/
def advance (i : Instr) (c : Cursor) (r : Chunk × Res) : Cursor :=
  ⟨i.learn c.sub r.1, c.sto, r.2,
    c.worlds.filter (fun z => fits i c.sub r.1 z && agrees i c.sub r.1 z)⟩

/-- UX cuts individual paths. In OX an abort anywhere rejects the entire batch.
`some []` is a committed empty batch, distinct from `none`. -/
def step (m : Mode) (i : Instr) (c : Cursor) : Option (List Cursor) :=
  let ok := match m with
    | .ux => true
    | .ox => c.worlds.all (safe i c)
  if ok then
    some (((choices c.res).map (advance i c)).filter (fun y => !y.worlds.isEmpty))
  else none

/-- All children must succeed. Flatten successful batches in parent order. -/
def batch (f : Cursor → Option (List Cursor)) : List Cursor → Option (List Cursor)
  | [] => some []
  | x :: xs => do
    let front ← f x
    let back ← batch f xs
    return front ++ back

/-- Sequence the rest of the plan on every resulting cursor. -/
def run (m : Mode) : List Instr → Cursor → Option (List Cursor)
  | [], c => some [c]
  | i :: l, c => do
    let xs ← step m i c
    batch (run m l) xs

variable {c : Cursor} {i : Instr} {z : Env} {θ : Sub} {x : Chunk} {r u : Res}

/-- Strict evaluation computes precisely the expression used in the assertion logic. -/
theorem strict_eq (i : Instr) (σ : Logic) : strict i σ = i.target.eval σ := by
  have test : (i.target.vars.all (fun n => (σ n).isSome)) = true ↔ bound σ i.target.vars := by
    simp [List.all_eq_true, Option.isSome_iff_exists, bound]
  unfold strict Term.eval
  split <;> rename_i h
  · rw [ite_eq_left (test.mp h)]
  · rw [ite_eq_right (fun f => h (test.mpr f))]

/-- The executable comparison coincides with the semantic output condition. -/
theorem agrees_iff : agrees i θ x z = true ↔ checkOut i θ x z := by
  simp [agrees, strict_eq, checkOut]

/-- Matching the input also witnesses its definedness. -/
theorem fits_iff : fits i θ x z = true ↔ ∃ v, x z = some v ∧ i.ins (θ.val z) = some v.key := by
  unfold fits
  cases x z <;> simp

/-- Any enumerated spatial occurrence can be moved to the front. -/
theorem spatial_perm {α : Type} {x : α} {r u : List α}
    (h : (x, u) ∈ spatial r) : r.Perm (x :: u) := by
  induction r generalizing u with
  | nil => cases h
  | cons a l ih =>
    simp only [spatial, List.mem_cons, List.mem_map] at h
    rcases h with eq | ⟨⟨y, ys⟩, hy, eq⟩
    · cases eq; exact .refl _
    · cases eq
      exact ((ih hy).cons a).trans (.swap _ _ _)

/-- Every occurrence is visited and retains its original relative frame order. -/
theorem spatial_mem (h : x ∈ r) : ∃ u, (x, u) ∈ spatial r := by
  induction r with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with eq | ht
    · subst x; exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨u, hu⟩ := ih ht
      exact ⟨a :: u, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x, u), hu, rfl⟩)⟩

/-- Choices implement the virtual unit and spatial rules. -/
theorem pick_of_mem (h : (x, u) ∈ choices r) : ∃ a, Pick r x a u := by
  rcases List.mem_cons.mp h with h | h
  · cases h; exact ⟨_, .unit⟩
  · exact ⟨_, .spatial (spatial_perm h)⟩

/-- A semantic pick can reorder the frame freely. Enumeration keeps one ordering. -/
theorem pick_mem {s a : Res} (p : s.Perm r) (h : Pick s x a u) :
    ∃ b, (x, b) ∈ choices r ∧ u.Perm b := by
  cases h with
  | unit => exact ⟨_, List.mem_cons_self, p⟩
  | spatial q =>
    obtain ⟨b, hb⟩ := spatial_mem ((q.symm.trans p).mem_iff.mp List.mem_cons_self)
    exact ⟨_, List.mem_cons_of_mem _ hb,
      List.Perm.cons_inv ((q.symm.trans p).trans (spatial_perm hb))⟩

/-- `safe` requires readiness, a match and agreement on every matching occurrence. -/
theorem safe_iff : safe i c z = true ↔ ready i c.sub z ∧
    (∃ r ∈ choices c.res, fits i c.sub r.1 z = true) ∧
    ∀ r ∈ choices c.res, fits i c.sub r.1 z = true → checkOut i c.sub r.1 z := by
  have logic (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [safe, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, logic, agrees_iff,
    Option.isSome_iff_exists, ready, and_assoc]

private theorem failing {α : Type} {xs : List α} {f : α → Bool}
    (h : xs.all f ≠ true) : ∃ y ∈ xs, f y ≠ true := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    by_cases ha : f a = true
    · obtain ⟨y, hy, bad⟩ := ih (by simpa [ha] using h)
      exact ⟨y, List.mem_cons_of_mem _ hy, bad⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private theorem unsafe_fault (h : c.worlds.all (safe i c) ≠ true) :
    Fault i c.sub c.state := by
  by_cases ok : c.worlds.all (fun z => (i.ins (c.sub.val z)).isSome) = true
  · have valid : ∀ z, c.state.pc z → ready i c.sub z := by
      intro z hz
      exact Option.isSome_iff_exists.mp (List.all_eq_true.mp ok z hz)
    obtain ⟨z, hz, bad⟩ := failing h
    by_cases hit : (choices c.res).any (fun r => fits i c.sub r.1 z) = true
    · have no : (choices c.res).all (fun r =>
          !fits i c.sub r.1 z || agrees i c.sub r.1 z) ≠ true := by
        intro yes
        apply bad
        have hready : (i.ins (c.sub.val z)).isSome = true := List.all_eq_true.mp ok z hz
        simp only [safe, hready, hit, yes, Bool.and_self]
      obtain ⟨⟨x, b⟩, mem, err⟩ := failing no
      obtain ⟨a, pick⟩ := pick_of_mem mem
      have key : fits i c.sub x z = true := by
        by_cases ht : fits i c.sub x z = true
        · exact ht
        · simp [ht] at err
      exact .output valid pick ⟨z, ⟨hz, fits_iff.mp key⟩, fun f =>
        err (by simp [agrees_iff.mpr f])⟩
    · refine .missing valid ⟨z, hz, ?_⟩
      rintro ⟨x, a, b, hp, hb⟩
      obtain ⟨w, hw, _⟩ := pick_mem (List.Perm.refl _) hp
      exact hit (List.any_eq_true.mpr ⟨(x, w), hw, fits_iff.mpr hb.2⟩)
  · obtain ⟨z, hz, bad⟩ := failing ok
    exact .input ⟨z, hz, fun f => bad (Option.isSome_iff_exists.mpr f)⟩

/-- Representation allows the arbitrary residue order of the spatial Pick rule. -/
def Represents (c : Cursor) (θ : Sub) (s : Sym) : Prop :=
  θ = c.sub ∧ s.sto = c.sto ∧ s.res.Perm c.res ∧ s.pc = c.state.pc

theorem Represents.self (c : Cursor) : Represents c c.sub c.state :=
  ⟨rfl, rfl, .refl _, rfl⟩

private theorem safe_no_fault {s : Sym} (rep : Represents c θ s)
    (h : c.worlds.all (safe i c) = true) : ¬ Fault i θ s := by
  rcases rep with ⟨rfl, _, p, eq⟩
  have valid {z} (hz : s.pc z) :=
    safe_iff.mp (List.all_eq_true.mp h z (show c.state.pc z from eq ▸ hz))
  intro bad
  cases bad with
  | input hf =>
    obtain ⟨z, hz, fail⟩ := hf
    exact fail (valid hz).1
  | missing _ miss =>
    obtain ⟨z, hz, no⟩ := miss
    obtain ⟨⟨x, u⟩, mem, key⟩ := (valid hz).2.1
    obtain ⟨a, pick⟩ := pick_of_mem mem
    cases pick with
    | unit => exact no ⟨_, _, _, .unit, hz, fits_iff.mp key⟩
    | spatial q => exact no ⟨_, _, _, .spatial (p.trans q), hz, fits_iff.mp key⟩
  | output _ pick out =>
    obtain ⟨z, hz, fail⟩ := out
    obtain ⟨b, mem, _⟩ := pick_mem p pick
    exact fail ((valid hz.1).2.2 _ mem (fits_iff.mpr hz.2))

/-- The executable guard characterizes precisely a reachable OX step fault. -/
theorem step_none : step .ox i c = none ↔ Fault i c.sub c.state := by
  dsimp only [step]
  split
  · rename_i h
    exact ⟨by intro hx; contradiction, fun f =>
      False.elim (safe_no_fault (.self c) h f)⟩
  · rename_i h; exact ⟨fun _ => unsafe_fault h, fun _ => rfl⟩

variable {m : Mode} {xs : List Cursor} {y : Cursor}

/-- A successful instruction checks all valuations in OX mode. -/
theorem safe_of_step (h : step .ox i c = some xs) : c.worlds.all (safe i c) = true := by
  dsimp only [step] at h
  split at h
  · assumption
  · contradiction

private theorem results (h : step m i c = some xs) :
    y ∈ xs ↔ ∃ x u, (x, u) ∈ choices c.res ∧ y = advance i c (x, u) ∧ sat y.state.pc := by
  have eq : xs = ((choices c.res).map (advance i c)).filter (fun w => !w.worlds.isEmpty) := by
    cases m with
    | ux => exact (Option.some.inj h).symm
    | ox => simpa [step, safe_of_step h] using (Eq.symm h)
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [eq, List.mem_filter, List.mem_map, neg, List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨⟨⟨x,u⟩, mem, rfl⟩, saty⟩
    exact ⟨_, _, mem, rfl, saty⟩
  · rintro ⟨x, u, mem, rfl, saty⟩
    exact ⟨⟨_, mem, rfl⟩, saty⟩

private theorem advanced :
    (advance i c (x, u)).state.pc z ↔
      branch i c.sub c.state.pc x z ∧ checkOut i c.sub x z := by
  simp only [advance, Cursor.state, List.mem_filter, Bool.and_eq_true, fits_iff, agrees_iff,
    branch, and_assoc]

private theorem with_ready {p : PC} :
    branch i θ (fun e => p e ∧ ready i θ e) x z ↔ branch i θ p x z := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨h, v, found, key⟩
    exact ⟨⟨h, _, key⟩, v, found, key⟩

/-- Every returned candidate is a semantic step with that exact residual frame. -/
theorem step_sound (h : step m i c = some xs) (mem : y ∈ xs) :
    Step m i c.sub c.state y.sub y.state := by
  obtain ⟨x, b, hit, rfl, z, hz⟩ := (results h).mp mem
  obtain ⟨a, pick⟩ := pick_of_mem hit
  have ok := advanced.mp hz
  cases m with
  | ox =>
    have valid {e} (he : c.state.pc e) := safe_iff.mp (List.all_eq_true.mp (safe_of_step h) e he)
    have out : ∀ e, branch i c.sub c.state.pc x e → checkOut i c.sub x e :=
      fun _ he => (valid he.1).2.2 (x, b) hit (fits_iff.mpr he.2)
    have pc : (advance i c (x, b)).state.pc = branch i c.sub c.state.pc x :=
      funext fun e => propext (advanced.trans ⟨And.left, fun hb => ⟨hb, out e hb⟩⟩)
    change Step _ _ _ _ _ ⟨_, _, (advance i c (x, b)).state.pc⟩
    rw [pc]
    exact .matched (.ox (fun _ he => (valid he).1)) pick ⟨z, ok.1⟩ (.ox out)
  | ux =>
    let p : PC := fun e => c.state.pc e ∧ ready i c.sub e
    have hb : branch i c.sub p x z := with_ready.mpr ok.1
    have pc : (advance i c (x, b)).state.pc =
        fun e => branch i c.sub p x e ∧ checkOut i c.sub x e :=
      funext fun _ => propext (advanced.trans (and_congr_left' with_ready.symm))
    change Step _ _ _ _ _ ⟨_, _, (advance i c (x, b)).state.pc⟩
    rw [pc]
    exact .matched (.ux ⟨z, hb.1⟩) pick ⟨z, hb⟩ (.ux ⟨z, hb, ok.2⟩)

/-- All semantic choices survive in a successful batch, up to frame order. -/
theorem step_complete {s t : Sym} {ρ : Sub} (h : step m i c = some xs)
    (rep : Represents c θ s) (d : Step m i θ s ρ t) :
    ∃ y ∈ xs, Represents y ρ t := by
  rcases rep with ⟨rfl, hs, hr, hp⟩
  cases d with
  | @matched p q x a b first pick branchSat last =>
    obtain ⟨w, mem, perm⟩ := pick_mem hr pick
    have eq : q = (advance i c (x,w)).state.pc := by
      funext e
      apply propext
      rw [advanced, ← hp]
      cases first with
      | ox =>
        cases last with
        | ox out => exact ⟨fun hb => ⟨hb, out _ hb⟩, And.left⟩
      | ux =>
        cases last with
        | ux => exact and_congr_left' with_ready
    refine ⟨advance i c (x,w), (results h).mpr ⟨_, _, mem, rfl, ?_⟩, rfl, hs, perm, eq⟩
    rw [← eq]
    exact last.sat branchSat

variable {l : List Instr}

private theorem batch_ok {f : Cursor → Option (List Cursor)} {ys : List Cursor}
    (h : batch f xs = some ys) :
    (∀ x ∈ xs, ∃ zs, f x = some zs ∧ ∀ y ∈ zs, y ∈ ys) ∧
    ∀ y ∈ ys, ∃ x ∈ xs, ∃ zs, f x = some zs ∧ y ∈ zs := by
  induction xs generalizing ys with
  | nil =>
    cases h
    exact ⟨by simp, by simp⟩
  | cons a l ih =>
    cases ha : f a with
    | none => simp [batch, ha] at h
    | some front =>
      cases hb : batch f l with
      | none => simp [batch, ha, hb] at h
      | some back =>
        have recs := ih hb
        simp [batch, ha, hb] at h
        subst ys
        constructor
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨_, ha, fun _ hy => List.mem_append_left _ hy⟩
          · obtain ⟨zs, result, keep⟩ := recs.1 x hmem
            exact ⟨_, result, fun y hy => List.mem_append_right _ (keep y hy)⟩
        · intro y hy
          rcases List.mem_append.mp hy with first | later
          · exact ⟨_, List.mem_cons_self, _, ha, first⟩
          · obtain ⟨x, hx, rest⟩ := recs.2 y later
            exact ⟨x, List.mem_cons_of_mem _ hx, rest⟩

private theorem batch_error {f : Cursor → Option (List Cursor)} (h : batch f xs = none) :
    ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    cases ha : f a with
    | none => exact ⟨_, List.mem_cons_self, ha⟩
    | some front =>
      cases hb : batch f l with
      | none =>
        obtain ⟨x, hx, fail⟩ := ih hb
        exact ⟨x, List.mem_cons_of_mem _ hx, fail⟩
      | some => simp [batch, ha, hb] at h

private theorem split_run (h : run m (i :: l) c = some xs) :
    ∃ ys, step m i c = some ys ∧ batch (run m l) ys = some xs := by
  cases eq : step m i c with
  | none => simp [run, eq] at h
  | some ys => exact ⟨ys, rfl, by simpa [run, eq] using h⟩

/-- Every enumerated result consumes the whole plan in the existing relation. -/
theorem sound (h : run m l c = some xs) (mem : y ∈ xs) :
    Consume m l c.sub c.state y.sub y.state := by
  induction l generalizing c xs with
  | nil =>
    cases h
    obtain rfl := List.mem_singleton.mp mem
    exact .done
  | cons i l ih =>
    obtain ⟨_, first, rest⟩ := split_run h
    obtain ⟨_, h1, _, h2, h3⟩ := (batch_ok rest).2 y mem
    exact .next (step_sound first h1) (ih h2 h3)

/-- After a successful batch every derivation has a representative, including
all learned substitution values, up to the order of remaining chunks. -/
theorem complete {s t : Sym} {ρ : Sub} (h : run m l c = some xs) (rep : Represents c θ s)
    (d : Consume m l θ s ρ t) : ∃ y ∈ xs, Represents y ρ t := by
  induction d generalizing c xs with
  | done => cases h; exact ⟨_, List.mem_cons_self, rep⟩
  | next e _ ih =>
    obtain ⟨_, first, rest⟩ := split_run h
    obtain ⟨x, hx, mid⟩ := step_complete first rep e
    obtain ⟨_, runx, keep⟩ := (batch_ok rest).1 x hx
    obtain ⟨y, hy, out⟩ := ih runx mid
    exact ⟨y, keep y hy, out⟩

/-- OX retries can be triggered by any failing descendant, even if another
branch reaches the end of the plan. UX never returns a retry. -/
theorem failure (h : run m l c = none) : m = .ox ∧ Abort l c.sub c.state := by
  induction l generalizing c with
  | nil => contradiction
  | cons i l ih =>
    cases eq : step m i c with
    | none =>
      cases m with
      | ux => contradiction
      | ox => exact ⟨rfl, .here (step_none.mp eq)⟩
    | some ys =>
      have bad : batch (run m l) ys = none := by simpa [run, eq] using h
      obtain ⟨x, hx, err⟩ := batch_error bad
      obtain ⟨rfl, tail⟩ := ih err
      exact ⟨rfl, .later (step_sound eq hx) tail⟩

private theorem no_abort {s : Sym} (h : run .ox l c = some xs)
    (rep : Represents c θ s) : ¬Abort l θ s := by
  intro d
  induction d generalizing c xs with
  | here err =>
    obtain ⟨_, first, _⟩ := split_run h
    exact safe_no_fault rep (safe_of_step first) err
  | later e _ ih =>
    obtain ⟨_, first, rest⟩ := split_run h
    obtain ⟨x, hx, mid⟩ := step_complete first rep e
    obtain ⟨_, runx, _⟩ := (batch_ok rest).1 x hx
    exact ih runx mid

/-- In OX mode exactly the reachable aborts reject the plan. -/
theorem abort_iff : run .ox l c = none ↔ Abort l c.sub c.state := by
  refine ⟨fun h => (failure h).2, ?_⟩
  intro err
  cases h : run .ox l c with
  | none => rfl
  | some => exact False.elim (no_abort h (.self c) err)

/-- Graph of the actual outputs, without closing under permutations. -/
def produces (m : Mode) (l : List Instr) (c : Cursor) (ρ : Sub) (t : Sym) : Prop :=
  ∃ xs, run m l c = some xs ∧ ∃ y ∈ xs, y.sub = ρ ∧ y.state = t

/-- Figure 4 and Theorem 6 for the executable consumer. The input list defines
the path extension. The store, chunks and output functions can depend on the valuation. -/
theorem contract {q : List Simple} (d : Preds) (m : Mode)
    (order : q.Perm (targets l)) (plan : planned c.sub.dom l)
    (hs : c.state.wf) (hw : c.sub.wf c.state.pc) :
    ConsumptionContract d m q c.sub c.state (produces m l c) (run m l c = none) := by
  constructor
  · rintro _ _ ⟨_, h, _, mem, rfl, rfl⟩
    exact consume_sound order plan hs hw (sound h mem)
  · rintro rfl ok z σ model
    cases h : run .ox l c with
    | none => exact False.elim (ok h)
    | some ys =>
      obtain ⟨_, _, path, hp⟩ := path_coverage (no_abort h (.self c)) model.1
      obtain ⟨y, mem, _, _, _, eq⟩ := complete h (.self c) path
      have rem := consume_sound (d := d) order plan hs hw (sound h mem)
      obtain ⟨_, f, _, _, hf⟩ := rem.decompose (eq ▸ hp) model
      exact ⟨_, _, ⟨σ.sto, f⟩, ⟨ys, h, y, mem, rfl, rfl⟩, hf⟩

/-- Project tryAllMaC (SymbEx.hs:180–200) to branch batches. The exhausted list
is fatal. Each retry starts from the same input, including after a late abort. -/
def selectPlan (m : Mode) (c : Cursor) :
    List (List Instr) → Option (List Instr × List Cursor)
  | [] => none
  | p :: ps =>
    match run m p c with
    | none => selectPlan m c ps
    | some ys => some (p, ys)

/-- First successful plan, even when its batch contains no returning branch. -/
theorem selected {ps : List (List Instr)} :
    selectPlan m c ps = some (l, xs) ↔
      ∃ front back, ps = front ++ l :: back ∧
        (∀ p ∈ front, run m p c = none) ∧ run m l c = some xs := by
  constructor
  · induction ps with
    | nil => intro h; contradiction
    | cons p ps ih =>
      rw [selectPlan]
      cases hp : run m p c with
      | none =>
        intro h
        obtain ⟨front, back, rfl, early, win⟩ := ih h
        refine ⟨p :: front, back, rfl, ?_, win⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | mem
        · exact hp
        · exact early a mem
      | some ys =>
        intro h
        cases h
        exact ⟨[], ps, rfl, by simp, hp⟩
  · rintro ⟨front, back, rfl, early, win⟩
    induction front with
    | nil => simp [selectPlan, win]
    | cons p ps ih =>
      rw [List.cons_append, selectPlan, early p List.mem_cons_self]
      exact ih (fun a ha => early a (List.mem_cons_of_mem _ ha))

/-- An exhausted OX search is equivalent to reachability of an abort in every case. -/
theorem exhausted (ps : List (List Instr)) :
    selectPlan .ox c ps = none ↔ ∀ p ∈ ps, Abort p c.sub c.state := by
  induction ps with
  | nil => simp [selectPlan]
  | cons p ps ih =>
    rw [selectPlan]
    cases hp : run .ox p c with
    | none => simp [ih, abort_iff.mp hp]
    | some ys => simp [no_abort hp (.self c)]

/-- UX cuts cannot trigger a retry. -/
theorem ux_first (p : List Instr) (ps : List (List Instr)) (c : Cursor) :
    ∃ ys, run .ux p c = some ys ∧ selectPlan .ux c (p :: ps) = some (p, ys) := by
  cases h : run .ux p c with
  | none => cases (failure h).1
  | some ys => exact ⟨ys, rfl, by rw [selectPlan, h]⟩

/-- Results before collecting the plan. Each failed instruction contributes
a rejection. A UX cut contributes no element. -/
def outcomes (m : Mode) : List Instr → Cursor → List (Option Cursor)
  | [], c => [some c]
  | i :: l, c =>
    match step m i c with
    | none => [none]
    | some ys => ys.flatMap (outcomes m l)

/-- The all-or-nothing test corresponding to sequence in SymbEx.hs:190. -/
def collect : List (Option Cursor) → Option (List Cursor)
  | [] => some []
  | none :: _ => none
  | some y :: ys => (collect ys).map (y :: ·)

private theorem collect_append (a b : List (Option Cursor)) :
    collect (a ++ b) = (do
      let x ← collect a
      let y ← collect b
      return x ++ y) := by
  induction a with
  | nil => cases h : collect b <;> simp [collect, h]
  | cons y ys ih =>
    cases y with
    | none => rfl
    | some y =>
      rw [List.cons_append, collect, ih, collect]
      cases collect ys <;> cases collect b <;> rfl

private theorem collect_batch (f : Cursor → List (Option Cursor))
    (g : Cursor → Option (List Cursor))
    (h : ∀ c, collect (f c) = g c) (ys : List Cursor) :
    collect (ys.flatMap f) = batch g ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.flatMap_cons, collect_append, h, ih, batch]

/-- Retrying on a rejected batch gives the same result whether the individual
outcomes are collected at the end or during the traversal. -/
theorem collect_eq (m : Mode) (l : List Instr) (c : Cursor) :
    collect (outcomes m l c) = run m l c := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [outcomes, run]
    cases step m i c with
    | none => rfl
    | some xs => exact collect_batch _ _ ih xs

end CSE.PlanSearch
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning
