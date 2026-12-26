module

/- Source paper attribution (adapted work):
Yongwei Yuan, Zhe Zhou, Julia Belyakova and Suresh Jagannathan,
“Derivative-Guided Symbolic Execution”, Proc. ACM Program. Lang. 9, POPL,
article 50 (2025). https://doi.org/10.1145/3704886
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean adaptation formalizes the
mathematical semantics and proofs. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.derivative_guided_symbolic_execution.Partition

public section

namespace Papers.derivative_guided_symbolic_execution

/-! API signatures for Figure 4. Use the event subtype throughout the
instantiation of Figures 5–6. In particular complement and inclusion never
see ill-typed event arguments or returns. -/

/-- A partial first-order signature. Unknown functions cannot emit events. -/
abbrev Signature := Nat → Option (Ty × Ty)

namespace Signature

/-- A declared operation with correctly sorted argument and result. -/
@[expose] def Admits (api : Signature) (e : Event) : Prop :=
  ∃ a b, api e.fn = some (a, b) ∧ HasSort e.arg a ∧ HasSort e.ret b

/-- Every letter carries its typing derivation. -/
abbrev Letter (api : Signature) := {e : Event // Admits api e}

variable (api : Signature)

/-- Restrict every literal in an expression, including under negation. -/
@[expose] def restrict {W : Type} : RE W Event → RE W (Letter api)
  | .zero => .zero
  | .eps => .eps
  | .lit l => .lit fun σ e => l σ e.val
  | .star r => .star (restrict r)
  | .neg r => .neg (restrict r)
  | .meet r t => .meet (restrict r) (restrict t)
  | .alt r t => .alt (restrict r) (restrict t)
  | .cat r t => .cat (restrict r) (restrict t)

/-- Every typed word has the same semantics after erasure, retaining each
concatenation cut and star factor as in Linked.Harness.Matches. -/
theorem erase {W : Type} (r : RE W Event) (s : W) (w : List (Letter api)) :
    (restrict api r).lang s w ↔ r.lang s (w.map Subtype.val) := by
  induction r generalizing w with
  | zero | eps => cases w <;> simp [restrict, RE.lang]
  | lit l => cases w with
    | nil => simp [restrict, RE.lang]
    | cons e w => cases w <;> simp [restrict, RE.lang]
  | meet r t ih ik => exact and_congr (ih w) (ik w)
  | alt r t ih ik => exact or_congr (ih w) (ik w)
  | neg r ih => exact not_congr (ih w)
  | cat r t ih ik =>
    constructor
    · rintro ⟨u, v, rfl, a, b⟩
      exact ⟨_, _, List.map_append, (ih _).mp a, (ik _).mp b⟩
    · rintro ⟨u, v, eq, a, b⟩
      obtain ⟨p, q, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
      exact ⟨_, _, rfl, (ih _).mpr a, (ik _).mpr b⟩
  | star r ih =>
    rw [restrict, RE.lang, RE.lang]
    constructor
    · intro h
      induction h with
      | nil => exact .nil
      | cons a _ k => rw [List.map_append]; exact .cons ((ih _).mp a) k
    · intro h
      generalize eq : w.map Subtype.val = u at h
      induction h generalizing w with
      | nil => cases w <;> first | exact .nil | cases eq
      | cons a _ k =>
        obtain ⟨p, q, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp eq
        exact .cons ((ih _).mpr a) (k q rfl)

/-- Control, freshness and guard actions are unchanged. -/
@[expose] def action : Action World Event → Action World (Letter api)
  | .skip => .skip
  | .assume p => .assume p
  | .admitTrace r => .admitTrace (restrict api r)
  | .append r => .append (restrict api r)

/-- Take exactly the original reduction steps on the restricted alphabet. -/
inductive Step : Control Program World (Letter api) where
  | lift {x y a} : Program.Step x a y → Step x (action api a) y

variable {x y : Program} {φ ψ : World → Prop} {r t : RE World Event}

/-- Transport a given run without changing its symbolic state. -/
theorem liftRun (h : Naive Program.Step x φ r y ψ t) :
    Naive (Step api) x φ (restrict api r) y ψ (restrict api t) := by
  induction h with
  | refl => exact .refl
  | @snoc _ _ _ a _ _ _ step eq ih =>
    cases eq
    cases a <;> exact .snoc ih (.lift step) rfl

/-- Every typed run originates in a raw run with the same terminal state. -/
theorem project {u : RE World (Letter api)} (h : Naive (Step api) x φ (restrict api r) y ψ u) :
    ∃ t, Naive Program.Step x φ r y ψ t ∧ u = restrict api t := by
  induction h with
  | refl => exact ⟨_, .refl, rfl⟩
  | snoc _ step eq ih =>
    obtain ⟨t, prior, rfl⟩ := ih
    cases step with
    | @lift _ _ a st =>
      cases a <;> exact ⟨_, .snoc prior st rfl, eq⟩

/-- Theorems 5.16 and 5.19 with both sorted symbols and an API signature.
The same terminal state, path condition, valuation and word work in either
direction, for the raw and the finite-layer mode. -/
theorem same_word (inputs : List (Ty × Nat)) (m : Mode) (post : RE World Event)
    (s : World) (w : List (Letter api)) :
    (∃ t, Naive Program.Step x topPC .eps y ψ t ∧ Program.Sorted inputs y s ∧ ψ s ∧
      (t.meet post.neg).lang s (w.map Subtype.val)) ↔
    ∃ d, Search (Step api) m x topPC ([], restrict api post) y ψ d ∧
      Program.Sorted inputs y s ∧ ψ s ∧ Accept d.1 s w ∧ ¬ d.2.nu = true := by
  constructor
  · rintro ⟨t, run, sorted, ok, ht, no⟩
    have typed : Naive (Step api) x topPC .eps y ψ (restrict api t) := liftRun api run
    obtain ⟨u, hu, lift⟩ := Naive.lift_word m typed ((erase ..).mpr ht)
    cases hu
    obtain ⟨d, path, hd, _⟩ := lift ([], restrict api post) rfl (fun _ _ k => k)
    obtain ⟨deriv, _⟩ := path.simulate (.eps _) (r := .eps) (fun _ _ h => h)
    exact ⟨d, path, sorted, ok, hd, fun yes => no ((erase ..).mp ((deriv.test hd).mp yes))⟩
  · rintro ⟨d, search, sorted, ok, hw, no⟩
    obtain ⟨deriv, t, path, sub⟩ := search.simulate (.eps _) (r := .eps) (fun _ _ h => h)
    obtain ⟨u, run, rfl⟩ := project api (r := .eps) path
    exact ⟨u, run, sorted, ok, (erase ..).mp (sub _ _ hw),
      fun yes => no ((deriv.test hw).mpr ((erase ..).mpr yes))⟩

end Signature

namespace Linked.Harness

/-- Write arguments carry a pointer key and a field-specific payload. -/
@[expose] def pairTy (i : Nat) : Ty :=
  .prod 2 (fun j => if j.val = 0 then .sort 0 else .sort i)

/-- Declarations in the same operation order as encode. -/
@[expose] def api : Signature
  | 0 => some (pairTy 0, .unit)
  | 1 => some (pairTy 1, .unit)
  | 2 => some (.sort 0, .sort 0)
  | 3 => some (.sort 0, .sort 1)
  | _ => none

private theorem pair_sorted (i k v : Nat) :
    HasSort (write i (.other 0 k) (.other i v)).arg (pairTy i) := by
  apply HasSort.tuple
  intro j
  split <;> exact .other _ _

/-- Construct a typed event from every linked-list call. -/
@[expose] def pack (c : Call) : Signature.Letter api :=
  ⟨encode c, by
    cases c with
    | put k v => exact ⟨_, _, rfl, pair_sorted 0 k v, .unit⟩
    | store k v => exact ⟨_, _, rfl, pair_sorted 1 k v, .unit⟩
    | next k v => exact ⟨_, _, rfl, .other 0 k, .other 0 v⟩
    | read k v => exact ⟨_, _, rfl, .other 0 k, .other 1 v⟩⟩

private theorem fields {c : Const} {i : Nat} (h : HasSort c (pairTy i)) :
    ∃ k v, c = (write i (.other 0 k) (.other i v)).arg := by
  cases h with
  | @tuple _ xs _ ok =>
    have a : HasSort (xs ⟨0, by decide⟩) (.sort 0) := ok ⟨0, by decide⟩
    have b : HasSort (xs ⟨1, by decide⟩) (.sort i) := ok ⟨1, by decide⟩
    have extract {x : Const} {j : Nat} (p : HasSort x (.sort j)) : ∃ n, x = .other j n := by
      cases p
      exact ⟨_, rfl⟩
    obtain ⟨k, x⟩ := extract a
    obtain ⟨v, y⟩ := extract b
    refine ⟨k, v, congrArg (Const.tuple 2) (funext fun j => ?_)⟩
    by_cases zero : j.val = 0
    · have eq : j = ⟨0, by decide⟩ := Fin.ext zero
      rw [eq]
      exact x
    · have eq : j = ⟨1, by decide⟩ := Fin.ext (by simp; omega)
      rw [eq]
      exact y

/-- The typed alphabet has no extra events beyond the four call families. -/
theorem exact_api (e : Event) : Signature.Admits api e ↔ ∃ c, e = encode c := by
  constructor
  · obtain ⟨f, x, y⟩ := e
    rintro ⟨a, b, h, u, v⟩
    change api f = _ at h
    change HasSort x a at u
    change HasSort y b at v
    match f with
    | 0 | 1 =>
      cases h
      cases v
      obtain ⟨k, val, rfl⟩ := fields u
      first | exact ⟨.put k val, rfl⟩ | exact ⟨.store k val, rfl⟩
    | 2 | 3 =>
      cases h
      cases u
      cases v
      first | exact ⟨.next _ _, rfl⟩ | exact ⟨.read _ _, rfl⟩
    | _ + 4 => cases h
  · rintro ⟨c, rfl⟩
    exact (pack c).property

/-- The same query failure is reachable inside the typed-alphabet engine
with no undeclared operations or ill-sorted temporary letters. -/
theorem typed_engine {bound : Int} {s : Inputs} {p : List Call}
    (h : Bounded.search bound s = some p) :
    Contract.query bound Contract.afterCall s p = true ∧
    ∃ d, Search (Signature.Step api) .search prepared topPC
      ([], Signature.restrict api (pinned p.length conflict)) finish guard d ∧
      Program.Sorted [] finish (assign s) ∧ guard (assign s) ∧
      Accept d.1 (assign s) ((p ++ calls s).map pack) ∧ ¬ d.2.nu = true := by
  refine ⟨(Contract.distinguishes h).1, ?_⟩
  obtain ⟨_, _, _, _, word, _, _, fail, _, _, _, _, sorted, pc, _⟩ := Bounded.found h
  apply (Signature.same_word api [] .search _ _ _).mp
  refine ⟨result, run_body, sorted, pc, ?_⟩
  rw [List.map_map]
  exact ⟨word, fail⟩

end Linked.Harness

end Papers.derivative_guided_symbolic_execution
