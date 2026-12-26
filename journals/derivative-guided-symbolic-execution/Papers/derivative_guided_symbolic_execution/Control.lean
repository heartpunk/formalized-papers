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

public import Papers.derivative_guided_symbolic_execution.Scope

public section

namespace Papers.derivative_guided_symbolic_execution

/-! Enumerate the actual Figure 5 control graph. This budget counts
reductions, in contrast to Bounded.enumerate on prehistory events. -/

namespace Program

/-- One symbolic control successor together with its action. -/
abbrev Edge := Action World Event × Program

/-- Immediate return or propagation out of a let. -/
@[expose] def leave (ts : List Ty) (x : Nat) (rhs body : Expr) : List Edge :=
  match rhs with
  | .val v => [(.skip, ⟨ts, body.subst x v⟩)]
  | .abort => [(.skip, ⟨ts, .abort⟩)]
  | _ => []

/-- Restore the enclosing let around an inner step. -/
@[expose] def wrap (x : Nat) (body : Expr) (edge : Edge) : Edge :=
  (edge.1, ⟨edge.2.generated, .bind x edge.2.expr body⟩)

/-- Finite branching at every control. Includes both choices, the two
application cases and nested let propagation. -/
@[expose] def successors (ts : List Ty) : Expr → List Edge
  | .val _ | .abort => []
  | .gen t => [(.skip, ⟨t :: ts, .val (.first fun ρ => ρ.world (.fresh t ts.length))⟩)]
  | .assume p => [(.assume (p ∘ Env.closed), ⟨ts, .unit⟩)]
  | .append r => [(.append (r.reindex Env.closed), ⟨ts, .unit⟩)]
  | .admitTrace r => [(.admitTrace (r.reindex Env.closed), ⟨ts, .unit⟩)]
  | .choice a b => [(.skip, ⟨ts, a⟩), (.skip, ⟨ts, b⟩)]
  | .app y (.lam x body) v e => [(.skip, ⟨ts, .bind y (body.subst x v) e⟩)]
  | .app y (.fix f x body) v e =>
    [(.skip, ⟨ts, .app y (.lam f (body.subst x v)) (.fix f x body) e⟩)]
  | .app _ _ _ _ => []
  | .bind x a b => leave ts x a b ++ (successors ts a).map (wrap x b)

/-- Every reduction appears among the generated edges. -/
theorem listed {p q : Program} {a : Action World Event} (h : Step p a q) :
    (a, q) ∈ successors p.generated p.expr := by
  induction h with
  | letVal | abortProp => exact List.mem_append.mpr (.inl List.mem_cons_self)
  | letExp _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | right => exact List.mem_cons_of_mem _ List.mem_cons_self
  | _ => exact List.mem_cons_self

/-- No synthetic reduction, even when the right side of a let gets stuck. -/
theorem legal (ts : List Ty) (e : Expr) (a : Action World Event) (q : Program)
    (h : (a, q) ∈ successors ts e) : Step ⟨ts, e⟩ a q := by
  match e with
  | .val _ | .abort => cases h
  | .gen _ | .assume _ | .append _ | .admitTrace _ =>
    cases List.mem_singleton.mp h
    constructor
  | .choice _ _ =>
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      exact .left
    · cases List.mem_singleton.mp mem
      exact .right
  | .app _ f _ _ =>
    cases f <;> first | cases h; done | cases List.mem_singleton.mp h; constructor
  | .bind x r body =>
    rw [successors, List.mem_append] at h
    rcases h with l | m
    · cases r <;> first | cases l; done | cases List.mem_singleton.mp l; constructor
    · obtain ⟨⟨act, ⟨us, u⟩⟩, b, eq⟩ := List.mem_map.mp m
      cases eq
      exact .letExp (legal ts r act _ b)

/-- Carry the generated program, its accumulated path condition and its
actual current context together through the graph. -/
abbrev Node := Program × (World → Prop) × RE World Event

/-- One graph layer computes the updates of Figure 5. -/
@[expose] def expand (x : Node) : List (Action World Event × Node) :=
  (successors x.1.generated x.1.expr).map fun (a, y) =>
    (a, ⟨y, a.refinePC x.2.1, a.update x.2.2⟩)

/-- Executable exploration of all control paths up to the supplied number
of core reductions. It returns symbolic states without deciding satisfiability. -/
@[expose] def explore (origin : Program) (n : Nat) : List Node :=
  (Bounded.enumerate expand ⟨origin, topPC, .eps⟩ 0 n).map Prod.snd

variable {x y : Program} {φ : World → Prop} {t : RE World Event}

/-- Every explored endpoint comes with an unbounded reduction derivation. -/
theorem valid {n : Nat} (h : (⟨y, φ, t⟩ : Node) ∈ explore x n) :
    Naive Step x topPC .eps y φ t := by
  obtain ⟨⟨p, z⟩, m, eq⟩ := List.mem_map.mp h
  change z = _ at eq
  subst z
  have aux {u : Node} {w} (a : Bounded.Walk expand ⟨x, topPC, .eps⟩ w u) :
      Naive Step x topPC .eps u.1 u.2.1 u.2.2 := by
    induction a with
    | nil => exact .refl
    | snoc _ edge ih =>
      obtain ⟨⟨a, q⟩, hq, same⟩ := List.mem_map.mp edge
      cases same
      exact .snoc ih (legal _ _ _ _ hq) rfl
  exact aux ((Bounded.mem_iff ..).mp m).1

/-- Each finite derivation has a cutoff and is found at every larger budget. -/
theorem eventual (h : Naive Step x topPC .eps y φ t) :
    ∃ k : Nat, ∀ n ≥ k, (⟨y, φ, t⟩ : Node) ∈ explore x n := by
  have path : ∃ w, Bounded.Walk expand ⟨x, topPC, .eps⟩ w ⟨y, φ, t⟩ := by
    induction h with
    | refl => exact ⟨[], .nil⟩
    | snoc _ st eq ih =>
      cases eq
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, .snoc hw (List.mem_map.mpr ⟨_, listed st, rfl⟩)⟩
  obtain ⟨w, hw⟩ := path
  exact ⟨w.length, fun _ hn => List.mem_map.mpr ⟨(_, _),
    (Bounded.mem_iff ..).mpr ⟨hw, by simp, Int.ofNat_le.mpr hn⟩, rfl⟩⟩

/-- Enumeration and typed derivative search expose the same sorted witness
for some finite core budget. The budget need not be uniform across runs. -/
theorem typed_budget (api : Signature) (inputs : List (Ty × Nat)) (post : RE World Event)
    (s : World) (w : List (Signature.Letter api)) :
    (∃ n r, (⟨y, φ, r⟩ : Node) ∈ explore x n ∧ Sorted inputs y s ∧ φ s ∧
      (r.meet post.neg).lang s (w.map Subtype.val)) ↔
    ∃ d, Search (Signature.Step api) .search x topPC
      ([], Signature.restrict api post) y φ d ∧
      Sorted inputs y s ∧ φ s ∧ Accept d.1 s w ∧ ¬ d.2.nu = true := by
  rw [← Signature.same_word]
  constructor
  · rintro ⟨n, r, mem, h⟩
    exact ⟨r, valid mem, h⟩
  · rintro ⟨r, path, h⟩
    obtain ⟨k, enter⟩ := eventual path
    exact ⟨k, r, enter k (Nat.le_refl _), h⟩

/-- Replay a branch by indexing the computed successors. Invalid indices
and attempts to continue from a stuck or terminal state fail. -/
@[expose] def replay (root : Node) : List Nat → Option Node
  | [] => some root
  | i :: is => (expand root)[i]?.bind (fun edge => replay edge.2 is)

/-- Every replayed node occurs in the full exploration at its actual depth. -/
theorem replayed {indices : List Nat} {z : Node} {bound : Nat}
    (h : replay ⟨x, topPC, .eps⟩ indices = some z) (le : indices.length ≤ bound) :
    z ∈ explore x bound := by
  have aux (root : Node) (is : List Nat) (h : replay root is = some z) :
      ∃ w, Bounded.Walk expand root w z ∧ w.length = is.length := by
    induction is generalizing root with
    | nil => cases h; exact ⟨[], .nil, rfl⟩
    | cons i is ih =>
      rw [replay] at h
      cases k : (expand root)[i]? with
      | none => rw [k] at h; cases h
      | some edge =>
        rw [k] at h
        obtain ⟨w, path, len⟩ := ih edge.2 h
        have introEdge {u v : Node} {e p}
            (m : (e, u) ∈ expand root) (t : Bounded.Walk expand u p v) :
            Bounded.Walk expand root (e :: p) v := by
          induction t with
          | nil => exact .snoc (p := []) .nil m
          | snoc _ a step => exact .snoc step a
        exact ⟨_, introEdge (e := edge.1) (List.mem_of_getElem? k) path,
          by simp [len]⟩
  obtain ⟨w, path, len⟩ := aux _ _ h
  exact List.mem_map.mpr ⟨(_, _), (Bounded.mem_iff ..).mpr
    ⟨path, by simp, Int.ofNat_le.mpr (len ▸ le)⟩, rfl⟩

end Program

namespace Linked.Harness

/-- Count the eight setup steps and the forty-two body steps from the
actual reduction graph. The three right branches skip earlier returns.
All other control choices take the first successor. -/
@[expose] def route : List Nat :=
  (List.range 50).map fun i => if i = 10 ∨ i = 19 ∨ i = 30 then 1 else 0

open Program in
/-- Check one successor index at a time. This avoids normalizing all nested
substitutions in a single kernel reduction. The step fixes the intermediate
state and the index equation checks it against the executable graph. -/
private theorem replayStep {x y : Program} {φ : World → Prop} {t : RE World Event}
    {a : Action World Event} {is : List Nat}
    (h : replay ⟨start harness, topPC, .eps⟩ is = some ⟨x, φ, t⟩)
    (i : Nat) (_step : Step x a y)
    (edge : (successors x.generated x.expr)[i]? = some (a, y)) :
    replay ⟨start harness, topPC, .eps⟩ (is ++ [i]) =
      some ⟨y, a.refinePC φ, a.update t⟩ := by
  generalize (⟨start harness, topPC, .eps⟩ : Node) = root at *
  induction is generalizing root with
  | nil =>
    change some root = _ at h
    cases h
    simp only [List.nil_append, replay, expand, List.getElem?_map, edge]
    rfl
  | cons j js ih =>
    rw [replay] at h
    rw [List.cons_append, replay]
    cases e : (expand root)[j]? with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      exact ih p.2 h

/-- Kernel computation of the complete symbolic terminal state, including
the guard, generated symbols, return expression and current history. -/
theorem replay :
    Program.replay ⟨Program.start harness, topPC, .eps⟩ route =
      some ⟨finish, guard, result⟩ := by
  have r : Program.replay ⟨Program.start harness, topPC, .eps⟩ [] =
      some ⟨Program.start harness, topPC, .eps⟩ := rfl
  have r := replayStep r 0 (.letExp .genSym) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .genSym) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .genSym) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .genSym) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .append) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 1 .right rfl
  have r := replayStep r 0 (.letExp .assume) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .genSym) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .admitTrace) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 (.letExp .append) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 1 .right rfl
  have r := replayStep r 0 (.letExp .assume) rfl
  have r := replayStep r 0 .letVal rfl
  have r := replayStep r 0 .letAppFix rfl
  have r := replayStep r 0 .letAppFun rfl
  have r := replayStep r 0 (.letExp (.letExp .genSym)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .admitTrace)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .append)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 1 (.letExp .right) rfl
  have r := replayStep r 0 (.letExp (.letExp .assume)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .genSym)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .admitTrace)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .append)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp .left) rfl
  have r := replayStep r 0 (.letExp (.letExp .assume)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .genSym)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .admitTrace)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp (.letExp .append)) rfl
  have r := replayStep r 0 (.letExp .letVal) rfl
  have r := replayStep r 0 (.letExp .append) rfl
  have r := replayStep r 0 .letVal rfl
  exact r

/-- This branch really occurs in the computed frontier. -/
theorem budget (n : Nat) (h : 50 ≤ n) :
    (⟨finish, guard, result⟩ : Program.Node) ∈ Program.explore (Program.start harness) n :=
  Program.replayed replay (by simpa [route] using h)

/-- A successful bounded search is observed by both concrete traversals.
The program traversal includes setup, the derivative query starts after
the ghosts have been bound. -/
theorem observed {n : Nat} (hi : 50 ≤ n) {bound : Int} {s : Inputs} {p : List Call}
    (h : Bounded.search bound s = some p) :
    (⟨finish, guard, result⟩ : Program.Node) ∈ Program.explore (Program.start harness) n ∧
    Contract.query bound Contract.afterCall s p = true ∧
    Contract.query bound Contract.wrapped s p = false ∧
    ∃ d, Search (Signature.Step api) .search prepared topPC
      ([], Signature.restrict api (pinned p.length conflict)) finish guard d ∧
      Program.Sorted [] finish (assign s) ∧ guard (assign s) ∧
      Accept d.1 (assign s) ((p ++ calls s).map pack) ∧ ¬ d.2.nu = true :=
  ⟨budget n hi, (Contract.distinguishes h).1, (Contract.distinguishes h).2,
    (typed_engine h).2⟩

end Linked.Harness

end Papers.derivative_guided_symbolic_execution
