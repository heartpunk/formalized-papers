module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner. An End-to-End Theory for
Compositional Symbolic Execution: From Expressive Specifications to SMT (Extended Version).
https://arxiv.org/abs/2611.28916v1, 21 November 2026. © the authors, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). AI-assisted Lean adaptation.
No warranties or endorsement by the authors. See README.md for scope and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.arxiv_2611_28916.Search
public import Papers.arxiv_2611_28916.NextCell

public section

namespace Papers.arxiv_2611_28916.Check.Search

open Enc SelectCell

variable {D : Decl} {T : Ctx} {s t : Plan.View} {as vs : List Expr}

/-- A source expression has at least one derivation of the gradual typing rules. -/
@[expose] def typable (D : Decl) (T : Ctx) (e : Expr) := ∃ u, Typed D T e u

/-- Require derivations on the input syntax, before matching. The actual
type of each candidate address is still checked in the generated formula. -/
@[expose] def typedState (D : Decl) (s : Plan.View) :=
  Typed D s.types s.pc .bool ∧ (∀ kv ∈ s.store, typable D s.types kv.2) ∧
    ∀ kv ∈ s.mem, typable D s.types kv.1 ∧ typable D s.types kv.2

private theorem both {x y} (hx : Typed D T x .bool) (hy : Typed D T y .bool) :
    Typed D T (.bin .and x y) .bool :=
  .bin trivial trivial hx hy (.inl rfl) (.inl rfl)

private theorem equal {x y} (hx : typable D T x) (hy : typable D T y) :
    Typed D T (.bin .eq x y) .bool := by
  obtain ⟨_, tx⟩ := hx
  obtain ⟨_, ty⟩ := hy
  exact .bin trivial trivial tx ty (.inr (.inl rfl)) (.inr (.inl rfl))

private theorem all_typed {es : List Expr} (ok : ∀ a ∈ es, Typed D T a .bool) :
    Typed D T (all es) .bool := by
  induction es with
  | nil => exact .lit .bool (by intro h; cases h)
  | cons e es ih => exact both (ok e (.head _)) (ih fun x hx => ok x (.tail _ hx))

theorem heap_typed {cs : Cells}
    (ok : ∀ p ∈ cs, typable D T p.1 ∧ typable D T p.2) :
    Typed D T (heapPC cs) .bool := by
  induction cs with
  | nil => exact .lit .bool (by intro h; cases h)
  | cons c cs ih =>
    obtain ⟨a, x⟩ := c
    obtain ⟨⟨_, ta⟩, ⟨_, tx⟩⟩ := ok (a, x) List.mem_cons_self
    refine both (.test ta) (both (.test tx)
      (both (ih fun p hp => ok p (.tail _ hp)) (all_typed ?_)))
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact .un trivial (equal ⟨_, ta⟩ (ok p (.tail _ hp)).1) (.inl rfl)

theorem formula_typed (ok : typedState D s) :
    Typed D s.types (formula (linear D) s) .bool := by
  refine both ok.1 (both (all_typed ?_) (heap_typed ok.2.2))
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, ty⟩ := ok.2.1 _ hp
  exact .test ty

/-- Preservation includes every equality, type guard and pairwise inequality
introduced by search. It requires no postulated typing derivation on the output. -/
theorem preserves (ok : typedState D s) (args : ∀ e ∈ as, typable D s.types e)
    (chosen : (vs, t) ∈ plans as s) : typedState D t := by
  induction as generalizing vs s with
  | nil =>
    cases List.mem_singleton.mp chosen
    exact ok
  | cons a as ih =>
    rw [plans, List.mem_flatMap] at chosen
    obtain ⟨⟨b, x, r⟩, pick, out⟩ := chosen
    obtain ⟨⟨ys, u⟩, tail, eq⟩ := List.mem_map.mp out
    cases eq
    obtain ⟨l, h, old, rest⟩ := choice_iff.mp pick
    have hb : (b, x) ∈ s.mem := List.mem_iff_append.mpr ⟨_, _, old⟩
    refine ih (s := branch s a b r) ?_ (fun e he => args e (.tail _ he)) tail
    refine ⟨both (both (equal (args a (.head _)) (ok.2.2 _ hb).1)
      (heap_typed ok.2.2)) ok.1, ok.2.1, ?_⟩
    intro kv hkv
    apply ok.2.2 kv
    change kv ∈ r at hkv
    rw [rest] at hkv
    rw [old]
    exact List.mem_append.mpr ((List.mem_append.mp hkv).imp_right (fun h => .tail _ h))

/-- Non-vacuity of generated model extraction. With the semantic equation
oracle every concrete selection has a positive branch, even for a nonempty
logical function table. Ordinary compliant solvers may answer UNKNOWN. -/
theorem witness {R : Type} (B : SMT.Reals R) {F : String → SMT.Definition}
    (v : Front.Data.Valid (Source.source D F)) (wf : Front.Data.WellFormed (Source.source D F))
    (ar : Source.Arity D F) (ty : SMT.ConsistentDefinitions (Front.Data.backend v) F)
    (ok : typedState (Front.Data.backend v) s)
    (args : ∀ e ∈ as, typable (Front.Data.backend v) s.types e)
    {store : List (String × V)} {μ taken f : Heap} {θ : Env}
    (model : Plan.pathOf (Front.Data.backend v) s θ (store, μ))
    (split : μ.Perm (taken ++ f))
    (input : as.mapM (eval (Front.Data.backend v) θ) = some (taken.map fun p => V.nat p.1)) :
    let d := Front.Data.backend v
    ∃ ys u g, (ys, u) ∈ witnesses d (checkSat d (Fresh.solver B d F)) as s ∧
      readsAt d θ as ys taken ∧ Plan.pathOf d u θ (store, g) ∧ g.Perm f := by
  obtain ⟨ys, u, g, plan, read, frame, perm⟩ := complete model split input
  refine ⟨ys, u, g, List.mem_filter.mpr ⟨plan, ?_⟩, read, frame, perm⟩
  apply beq_iff_eq.mpr
  have nil : u.preds = [] := by cases u.preds <;> first | rfl | contradiction
  rw [Fresh.same_check B v wf ar ty]
  simp only [stateSat, nil]
  have ht := formula_typed (preserves ok args plan)
  apply (oracle_iff (Front.Data.good v wf) ht).mpr
  obtain ⟨hl, ht', pc, st, heap⟩ := Plan.path_iff.mp frame
  exact ⟨θ, hl, ht', conjunction.mpr ⟨pc, conjunction.mpr
    ⟨(storePC_iff _).mpr ⟨_, st⟩, (heapPC_iff _).mpr ⟨_, heap⟩⟩⟩⟩

namespace Example

open NextCell

/-- The requested cells occupy positions three and one, leaving position two. -/
@[expose] def initial : Plan.View :=
  ⟨[], by simp, [(.lit (.nat 0), .lit .null), (.lit (.nat 2), .lit (.bool false)),
    (.lit (.nat 1), .lit (.nat 7))], [], .lit (.bool true), fun _ => none⟩

/-- Address order is decided by the requests, independently of heap enumeration. -/
@[expose] def requests : List Expr := [address, .var "i"]

/-- Input zero selects address one via the generated successor equation. -/
@[expose] def env : Env := Fresh.extendInput 0 1

theorem state_typed : typedState lang initial := by
  have num (i : Nat) : typable lang initial.types (.lit (.nat i)) :=
    ⟨.nat, .lit .nat (by intro h; cases h)⟩
  refine ⟨.lit .bool (by intro h; cases h), by simp [initial], ?_⟩
  intro p hp
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨num _, .null, .lit .null (by intro h; cases h)⟩
  · exact ⟨num _, .bool, .lit .bool (by intro h; cases h)⟩
  · exact ⟨num _, num _⟩

theorem model :
    Plan.pathOf lang initial env ([], [(0, .null), (2, .bool false), (1, .nat 7)]) := by
  have num (n : Nat) : HasType lang (.nat n) .dyn := .dyn .nat
  have bool (b : Bool) : HasType lang (.bool b) .dyn := .dyn .bool
  have nul : HasType lang .null .dyn := .dyn .null
  refine Plan.path_iff.mpr ⟨(NextCell.inhabited 0).1, fun _ _ h => by contradiction,
    ?_, .empty, ?_⟩
  · simp [initial, Holds, eval, bool]
  · simp only [initial, rowsAt, List.map, eval, ite_eq_left (num _), ite_eq_left (bool _),
      ite_eq_left nul]
    exact .add (.add (.add .empty (by simp) (num _)) (by simp) (bool _)) (by simp) nul

theorem positive {R : Type} (B : SMT.Reals R) :
    ∃ ys u g, (ys, u) ∈ witnesses lang (checkSat lang (Fresh.solver B lang defs)) requests
        initial ∧
      readsAt lang env requests ys [(1, .nat 7), (0, .null)] ∧
      Plan.pathOf lang u env ([], g) ∧ g.Perm [(2, .bool false)] := by
  have args : ∀ e ∈ requests, typable lang initial.types e := by
    intro e he
    simp [requests] at he
    rcases he with rfl | rfl
    · exact ⟨_, address_typed⟩
    · exact ⟨.nat, .unknown rfl trivial⟩
  refine witness B valid wf arity typed state_typed args model ?_ ?_
  · exact List.perm_middle (l₁ := [(0, V.null), (2, V.bool false)]) (l₂ := [])
  · change requests.mapM (eval lang env) = _
    simp only [requests, List.mapM_cons, List.mapM_nil,
      address_eval (show env "i" = some (.nat 0) from rfl), eval]
    rfl

end Example
end Papers.arxiv_2611_28916.Check.Search
