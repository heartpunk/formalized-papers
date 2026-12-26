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

public import Papers.arxiv_2611_28916.Outcomes

public section

namespace Papers.arxiv_2611_28916.Check.Search

open Enc SelectCell

/-! ## Abort projection of single-resource consumption on live heaps

CSE/theories/Instantiation/LinearMemoryModel.v:375–381, 638–648.
A negative points-to request asks for a freed cell. A live binding causes
an abort with no outputs. Absence is a different abort for both polarities.
The two rules with a freed binding require a larger memory representation.
-/

/-- Polarity of the resource, independent of the verification mode. -/
inductive Resource where
  /-- Request a live binding and its value. -/
  | positive
  /-- Request an explicit freed binding at the address. -/
  | negative

/-- Only a negative request aborts on a live binding. -/
@[expose] def collisions (k : Resource) (a : Expr) (s : Plan.View) :
    List (List Expr × Plan.View) :=
  match k with
  | .positive => []
  | .negative => s.mem.map fun p => ([], Plan.assumePure (hit a p.1) s)

/-- Candidates for abort only. A successful positive request goes through
the existing deletion plan. Wrong arity does not evaluate the arguments. -/
@[expose] def faults (k : Resource) (ins : List Expr) (s : Plan.View) :
    List (List Expr × Plan.View) :=
  match ins with
  | [a] => (outputs [] [a], stop [a] s) :: collisions k a s
  | _ => [([], s)]

/-- Run the same OX state filter as for successful consumption. -/
@[expose] noncomputable def aborts (D : Decl) (check : Checker) (k : Resource)
    (ins : List Expr) (s : Plan.View) :=
  (faults k ins s).filter fun p => stateSat check (linear D) .ox p.2 != .unsat

variable {D : Decl} {θ : Env} {s t : Plan.View} {a : Expr} {n : Nat}
  {ins out : List Expr} {k : Resource} {store : List (String × V)}
  {μ f : Heap} {check : Checker}

/-- Every feasible abort candidate survives pruning, including UNKNOWN. -/
private theorem keep (ok : Reliable D check) (pick : (out, t) ∈ faults k ins s)
    (post : Plan.pathOf D t θ (store, f)) : (out, t) ∈ aborts D check k ins s :=
  List.mem_filter.mpr ⟨pick, bne_iff_ne.mpr (state_ox ok (linear_support D).1 ⟨_, _, post⟩)⟩

/-- Zero arguments or at least two arguments leave the symbolic state
literally unchanged, with one abort and no diagnostic for either polarity. -/
theorem wrong_arity (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (bad : ins.length ≠ 1) (k : Resource) : aborts D check k ins s = [([], s)] := by
  have eq : faults k ins s = [([], s)] := by
    cases ins with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => exact (bad rfl).elim
      | cons => rfl
  have live := state_ox ok (linear_support D).1 ⟨_, _, model⟩
  simp [aborts, eq, live]

private theorem binding (mem : Represents D (rowsAt D θ s.mem) μ)
    (addr : eval D θ a = some (.nat n)) :
    (∃ p ∈ s.mem, Holds D θ (hit a p.1)) ↔ n ∈ μ.map Prod.fst := by
  constructor
  · rintro ⟨⟨b, x⟩, row, eq⟩
    have hb := (Plan.equal_values eq).symm.trans addr
    obtain ⟨v, hv, _⟩ := (mem.condition.2 _ (List.mem_map_of_mem row)).2
    exact List.mem_map.mpr ⟨(n, v), (row_iff mem).mpr ⟨b, x, row, hb, hv⟩, rfl⟩
  · intro h
    obtain ⟨⟨i, v⟩, here, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, x, row, hb, _⟩ := (row_iff mem).mp here
    refine ⟨(b, x), row, ?_⟩
    unfold Holds hit
    rw [eval, addr]
    simp [hb, Binary.eval]

private theorem singleton_faults :
    faults k [a] s = (outputs [] [a], stop [a] s) :: collisions k a s := rfl

private theorem negative_iff :
    (out, t) ∈ collisions k a s ↔ k = .negative ∧ out = [] ∧
      ∃ p ∈ s.mem, t = Plan.assumePure (hit a p.1) s := by
  unfold collisions
  cases k with
  | positive => simp
  | negative =>
    constructor
    · intro h
      obtain ⟨p, member, e⟩ := List.mem_map.mp h
      cases e
      exact ⟨rfl, rfl, p, member, rfl⟩
    · rintro ⟨_, rfl, p, member, rfl⟩
      exact List.mem_map.mpr ⟨p, member, rfl⟩

/-- Exact abort behavior at a represented input. A live positive hit has
no modeled abort. A live negative hit has empty output. Both polarities
diagnose absence with the symbolic address. No abort consumes memory. -/
theorem abort_iff (ok : Reliable D check) (model : Plan.pathOf D s θ (store, μ))
    (addr : eval D θ a = some (.nat n)) :
    (∃ t, (out, t) ∈ aborts D check k [a] s ∧ Plan.pathOf D t θ (store, f)) ↔
      f = μ ∧ ((n ∉ μ.map Prod.fst ∧ out = [.lit (.str "MissingCell"), a]) ∨
        (k = .negative ∧ n ∈ μ.map Prod.fst ∧ out = [])) := by
  have mem := (Plan.path_iff.mp model).2.2.2.2
  have unchanged (h : Plan.pathOf D s θ (store, f)) : f = μ :=
    Option.some.inj ((Replay.cells_read (Plan.path_iff.mp h).2.2.2.2).symm.trans
      (Replay.cells_read mem))
  constructor
  · rintro ⟨u, chosen, post⟩
    have pick := (List.mem_filter.mp chosen).1
    rw [singleton_faults, List.mem_cons] at pick
    rcases pick with eq | other
    · cases eq
      obtain ⟨guard, frame⟩ := Plan.pure_iff.mp post
      exact ⟨unchanged frame, .inl ⟨(absent mem addr).mp guard, rfl⟩⟩
    · obtain ⟨pol, none, p, row, rfl⟩ := negative_iff.mp other
      obtain ⟨guard, frame⟩ := Plan.pure_iff.mp post
      exact ⟨unchanged frame, .inr ⟨pol, (binding mem addr).mp ⟨p, row, guard⟩, none⟩⟩
  · rintro ⟨rfl, h⟩
    rcases h with ⟨missing, rfl⟩ | ⟨rfl, here, rfl⟩
    · have post : Plan.pathOf D (stop [a] s) θ (store, _) :=
        Plan.pure_iff.mpr ⟨(absent mem addr).mpr missing, model⟩
      exact ⟨_, keep ok (by rw [singleton_faults]; exact List.mem_cons_self) post, post⟩
    · obtain ⟨p, row, guard⟩ := (binding mem addr).mpr here
      have post := Plan.pure_iff.mpr (And.intro guard model)
      refine ⟨_, keep ok ?_ post, post⟩
      rw [singleton_faults, List.mem_cons]
      exact .inr (negative_iff.mpr ⟨rfl, rfl, p, row, rfl⟩)

namespace Example

open NextCell

/-- The same generated address admits the live-cell error precisely for a
negative request, even though the cell's value is perfectly well typed. -/
theorem polarity (k : Resource) :
    (∃ t, ([], t) ∈ aborts lang (Fresh.test lang) k [address] initial ∧
      Plan.pathOf lang t env ([], [(0, .null), (2, .bool false), (1, .nat 7)])) ↔
      k = .negative := by
  have ok : Reliable lang (Fresh.test lang) := Fresh.sound (Front.Data.good valid wf)
  rw [abort_iff ok model (address_eval (show env "i" = some (.nat 0) from rfl))]
  simp

end Example

end Papers.arxiv_2611_28916.Check.Search
