module

/- Source paper attribution (adapted work):
Shivanandan Tamil Kumaran, Andreas Lööw and Philippa Gardner,
“An End-to-End Theory for Compositional Symbolic Execution:
From Expressive Specifications to SMT (Extended Version)”,
arXiv:2611.28916v1 (21 November 2026). https://arxiv.org/abs/2611.28916v1
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes the SMT
semantics and encoding. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.SMTGround

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## From the recursive guard equations to the query interface -/

open Enc

variable {R : Type} {B : Reals R} {D : Decl} {t : Ty} {g : Ground R} {v : V}

/-- The generated guard at a particular native or dynamic sort. -/
@[expose] def Repr (B : Reals R) (D : Decl) (t : Ty) (g : Ground R) : Prop :=
  ∃ v, Reads B D t g v

/-- The Int guard is exactly non-negativity. -/
theorem integer_guard (z : Int) : Repr B D .nat (.int z) ↔ reprNat z := by
  rw [reprNat_iff]
  constructor
  · rintro ⟨_, h⟩
    cases h
    exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, .nat⟩

/-- The Real guard is the positive integer quotient test. -/
theorem real_guard (x : R) : Repr B D .rat (.real x) ↔ reprRat B x := by
  rw [reprRat_iff]
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | @rat q pos => exact ⟨q, pos, rfl⟩
  · rintro ⟨q, h, rfl⟩
    exact ⟨_, .rat (h := h)⟩

/-- The wrapper tester chooses the disjunct, then its selector exposes the payload. -/
theorem dynamic_guard : Repr B D .dyn (.wrap t g) ↔ Wrapper t ∧ Repr B D t g := by
  constructor
  · rintro ⟨v, h⟩
    cases h with
    | dyn w r => exact ⟨w, v, r⟩
  · rintro ⟨w, v, r⟩
    exact ⟨v, .dyn w r⟩

/-- The Seq guard checks all in-range indices and no out-of-range selector. -/
theorem list_guard (gs : List (Ground R)) (wt : Wf D t) :
    Repr B D (.list t) (.seq gs) ↔ ∀ i (h : i < gs.length), Repr B D t gs[i] := by
  constructor
  · rintro ⟨_, h⟩ i hi
    cases h with
    | list _ hs =>
      obtain ⟨v, _, k⟩ := hs.at_index i hi
      exact ⟨v, k⟩
  · intro all
    suffices ∃ vs, Elements B D t gs vs by
      obtain ⟨_, h⟩ := this
      exact ⟨_, .list wt h⟩
    induction gs with
    | nil => exact ⟨_, .nil⟩
    | cons a as ih =>
      obtain ⟨_, h⟩ := all 0 (by simp)
      obtain ⟨_, hs⟩ := ih fun i hi => all (i + 1) (by simpa using hi)
      exact ⟨_, .cons h hs⟩

/-- For user-defined ADTs exactly the matching constructor can contribute. -/
theorem adt_guard (d c : String) (gs : List (Ground R)) :
    Repr B D (.adt d) (.node d c gs) ↔
      D.declared d ∧ ∃ ts, D.ctor c = some (ts, d) ∧ ∃ vs, Fields B D ts gs vs := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | adt hd hc hs => exact ⟨hd, _, hc, _, hs⟩
  · rintro ⟨hd, _, hc, _, hs⟩
    exact ⟨_, .adt hd hc hs⟩

/-- Decode on the positive rational image, returning an irrelevant default elsewhere. -/
@[expose] noncomputable def realData (B : Reals R) (x : R) : V := by
  classical
  exact if h : ∃ q, 0 < q ∧ B.cast q = x then
    .rat h.choose h.choose_spec.1 else .null

/-- Injectivity of the embedding makes this choice unique. -/
theorem realData_cast (B : Reals R) (q : Rat) (h : 0 < q) :
    realData B (B.cast q) = .rat q h := by
  have ok : ∃ z, 0 < z ∧ B.cast z = B.cast q := ⟨q, h, rfl⟩
  unfold realData
  rw [dite_eq_left ok]
  have eq := B.faithful _ _ ok.choose_spec.2
  congr

/-- Erase wrappers after guard checking. All undefined cases here are
irrelevant since failed guards are classified separately. -/
@[expose] noncomputable def erase (B : Reals R) : Ground R → V
  | .null | .absent => .null
  | .bool b => .bool b
  | .int z => .nat z.toNat
  | .real r => realData B r
  | .str s => .str s
  | .seq gs => .list (gs.map (fun g => erase B g))
  | .node d c gs => .ctor d c (gs.map (fun g => erase B g))
  | .wrap _ x | .present x => erase B x

/-- The C.5 relation gives a unique answer for every admitted ground term. -/
theorem Reads.erase_eq (h : Reads B D t g v) : erase B g = v := by
  induction h using Reads.rec
    (motive_2 := fun _ gs vs _ => gs.map (erase B) = vs)
    (motive_3 := fun _ gs vs _ => gs.map (erase B) = vs) with
  | null | bool | nat | str => simp [erase]
  | nil | empty => rfl
  | @rat q h => rw [erase, realData_cast B q h]
  | list _ _ ih => simp only [erase, ih]
  | adt _ _ _ ih => simp only [erase, ih]
  | dyn _ _ ih => rw [erase, ih]
  | cons _ _ h hs | more _ _ h hs => simp only [List.map_cons, h, hs]

/-- C.4 interpreted at the declared sort. MaybeVal has a separate absent case. -/
inductive ReadVar (B : Reals R) (D : Decl) : Option Ty → Ground R → Option V → Prop where
  | known {t : Ty} {g : Ground R} {v : V} : Reads B D t g v → ReadVar B D (some t) g (some v)
  | absent : ReadVar B D none .absent none
  | present {g : Ground R} {v : V} : Reads B D .dyn g v → ReadVar B D none (.present g) (some v)

/-- At MaybeVal, the selector is only read behind its tester. -/
theorem maybe_guard : (∃ r, ReadVar B D none (.present g) r) ↔ Repr B D .dyn g := by
  constructor
  · rintro ⟨_, h⟩
    cases h with
    | present r => exact ⟨_, r⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, .present hv⟩

/-- The normalized observation of the tree. The extra tag is only observable
through failure of the guard, so it suffices to use one representative. -/
@[expose] noncomputable def normalize (B : Reals R) (D : Decl)
    (τ : Option Ty) (g : Ground R) : U := by
  classical
  exact if ∃ r, ReadVar B D τ g r then
    match g with
    | .absent => .absent
    | _ => .rep (erase B g)
  else .extra 0

variable {τ : Option Ty} {r : Option V}

/-- Normalize exactly the source result on successful reads. -/
theorem ReadVar.normalize_eq (h : ReadVar B D τ g r) : normalize B D τ g = embed r := by
  unfold normalize
  rw [ite_eq_left (show ∃ v, ReadVar B D τ g v from ⟨_, h⟩)]
  cases h with
  | absent => rfl
  | present k => simp [erase, k.erase_eq, embed]
  | known k =>
    have e := k.erase_eq
    cases k <;> exact congrArg U.rep e

/-- The recursive equations and the representability guard agree at all inputs. -/
theorem guard_iff (B : Reals R) (D : Decl) (τ : Option Ty) (g : Ground R) :
    Guard D τ (normalize B D τ g) ↔ ∃ r, ReadVar B D τ g r := by
  constructor
  · rintro ⟨r, hr, _⟩
    apply Classical.byContradiction
    intro bad
    unfold Equiv normalize at hr
    rw [ite_eq_right bad] at hr
    cases r <;> cases hr
  · rintro ⟨r, hr⟩
    refine ⟨r, hr.normalize_eq, ?_, ?_⟩
    · intro u ht
      cases hr with
      | known k => cases ht; exact ⟨_, rfl, k.typed⟩
      | absent | present => cases ht
    · intro x hx
      cases hr with
      | known k => cases hx; exact .dyn k.typed
      | present k => cases hx; exact k.typed
      | absent => cases hx

/-- Every value passing the query guard has a realizing ground SMT term. -/
theorem realize (B : Reals R) {u : U} (h : Guard D τ u) :
    ∃ g, normalize B D τ g = u ∧ ∃ r, ReadVar B D τ g r := by
  obtain ⟨r, e, ht, hl⟩ := h
  have ex : ∃ g, ReadVar B D τ g r := by
    cases τ with
    | some t =>
      obtain ⟨v, rfl, hv⟩ := ht t rfl
      obtain ⟨g, hg⟩ := (represent B hv).1
      exact ⟨_, .known hg⟩
    | none =>
      cases r with
      | none => exact ⟨_, .absent⟩
      | some v =>
        obtain ⟨g, hg⟩ := (represent B (hl v rfl)).2
        exact ⟨_, .present hg⟩
  obtain ⟨g, hg⟩ := ex
  exact ⟨g, hg.normalize_eq.trans e.symm, r, hg⟩

end Papers.arxiv_2611_28916.SMT
