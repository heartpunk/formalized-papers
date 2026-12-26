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

public import Papers.arxiv_2611_28916.SMTModel
public import Papers.arxiv_2611_28916.SMTSemantics

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## Ground representations in the background theory (§6.2, Appendix C.2 and C.5)

A ground tree includes the wrapper constructors. In particular, the
integer carrier contains negatives and the real carrier may have
irrational elements. `Reads` only accepts representable trees. The real
theory is a parameter; the only properties used are an injective rational
embedding and agreement on positivity. This avoids replacing Real by Rat.
-/

open Enc

/-- Positivity in the chosen Real structure. -/
@[expose] def Positive (R : Type) := R → Prop

/-- The fragment of real arithmetic needed for representability. The quotient
of two integers is interpreted by embedding their exact rational quotient. -/
structure Reals (R : Type) where
  /-- Interpretation of rational constants. -/
  cast : Rat → R
  /-- Interpretation of comparison with zero. -/
  positive : Positive R
  faithful : ∀ a b, cast a = cast b → a = b
  pos : ∀ q, positive (cast q) ↔ 0 < q

variable {R : Type}

/-- Appendix C.2. The natural guard at native sort Int. -/
@[expose] def reprNat (z : Int) : Prop := 0 ≤ z

/-- Appendix C.2. An integer quotient with nonzero denominator and positive result. -/
@[expose] def reprRat (B : Reals R) (x : R) : Prop :=
  ∃ n d : Int, d ≠ 0 ∧ x = B.cast (Rat.divInt n d) ∧ B.positive x

/-- Every representable integer denotes a natural and conversely. -/
theorem reprNat_iff (z : Int) : reprNat z ↔ ∃ n : Nat, z = ↑n := by
  unfold reprNat
  constructor
  · intro h
    exact ⟨z.toNat, by omega⟩
  · rintro ⟨n, rfl⟩
    omega

/-- Exact agreement with the positive rationals, including reduced denominators. -/
theorem reprRat_iff (B : Reals R) (x : R) :
    reprRat B x ↔ ∃ q : Rat, 0 < q ∧ B.cast q = x := by
  constructor
  · rintro ⟨n, d, _, rfl, h⟩
    exact ⟨_, (B.pos _).mp h, rfl⟩
  · rintro ⟨q, h, rfl⟩
    refine ⟨q.num, ↑q.den, ?_, by rw [Rat.num_divInt_den], (B.pos _).mpr h⟩
    have hh := q.den_nz
    omega

/-- Constructor trees over the base carriers. `wrap` is indexed by the native
type of its field. A list wrapper always has field sort Seq(Val). -/
inductive Ground (R : Type) where
  | null
  | bool (b : Bool)
  | int (z : Int)
  | real (r : R)
  | str (s : String)
  | seq (xs : List (Ground R))
  | node (d c : String) (xs : List (Ground R))
  | wrap (t : Ty) (x : Ground R)
  | absent
  | present (x : Ground R)

/-- Wrapper alternatives for Val. There is no wrapper of Val around Val. -/
inductive Wrapper : Ty → Prop where
  | null : Wrapper .null
  | bool : Wrapper .bool
  | nat : Wrapper .nat
  | rat : Wrapper .rat
  | str : Wrapper .str
  | list : Wrapper (.list .dyn)
  | adt {d} : Wrapper (.adt d)

mutual
  /-- Representability and its witness at each native or dynamic sort. -/
  inductive Reads (B : Reals R) (D : Decl) : Ty → Ground R → V → Prop where
    | null : Reads B D .null .null .null
    | bool {b} : Reads B D .bool (.bool b) (.bool b)
    | nat {n : Nat} : Reads B D .nat (.int ↑n) (.nat n)
    | rat {q h} : Reads B D .rat (.real (B.cast q)) (.rat q h)
    | str {s} : Reads B D .str (.str s) (.str s)
    | list {t gs vs} : Wf D t → Elements B D t gs vs →
        Reads B D (.list t) (.seq gs) (.list vs)
    | adt {d c ts gs vs} : D.declared d → D.ctor c = some (ts, d) → Fields B D ts gs vs →
        Reads B D (.adt d) (.node d c gs) (.ctor d c vs)
    | dyn {t g v} : Wrapper t → Reads B D t g v → Reads B D .dyn (.wrap t g) v
  /-- Representability of every element of the sequence, in order. -/
  inductive Elements (B : Reals R) (D : Decl) : Ty → List (Ground R) → List V → Prop where
    | nil {t} : Elements B D t [] []
    | cons {t g v gs vs} : Reads B D t g v → Elements B D t gs vs →
        Elements B D t (g :: gs) (v :: vs)
  /-- All fields in a constructor have the declared sorts and pass their guards. -/
  inductive Fields (B : Reals R) (D : Decl) : List Ty → List (Ground R) → List V → Prop where
    | empty : Fields B D [] [] []
    | more {t g v ts gs vs} : Reads B D t g v → Fields B D ts gs vs →
        Fields B D (t :: ts) (g :: gs) (v :: vs)
end

variable {B : Reals R} {D : Decl} {t : Ty} {g : Ground R} {v : V}

/-- The list condition can be tested at every index, just as with seq.nth. -/
theorem Elements.at_index {gs : List (Ground R)} {vs : List V}
    (h : Elements B D t gs vs) (i : Nat) (hi : i < gs.length) :
    ∃ v, vs[i]? = some v ∧ Reads B D t gs[i] v := by
  induction gs generalizing i vs with
  | nil => simp at hi
  | cons a as ih =>
    cases h with
    | cons ha hs =>
      cases i with
      | zero => exact ⟨_, rfl, ha⟩
      | succ j => exact ih hs j (by simpa using hi)

/-- A successful read gives a value of the declared source type. -/
theorem Reads.typed (h : Reads B D t g v) : HasType D v t := by
  induction h using Reads.rec
    (motive_2 := fun t _ vs _ => ∀ x ∈ vs, HasType D x t)
    (motive_3 := fun ts _ vs _ => Args D vs ts) with
  | null => exact .null
  | bool => exact .bool
  | nat => exact .nat
  | rat => exact .rat
  | str => exact .str
  | list wt _ ih => exact .list wt ih
  | adt hd hc _ ih => exact .ctor hd hc ih
  | dyn _ _ ih => exact .dyn ih
  | nil _ hx => cases hx
  | cons _ _ hv hs x hx =>
    rcases List.mem_cons.mp hx with rfl | tail
    · exact hv
    · exact hs x tail
  | empty => exact .nil
  | more _ _ hv hs => exact .cons hv hs

/-- Fields with a common declared type form a homogeneous sequence. -/
theorem Fields.elements {gs : List (Ground R)} {vs : List V}
    (h : Fields B D (List.replicate vs.length t) gs vs) : Elements B D t gs vs := by
  induction vs generalizing gs with
  | nil => cases h; exact .nil
  | cons v vs ih =>
    rw [List.length_cons, List.replicate_succ] at h
    cases h with
    | more head tail => exact .cons head (ih tail)

/-- Every source value has both a native and a dynamic representation. -/
theorem represent (B : Reals R) (h : HasType D v t) :
    (∃ g, Reads B D t g v) ∧ ∃ g, Reads B D .dyn g v := by
  induction h using HasType.rec
    (motive_2 := fun vs ts _ =>
      (∃ gs, Fields B D ts gs vs) ∧ ∃ gs, Elements B D .dyn gs vs) with
  | null => exact ⟨⟨_, .null⟩, _, .dyn .null .null⟩
  | bool => exact ⟨⟨_, .bool⟩, _, .dyn .bool .bool⟩
  | nat => exact ⟨⟨_, .nat⟩, _, .dyn .nat .nat⟩
  | rat => exact ⟨⟨_, .rat⟩, _, .dyn .rat .rat⟩
  | str => exact ⟨⟨_, .str⟩, _, .dyn .str .str⟩
  | listArgs wt _ ih =>
    obtain ⟨⟨_, fields⟩, _, elems⟩ := ih
    exact ⟨⟨_, .list wt fields.elements⟩, _, .dyn .list (.list trivial elems)⟩
  | ctor hd hc _ ih =>
    obtain ⟨_, fields⟩ := ih.1
    exact ⟨⟨_, .adt hd hc fields⟩, _, .dyn .adt (.adt hd hc fields)⟩
  | dyn _ ih => exact ⟨ih.2, ih.2⟩
  | nil => exact ⟨⟨_, .empty⟩, _, .nil⟩
  | cons _ _ hv hs =>
    obtain ⟨⟨_, v₁⟩, _, v₂⟩ := hv
    obtain ⟨⟨_, s₁⟩, _, s₂⟩ := hs
    exact ⟨⟨_, .more v₁ s₁⟩, _, .cons v₂ s₂⟩

end Papers.arxiv_2611_28916.SMT
