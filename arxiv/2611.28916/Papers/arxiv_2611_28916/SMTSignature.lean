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

public import Papers.arxiv_2611_28916.SMTDecode
public import Papers.arxiv_2611_28916.EncodeSorting

public section

namespace Papers.arxiv_2611_28916.SMT

/-! ## The background vocabulary (Figure 8 and Appendix C.1)

Names use disjoint tags for user-declared symbols. Standard theory ranks
are a parameter, as the paper leaves the external theory files implicit.
-/

open Enc

/-- The sort name of a declared source datatype. -/
@[expose] def delta (d : String) : String := "adt:" ++ d

/-- Native sorts and the Val wrapper sort. -/
@[expose] def nativeSort : Ty → Srt
  | .dyn => .named "Val" []
  | .null => .named "Null" []
  | .bool => .bool
  | .nat => .named "Int" []
  | .rat => .named "Real" []
  | .str => .named "String" []
  | .list t => .named "Seq" [nativeSort t]
  | .adt d => .named (delta d) []

/-- Unknown variables alone require an optional Val. -/
@[expose] def sortOf : Option Ty → Srt
  | some t => nativeSort t
  | none => .named "MaybeVal" []

/-- Nullary and unary sort symbols of C.1.1. -/
@[expose] noncomputable def arity (D : Decl) (n : String) : Option Nat := by
  classical
  exact if n = "Seq" then some 1
    else if n ∈ ["Int", "Real", "String", "Null", "Val", "MaybeVal"] ∨
      (∃ d, D.declared d ∧ n = delta d) then some 0 else none

/-- Constructors in the generated declarations. -/
inductive Ctor (D : Decl) : Ranks where
  | null : Ctor D "null" [] (nativeSort .null)
  | nullVal : Ctor D "nullVal" [nativeSort .null] (nativeSort .dyn)
  | bool : Ctor D "bool" [.bool] (nativeSort .dyn)
  | nat : Ctor D "nat" [nativeSort .nat] (nativeSort .dyn)
  | rat : Ctor D "rat" [nativeSort .rat] (nativeSort .dyn)
  | str : Ctor D "string" [nativeSort .str] (nativeSort .dyn)
  | list : Ctor D "list" [nativeSort (.list .dyn)] (nativeSort .dyn)
  | adt {d} : D.declared d → Ctor D (delta d) [nativeSort (.adt d)] (nativeSort .dyn)
  | someVal : Ctor D "some" [nativeSort .dyn] (sortOf none)
  | absent : Ctor D "absent" [] (sortOf none)
  | user {d c ts} : D.ctor c = some (ts, d) →
      Ctor D ("ctor:" ++ c) (ts.map nativeSort) (nativeSort (.adt d))

/-- Function symbols, their associated operations, and the recursive predicates. -/
inductive Extend (D : Decl) (std : Ranks) : Ranks where
  | prior {n ss s} : std n ss s → Extend D std n ss s
  | ctor {c ss s} : Ctor D c ss s → Extend D std c ss s
  | test {c ss s} : Ctor D c ss s → Extend D std ("is:" ++ c) [s] .bool
  | sel {c ss s} : Ctor D c ss s → ∀ i, Extend D std
      ("get:" ++ toString (Fin.val i) ++ ":" ++ c) [s] (ss.get i)
  | fn {f ts t} : D.func f = some (ts, t) →
      Extend D std ("fn:" ++ f) (ts.map nativeSort) (nativeSort t)
  | pre {f ts t} : D.func f = some (ts, t) →
      Extend D std ("pre:" ++ f) (ts.map nativeSort) .bool
  | fallback {f ts t} : D.func f = some (ts, t) →
      Extend D std ("else:" ++ f) (ts.map nativeSort) (nativeSort t)
  | reprNat : Extend D std "reprNat" [nativeSort .nat] .bool
  | reprRat : Extend D std "reprRat" [nativeSort .rat] .bool
  | reprVal : Extend D std "reprVal" [nativeSort .dyn] .bool
  | reprADT {d} : D.declared d →
      Extend D std ("repr:" ++ d) [nativeSort (.adt d)] .bool

/-- Environment-dependent signature. Free names are totalized at MaybeVal. -/
@[expose] noncomputable def signature (D : Decl) (T : Ctx) (std : Ranks) : Signature :=
  ⟨arity D, Extend D std, fun x => some (sortOf (T x))⟩

variable {D : Decl} {T : Ctx} {std : Ranks}

/-- Every declared constructor comes with a tester and one selector per field. -/
@[expose] noncomputable def patternOf {c ss s} (h : Ctor D c ss s) :
    Pattern (signature D T std) s ss where
  ctor := c
  test := "is:" ++ c
  get i := "get:" ++ toString i.val ++ ":" ++ c
  ctorRank := Extend.ctor h
  testRank := Extend.test h
  getRank i := Extend.sel h i

/-- The map on source types preserves well-formedness. -/
theorem native_sorted {t : Ty} (w : Wf D t) :
    Sorted (signature D T std) (nativeSort t) := by
  induction t with
  | bool => exact .bool
  | list t ih =>
    exact .named (by simp [signature, arity]) (by simpa using ih w)
  | adt d =>
    have hd : D.declared d := w
    have ne : delta d ≠ "Seq" := by
      intro eq
      have := congrArg String.length eq
      simp [delta] at this
      change 4 + d.length = 3 at this
      omega
    have ok : ∃ z, D.declared z ∧ delta d = delta z := ⟨d, hd, rfl⟩
    exact .named (by simp [signature, arity, ne, ok]) (by simp)
  | _ => exact .named (by simp [signature, arity]) (by simp)

/-- Lifting includes the undeclared case. -/
theorem sort_sorted {t : Option Ty} (w : SortWF D t) :
    Sorted (signature D T std) (sortOf t) := by
  cases t with
  | some t => exact native_sorted (w t rfl)
  | none => exact .named (by simp [signature, arity]) (by simp)

/-- The signature contains the output sort of a sorted target circuit. -/
theorem packet_sorted {p : Packet} (h : Enc.Sorted D T p) :
    Sorted (signature D T std) (sortOf p.sort) :=
  sort_sorted h.result

/-- Rank checking for the argument vector. -/
theorem args_sorted {ts : List Ty} (h : ∀ t ∈ ts, Wf D t) :
    ∀ s ∈ ts.map nativeSort, Sorted (signature D T std) s := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact native_sorted (h t ht)

/-- A constructor cannot mention a malformed sort. -/
theorem ctor_sorted (gd : Good D) {c ss s} (h : Ctor D c ss s) :
    Sorted (signature D T std) s ∧ ∀ t ∈ ss, Sorted (signature D T std) t := by
  cases h with
  | user hc =>
    obtain ⟨d, w⟩ := gd.ctor _ _ _ hc
    exact ⟨native_sorted d, args_sorted w⟩
  | adt hd => exact ⟨native_sorted trivial, by simpa using
      (native_sorted (T := T) (std := std) (D := D) (t := Ty.adt _) hd)⟩
  | someVal => exact ⟨sort_sorted (fun _ h => by cases h),
      by simpa using (native_sorted (T := T) (std := std) (D := D) (t := .dyn) trivial)⟩
  | absent => exact ⟨sort_sorted (fun _ h => by cases h), by simp⟩
  | null => exact ⟨native_sorted trivial, by simp⟩
  | bool => exact ⟨native_sorted trivial, by simp; exact .bool⟩
  | _ => exact ⟨native_sorted trivial, by simp; apply native_sorted; trivial⟩

/-- A well-formed extension remains a valid signature. -/
theorem signature_valid (gd : Good D) (wf : ContextWF D T)
    (base : ∀ n ss s, std n ss s → Sorted (signature D T std) s ∧
      ∀ t ∈ ss, Sorted (signature D T std) t) :
    (signature D T std).Valid := by
  constructor
  · intro n ss s rank
    change Extend D std n ss s at rank
    cases rank with
    | prior h => exact base _ _ _ h
    | ctor h => exact ctor_sorted gd h
    | test h => exact ⟨.bool, by simpa using (ctor_sorted (T := T) (std := std) gd h).1⟩
    | sel h i =>
      obtain ⟨a, b⟩ := ctor_sorted (T := T) (std := std) gd h
      exact ⟨b _ (List.get_mem _ i), by simpa using a⟩
    | fn h | fallback h =>
      obtain ⟨a, b⟩ := gd.func _ _ _ h
      exact ⟨native_sorted a, args_sorted b⟩
    | pre h => exact ⟨.bool, args_sorted (gd.func _ _ _ h).2⟩
    | reprADT h => exact ⟨.bool, by simp; apply native_sorted; exact h⟩
    | _ => exact ⟨.bool, by simp; apply native_sorted; trivial⟩
  · intro x t h
    change some (sortOf (T x)) = some t at h
    cases h
    exact sort_sorted (wf x)

end Papers.arxiv_2611_28916.SMT
