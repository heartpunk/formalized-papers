module

/- Source paper attribution (adapted work):
Steven Keuchel, Sander Huyghebaert, Georgy Lukyanov and Dominique Devriese,
“Verified Symbolic Execution with Kripke Specification Monads (and No Meta-programming)”,
Proc. ACM Program. Lang. 6, ICFP, Article 97 (2022). https://doi.org/10.1145/3547628
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
This AI-assisted Lean adaptation gives new definitions and proofs for the paper's
verification condition generators. No endorsement is implied. See README.md for notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Append
public import Papers.katamaran.ListSolver

/-! # Table 1 through the generator
Independent core expressions for v3 test/LinkedList.v:187–240. Each letE adds
one result to the local store, including unit results of ghost operations.
-/

public section

namespace Papers.katamaran.AppendVC

open LinkedLists

/-- Count on return after reading the tail and restoring the original cell. -/
abbrev lengthBody : Exp lang Link Int :=
  .split .var
    (.letE (callF .openCons Prod.snd)
      (.letE (callF .snd (fun s => s.1.2))
        (.letE (callF .length Prod.snd)
          (.letE (callF .closeCons (fun s => s.1.1.1.2))
            (.ret (.app (fun s => 1 + s.1.2) .var))))))
    (.letE (callF .closeNil Prod.snd)
      (.letE (callF .openNil (fun _ => ())) (.ret (.lit 0))))

/-- Read both components, recursively copy the tail, then allocate and fold. -/
abbrev copyBody : Exp lang Link Link :=
  .split .var
    (.letE (callF .openCons Prod.snd)
      (.letE (callF .fst (fun s => s.1.2))
        (.letE (callF .snd (fun s => s.1.1.2))
          (.letE (callF .copy Prod.snd)
            (.letE (callF .mkcons (fun s => (s.1.1.2, s.2)))
              (.letE (callF .closeCons (fun s => s.1.1.1.1.1.2))
                (.letE (callF .closeCons (fun s => s.1.2))
                  (.ret (.app (fun s => .inl s.1.1.2) .var)))))))))
    (.letE (callF .closeNil Prod.snd)
      (.letE (callF .openNil (fun _ => ()))
        (.letE (callF .openNil (fun _ => ())) (.ret (.lit (.inr ()))))))

/-- Rewire the head, fold it into the accumulator and recurse on the saved link. -/
abbrev reverseLoopBody : Exp lang (Link × Link) Link :=
  .split (.app Prod.fst .var)
    (.letE (callF .openCons Prod.snd)
      (.letE (callF .snd (fun s => s.1.2))
        (.letE (callF .setsnd (fun s => (s.1.1.2, s.1.1.1.2)))
          (.letE (callF .closeCons (fun s => s.1.1.1.2))
            (callF .reverseloop (fun s => (s.1.1.2, .inl s.1.1.1.1.2)))))))
    (.letE (callF .closeNil Prod.snd) (.ret (.app (fun s => s.1.1.2) .var)))

/-- Establish the empty accumulator and transfer control to the helper. -/
abbrev reverseBody : Exp lang Link Link :=
  .letE (callF .openNil (fun _ => ()))
    (callF .reverseloop (fun s => (s.1, .inr ())))

theorem length_vc : vc (spec .length) lengthBody := by
  rintro ⟨p, xs⟩ _
  constructor
  · rintro a ha
    have e : p = .inl a := ha
    subst p
    refine ⟨(a, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨x, ys, n⟩ h
    have e : xs = x :: ys := (holds_one _ _).mp h
    subst xs
    refine ⟨(a, x, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro t ⟨⟩ h
    have e : t = n := (holds_one _ _).mp h
    subst t
    refine ⟨(n, ys), rfl, holds_nil _, [.pair a x n], _, _, rfl, rfl, ?_⟩
    rintro i ⟨⟩ h
    have e : i = ys.length := (holds_one _ _).mp h
    subst i
    refine ⟨(a, x, ys, n), rfl, holds_nil _, [.list n ys], _, _, rfl, rfl,
      [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(), (holds_one _ _).mpr ?_, [], _, _, rfl, rfl, trivial⟩
    change 1 + (ys.length : Int) = ((x :: ys).length : Int)
    exact (ListSolver.length_step x ys _ rfl).symm
  · rintro z hz
    have e : p = .inr z := hz
    subst p
    refine ⟨(z, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ h
    have e : xs = [] := (holds_one _ _).mp h
    subst xs
    refine ⟨(), rfl, holds_nil _, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), (holds_one _ _).mpr rfl, [], _, _, rfl, rfl, trivial⟩

theorem copy_vc : vc (spec .copy) copyBody := by
  rintro ⟨p, xs⟩ _
  constructor
  · rintro a ha
    have e : p = .inl a := ha
    subst p
    refine ⟨(a, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨x, ys, n⟩ h
    have e : xs = x :: ys := (holds_one _ _).mp h
    subst xs
    refine ⟨(a, x, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro i ⟨⟩ h
    have e : i = x := (holds_one _ _).mp h
    subst i
    refine ⟨(a, x, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro t ⟨⟩ h
    have e : t = n := (holds_one _ _).mp h
    subst t
    refine ⟨(n, ys), rfl, holds_nil _, [.pair a x n], _, _, rfl, rfl, ?_⟩
    rintro z ⟨⟩ _
    refine ⟨(x, z), rfl, holds_nil _, ?_⟩
    rintro b ⟨⟩ _
    refine ⟨(a, x, ys, n), rfl, holds_nil _, [.pair b x z, .list n ys, .list z ys],
      _, _, rfl, rfl, [.pair b x z], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(b, x, ys, z), rfl, holds_nil _, [.list (.inl a) (x :: ys)], _, _, rfl, rfl,
      [.list (.inl a) (x :: ys)], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), holds_nil _, [.list (.inl b) (x :: ys)], _, _, rfl, rfl,
      [], _, _, rfl, rfl, trivial⟩
  · rintro z hz
    have e : p = .inr z := hz
    subst p
    refine ⟨(z, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ h
    have e : xs = [] := (holds_one _ _).mp h
    subst xs
    refine ⟨(), rfl, holds_nil _, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(), rfl, holds_nil _, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), holds_nil _, [], _, _, rfl, rfl, [], _, _, rfl, rfl, trivial⟩

theorem reverseLoop_vc : vc (spec .reverseloop) reverseLoopBody := by
  rintro ⟨⟨p, q⟩, xs, ys⟩ _
  constructor
  · rintro a ha
    have e : p = .inl a := ha
    subst p
    refine ⟨(a, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨x, us, n⟩ h
    have e : xs = x :: us := (holds_one _ _).mp h
    subst xs
    refine ⟨(a, x, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro t ⟨⟩ h
    have e : t = n := (holds_one _ _).mp h
    subst t
    refine ⟨((a, q), x, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(a, x, ys, q), rfl, holds_nil _, [], _, _, rfl, rfl, [.list n us],
      _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨((n, .inl a), us, x :: ys), rfl, holds_nil _, [.list (.inl a) (x :: ys)],
      _, _, rfl, rfl, [], _, _, rfl, rfl, ?_⟩
    rintro r zs h
    have e : zs = us.reverse ++ x :: ys := (holds_one _ _).mp h
    refine ⟨zs, (holds_one _ _).mpr ?_, [], _, _, rfl, rfl, trivial⟩
    change zs = (x :: us).reverse ++ ys
    exact ListSolver.loop_step x us ys zs e
  · rintro z hz
    have e : p = .inr z := hz
    subst p
    refine ⟨(z, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ h
    have e : xs = [] := (holds_one _ _).mp h
    subst xs
    exact ⟨ys, (holds_one _ _).mpr rfl, [], _, _, rfl, rfl, trivial⟩

theorem reverse_vc : vc (spec .reverse) reverseBody := by
  rintro ⟨p, xs⟩ _
  refine ⟨(), rfl, holds_nil _, ?_⟩
  rintro ⟨⟩ ⟨⟩ _
  refine ⟨((p, .inr ()), xs, []), rfl, holds_nil _, [.list (.inr ()) []], _, _, rfl, rfl,
    [], _, _, rfl, rfl, ?_⟩
  rintro r zs h
  have e : zs = xs.reverse ++ [] := (holds_one _ _).mp h
  exact ⟨zs, (holds_one _ _).mpr (e.trans (List.append_nil _)), [], _, _, rfl, rfl, trivial⟩

theorem length_symbolic : (VC Pointwise.defer (spec .length) lengthBody).sat () :=
  Deferred.defer_valid _ _ length_vc

theorem copy_symbolic : (VC Pointwise.defer (spec .copy) copyBody).sat () :=
  Deferred.defer_valid _ _ copy_vc

theorem reverseLoop_symbolic : (VC Pointwise.defer (spec .reverseloop) reverseLoopBody).sat () :=
  Deferred.defer_valid _ _ reverseLoop_vc

theorem reverse_symbolic : (VC Pointwise.defer (spec .reverse) reverseBody).sat () :=
  Deferred.defer_valid _ _ reverse_vc

end Papers.katamaran.AppendVC
