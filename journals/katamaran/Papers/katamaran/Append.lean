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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.katamaran.Defer
public import Papers.katamaran.LinkedLists
public import Papers.katamaran.SolverBridge

public section

namespace Papers.katamaran.AppendVC

/- Fig. 18, adapted from the PR9Check example cited in README.md. -/
open LinkedLists

/-- Linked-list procedures of Fig. 18 and Table 1, including the v3 ghost calls. -/
inductive Name where
  | append | appendloop | snd | setsnd | openCons | closeCons | closeNil
  | length | copy | reverse | reverseloop | fst | mkcons | openNil

/-- Parameter stores for the list operations, distinguishing pointers from links. -/
abbrev arg : Name → Type
  | .length | .copy | .reverse => Link
  | .reverseloop => Link × Link
  | .fst => Ptr
  | .mkcons => Cell
  | .openNil => Unit
  | .append => Link × Link
  | .appendloop | .setsnd => Ptr × Link
  | .snd | .openCons | .closeCons => Ptr
  | .closeNil => Unit

/-- Return sorts of the linked-list signature. -/
abbrev result : Name → Type
  | .append | .snd | .copy | .reverse | .reverseloop => Link
  | .fst | .length => Int
  | .mkcons => Ptr
  | _ => Unit

/-- Contracts of Figs. 16–18 and v3 test/LinkedList.v:449–533. -/
abbrev spec : ∀ f, Contract Chunk (arg f) (result f)
  | .length => {
      scope := Link × List Int
      pattern := .app Prod.fst .var
      req := []
      pre := [.app (fun i => .list i.1 i.2) .var]
      witness := Unit
      ens := [.pred (fun o : (Link × List Int) × Int × Unit => o.2.1 = o.1.2.length) .var]
      post := [.app (fun o => .list o.1.1 o.1.2) .var] }
  | .copy => {
      scope := Link × List Int
      pattern := .app Prod.fst .var
      req := []
      pre := [.app (fun i => .list i.1 i.2) .var]
      witness := Unit
      ens := []
      post := [.app (fun o => .list o.1.1 o.1.2) .var,
        .app (fun o => .list o.2.1 o.1.2) .var] }
  | .reverse => {
      scope := Link × List Int
      pattern := .app Prod.fst .var
      req := []
      pre := [.app (fun i => .list i.1 i.2) .var]
      witness := List Int
      ens := [.pred (fun o : (Link × List Int) × Link × List Int =>
        o.2.2 = o.1.2.reverse) .var]
      post := [.app (fun o => .list o.2.1 o.2.2) .var] }
  | .reverseloop => {
      scope := (Link × Link) × List Int × List Int
      pattern := .app Prod.fst .var
      req := []
      pre := [.app (fun i => .list i.1.1 i.2.1) .var, .app (fun i => .list i.1.2 i.2.2) .var]
      witness := List Int
      ens := [.pred (fun o : ((Link × Link) × List Int × List Int) × Link × List Int =>
        o.2.2 = o.1.2.1.reverse ++ o.1.2.2) .var]
      post := [.app (fun o => .list o.2.1 o.2.2) .var] }
  | .fst => {
      scope := Ptr × Int × Link
      pattern := .app Prod.fst .var
      req := []
      pre := [.app (fun i => .pair i.1 i.2.1 i.2.2) .var]
      witness := Unit
      ens := [.pred (fun o : (Ptr × Int × Link) × Int × Unit => o.2.1 = o.1.2.1) .var]
      post := [.app (fun o => .pair o.1.1 o.1.2.1 o.1.2.2) .var] }
  | .mkcons => {
      scope := Cell
      pattern := .var
      req := []
      pre := []
      witness := Unit
      ens := []
      post := [.app (fun o => .pair o.2.1 o.1.1 o.1.2) .var] }
  | .openNil => {
      scope := Unit
      pattern := .var
      req := []
      pre := []
      witness := Unit
      ens := []
      post := [.lit (.list (.inr ()) [])] }
  | .append => {
      scope := (Link × Link) × List Int × List Int
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .list i.1.1 i.2.1) .var, .app (fun i => .list i.1.2 i.2.2) .var]
      witness := Unit
      ens := []
      post := [.app (fun o => .list o.2.1 (o.1.2.1 ++ o.1.2.2)) .var] }
  | .appendloop => {
      scope := (Ptr × Link) × List Int × List Int
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .list (.inl i.1.1) i.2.1) .var,
        .app (fun i => .list i.1.2 i.2.2) .var]
      witness := Unit
      ens := []
      post := [.app (fun o => .list (.inl o.1.1.1) (o.1.2.1 ++ o.1.2.2)) .var] }
  | .snd => {
      scope := Ptr × Int × Link
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .pair i.1 i.2.1 i.2.2) .var]
      witness := Unit
      ens := [.pred (fun o : (Ptr × Int × Link) × Link × Unit => o.2.1 = o.1.2.2) .var]
      post := [.app (fun o => .pair o.1.1 o.1.2.1 o.1.2.2) .var] }
  | .setsnd => {
      scope := (Ptr × Link) × Int × Link
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .pair i.1.1 i.2.1 i.2.2) .var]
      witness := Unit
      ens := []
      post := [.app (fun o => .pair o.1.1.1 o.1.2.1 o.1.1.2) .var] }
  | .openCons => {
      scope := Ptr × List Int
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .list (.inl i.1) i.2) .var]
      witness := Int × List Int × Link
      ens := [.pred (fun o : (Ptr × List Int) × Unit × Int × List Int × Link =>
        o.1.2 = o.2.2.1 :: o.2.2.2.1) .var]
      post := [.app (fun o => .pair o.1.1 o.2.2.1 o.2.2.2.2) .var,
        .app (fun o => .list o.2.2.2.2 o.2.2.2.1) .var] }
  | .closeCons => {
      scope := Ptr × Int × List Int × Link
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .pair i.1 i.2.1 i.2.2.2) .var,
        .app (fun i => .list i.2.2.2 i.2.2.1) .var]
      witness := Unit
      ens := []
      post := [.app (fun o => .list (.inl o.1.1) (o.1.2.1 :: o.1.2.2.1)) .var] }
  | .closeNil => {
      scope := Unit × List Int
      pattern := .app (fun i => i.1) .var
      req := []
      pre := [.app (fun i => .list (.inr i.1) i.2) .var]
      witness := Unit
      ens := [.pred (fun o : (Unit × List Int) × Unit × Unit => o.1.2 = []) .var]
      post := [] }

/-- The typed list signature with pair and list chunks. -/
abbrev lang : Language := ⟨Name, Chunk, arg, result, spec⟩

/-- Call a named function with an argument computed from the store. -/
abbrev callF {G : Type} (f : Name) (x : G → arg f) : Exp lang G (result f) :=
  .call (L := lang) f (.app x .var)

/-- Fig. 18 `appendloop`, after the first ghost statement. -/
abbrev loopRest : Exp lang ((Ptr × Link) × Unit) Unit :=
  .letE (callF .snd (fun s => s.1.1))
    (.letE
      (.split (.app (fun s => s.2) .var)
        (callF .appendloop (fun s => (s.2, s.1.1.1.2)))
        (.letE (callF .closeNil (fun s => s.2)) (callF .setsnd (fun s => s.1.1.1.1))))
      (callF .closeCons (fun s => s.1.1.1.1)))

/-- The complete recursive helper, opening the input cell before reading it. -/
abbrev loopBody : Exp lang (Ptr × Link) Unit :=
  .letE (callF .openCons (fun s => s.1)) loopRest

/-- The paper's failing variant: `lemma open_cons p` omitted. -/
abbrev brokenBody : Exp lang (Ptr × Link) Unit := .letE (.ret (.lit ())) loopRest

/-- Fig. 18 `append`. -/
abbrev appendBody : Exp lang (Link × Link) Link :=
  .split (.app (fun s => s.1) .var)
    (.letE (callF .appendloop (fun s => (s.2, s.1.2))) (.ret (.app (fun s => s.1.1.1) .var)))
    (.letE (callF .closeNil (fun s => s.2)) (.ret (.app (fun s => s.1.1.2) .var)))

theorem loop_vc : vc (spec .appendloop) loopBody := by
  rintro ⟨⟨p, q⟩, xs, ys⟩ _
  refine ⟨(p, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
  rintro ⟨⟩ ⟨y, t, n⟩ h
  have h : xs = y :: t := (holds_one _ _).mp h
  subst h
  refine ⟨(p, y, n), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
  rintro r ⟨⟩ h
  have h : r = n := (holds_one _ _).mp h
  subst h
  constructor
  · rintro m hm
    have hm : r = .inl m := hm
    subst hm
    refine ⟨((m, q), t, ys), rfl, holds_nil _, [.pair p y (.inl m)], _, _, rfl, rfl,
      [.pair p y (.inl m)], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(p, y, t ++ ys, .inl m), rfl, holds_nil _, [.list (.inl m) (t ++ ys)], _, _,
      rfl, rfl, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), holds_nil _, [], _, _, rfl, rfl, trivial⟩
  · rintro z hz
    have hz : r = .inr z := hz
    subst hz
    refine ⟨(z, t), rfl, holds_nil _, [.pair p y (.inr z)], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ h
    have h : t = [] := (holds_one _ _).mp h
    subst h
    refine ⟨((p, q), y, .inr z), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    refine ⟨(p, y, ys, q), rfl, holds_nil _, [], _, _, rfl, rfl, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), holds_nil _, [], _, _, rfl, rfl, trivial⟩

theorem append_vc : vc (spec .append) appendBody := by
  rintro ⟨⟨p, q⟩, xs, ys⟩ _
  constructor
  · rintro m hm
    have hm : p = .inl m := hm
    subst hm
    refine ⟨((m, q), xs, ys), rfl, holds_nil _, [], _, _, rfl, rfl, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ _
    exact ⟨(), holds_nil _, [], _, _, rfl, rfl, trivial⟩
  · rintro z hz
    have hz : p = .inr z := hz
    subst hz
    refine ⟨(z, xs), rfl, holds_nil _, [], _, _, rfl, rfl, ?_⟩
    rintro ⟨⟩ ⟨⟩ h
    have h : xs = [] := (holds_one _ _).mp h
    subst h
    exact ⟨(), holds_nil _, [], _, _, rfl, rfl, trivial⟩

/-- Both generated symbolic conditions of Fig. 18 hold. -/
theorem loop_symbolic : (VC Pointwise.defer (spec .appendloop) loopBody).sat () :=
  Deferred.defer_valid _ _ loop_vc

theorem append_symbolic : (VC Pointwise.defer (spec .append) appendBody).sat () :=
  Deferred.defer_valid _ _ append_vc

/-- Omitting `open_cons` falsifies the whole generated condition, for every solver
meeting the artifact-shaped contract. -/
theorem broken_symbolic {solve : Solver} (ok : Artifact.Spec solve) :
    ¬ (VC solve (spec .appendloop) brokenBody).sat () := by
  intro sat
  obtain ⟨⟨p, x, n⟩, hp, _, hc⟩ :=
    Artifact.vc_sound ok _ _ sat ((0, .inr ()), [1], []) (holds_nil _)
  have hp : 0 = p := hp
  subst hp
  exact missing_open_cons 0 (.inr ()) [1] [] _ ⟨x, n, hc⟩

/-- The v3 contract (test/LinkedList.v:425–434) names the output list separately.
At any heap the same chunk must be consumed, with the same leftover resources. -/
theorem append_output (p q z : Link) (xs ys : List Int) (s : Link × Link) (h : List Chunk) :
    ensures (spec .append) ((p, q), xs, ys) z s h ↔
      ∃ zs, xs ++ ys = zs ∧ consume [.list z zs] h (fun _ => True) := by
  constructor
  · rintro ⟨_, _, hit⟩
    exact ⟨_, rfl, hit⟩
  · rintro ⟨_, rfl, hit⟩
    exact ⟨(), holds_nil _, hit⟩

/-- The helper additionally states that its result is unit (v3 lines 436–446). -/
theorem helper_output (p : Ptr) (q : Link) (xs ys : List Int) (v : Unit)
    (s : Ptr × Link) (h : List Chunk) :
    ensures (spec .appendloop) ((p, q), xs, ys) v s h ↔
      v = () ∧ ∃ zs, xs ++ ys = zs ∧ consume [.list (.inl p) zs] h (fun _ => True) := by
  constructor
  · rintro ⟨_, _, hit⟩
    exact ⟨rfl, _, rfl, hit⟩
  · rintro ⟨_, _, rfl, hit⟩
    exact ⟨(), holds_nil _, hit⟩

/-- The bottom branch of open_cons in §6.2 and v3 lines 535–546. -/
theorem open_nil_impossible (p : Ptr) (z : (spec .openCons).witness) :
    ¬ Holds ((p, []), (), z) (spec .openCons).ens := by
  intro h
  have bad : ([] : List Int) = z.1 :: z.2.1 := (holds_one _ _).mp h
  cases bad

end Papers.katamaran.AppendVC
