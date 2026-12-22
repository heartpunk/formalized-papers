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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2611_28916.EquationQuery
public import Papers.arxiv_2611_28916.FrontLookup

public section

namespace Papers.arxiv_2611_28916.Limits

/- Adapted from @jtheory’s PR #14 tests (Claude Opus 5.5, issuecomment-7823835682).
The raw allocator removes shadowed bindings to match Check.State.distinct. -/
/-! ### 1. Return coverage and views are functions of the original valuation -/

section
open Enc Check
variable {D : Decl} {H M P : Type}

/-- Two models of one retained path with the same valuation and different return
values refute `ReturnCoverage`, whatever the solver, view or `returns`. -/
theorem no_coverage {returns : Returns M}
    {e : Front.Engine Env (List (String × V) × M)}
    {g : Front.Guard Env (List (String × V) × M)}
    {f : Front.Spec Env (List (String × V) × M)}
    {cmd : Front.Cmd Env (List (String × V) × M)}
    {ret : Front.Return (List (String × V) × M) V} {k flag u θ b b'}
    (run : Front.Exec e cmd (Front.start e.resources f) k flag u)
    (h : u θ b) (h' : u θ b') (ne : ret b ≠ ret b') :
    ¬ ReturnCoverage D returns e g f cmd ret := by
  intro cover
  obtain ⟨x, _, repr⟩ := cover k flag u run (g.sound h)
  exact ne ((repr θ b h).trans (repr θ b' h').symm)

theorem storeAt_unique {t : List (String × Option V)} {s s' : List (String × V)}
    (h : StoreAt D t s) (h' : StoreAt D t s') : s = s' := by
  induction h generalizing s' with
  | empty => cases h'; rfl
  | add _ _ ih => cases h' with | add h' _ => rw [ih h']

/-- A path that a view can present has one store per valuation. -/
theorem view_store {m : Memory H M} {own : MemoryRel P M} {join : Front.Join M}
    {view : View M H P} (cover : Covers D m own join view) {p s θ b b'}
    (hv : view p = some s) (h : p θ b) (h' : p θ b') : b.1 = b'.1 :=
  storeAt_unique (cover p s hv θ b h).2.2.2.1 (cover p s hv θ b' h').2.2.2.1

/-- The program `r := new(1) returning r`, on the solver-side linear heap. -/
@[expose] def newCell : Front.Primitive (List (String × V) × Heap) where
  step s k t := k = .ok ∧ ∃ p, p ∉ s.2.map Prod.fst ∧
    t = (("r", .nat p) :: s.1.filter (fun kv => kv.1 != "r"),
      (p, .null) :: s.2)
  hidden _ := False
  real := by rintro _ _ _ ⟨rfl, _⟩; decide
  progress s := by
    have fresh : ∀ l : List Nat, ∃ p, ∀ i ∈ l, i < p := by
      intro l
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a l ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨max p (a+1), fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := hp i hi; omega
    obtain ⟨p, hp⟩ := fresh (s.2.map Prod.fst)
    exact ⟨.ok, _, rfl, p, fun hm => Nat.lt_irrefl _ (hp p hm), rfl⟩

/-- Return the updated local r. -/
@[expose] def newSig : Signature Heap := ⟨[], ["r"], fun s => s.lookup "r"⟩

/-- `{emp} f() {ret ↦ null}` -/
@[expose] def newContract : Contract Heap :=
  ⟨[], fun _ μ => μ = [], fun k _ b => k = .ok ∧ ∃ p, b.1 = .nat p ∧ b.2 = [(p, .null)]⟩

/-- The contract is true of the program in the package's own A.1 sense. -/
theorem new_valid (γ : Front.Impl Env (List (String × V) × Heap))
    (sig : String → Option (Signature Heap))
    (hs : sig "f" = some newSig) (hc : γ "f" = some (.prim newCell)) :
    External γ sig "f" newContract true := by
  refine ⟨newSig, .prim newCell, hs, hc, List.nodup_nil, rfl,
    (successSpec "f" newSig newContract).post, ?_⟩
  simp only [ite_true]
  constructor
  · rintro θ ⟨s, μ⟩ k t ⟨hμ, _⟩ run
    cases run with
    | prim r =>
      obtain ⟨rfl, p, _, rfl⟩ := r
      change μ = [] at hμ
      subst hμ
      exact ⟨by decide, rfl, .nat p, by simp [newSig], rfl, p, rfl, rfl⟩
  · rintro k _ θ v μ ⟨s, ⟨rfl, w, hw, post⟩, eq⟩
    cases Option.some.inj (hw.symm.trans eq)
    exact post

/-- Yet the return premise of `verify_with_equations`, `verify_external` and
`Source.verify` is false for it, for every engine, guard and `returns`. -/
theorem new_no_coverage (returns : Returns Heap)
    (e : Front.Engine Env (List (String × V) × Heap))
    (g : Front.Guard Env (List (String × V) × Heap)) :
    ¬ ReturnCoverage D returns e g (successSpec "f" newSig newContract)
      (.prim newCell) (fun s => newSig.ret s.1) := by
  let s : List (String × V) × Heap := ([("r", .null)], [])
  have start : Front.start e.resources (successSpec "f" newSig newContract)
      (fun _ => none) s := Front.initial.mpr ⟨rfl, [], rfl, rfl⟩
  have mem : ∀ p, Front.image newCell (Front.start e.resources
      (successSpec "f" newSig newContract)) .ok (fun _ => none)
      (("r", .nat p) :: s.1.filter (fun kv => kv.1 != "r"),
      (p, .null) :: s.2) :=
    fun p => ⟨s, start, id, rfl, p, by simp [s], rfl⟩
  exact no_coverage (.prim (by decide)) (mem 0) (mem 1) (by simp [newSig])

/-- The same path has no presentation under any covering view, so the solver
guard keeps it without a query and no entailment query can be made. -/
theorem new_no_view {m : Memory H Heap} {own : MemoryRel P Heap} {join : Front.Join Heap}
    {view : View Heap H P} (cover : Covers D m own join view)
    (e : Front.Engine Env (List (String × V) × Heap)) :
    view (Front.image newCell (Front.start e.resources
      (successSpec "f" newSig newContract)) .ok) = none := by
  cases hv : view _ with
  | none => rfl
  | some st =>
    let s : List (String × V) × Heap := ([("r", .null)], [])
    have start : Front.start e.resources (successSpec "f" newSig newContract)
        (fun _ => none) s := Front.initial.mpr ⟨rfl, [], rfl, rfl⟩
    have eq := view_store cover hv (θ := fun _ => none)
      (b := (("r", .nat 0) :: [], (0, .null) :: s.2))
      (b' := (("r", .nat 1) :: [], (1, .null) :: s.2))
      ⟨s, start, id, rfl, 0, by simp [s], rfl⟩ ⟨s, start, id, rfl, 1, by simp [s], rfl⟩
    simp at eq

/-- Calls behave the same way. A postcondition such as `list(ret, α)` that leaves
the returned address open gives one path with several return values. -/
theorem call_no_coverage {returns : Returns M}
    {e : Front.Engine Env (List (String × V) × M)}
    {g : Front.Guard Env (List (String × V) × M)}
    {f : Front.Spec Env (List (String × V) × M)} {a : Front.Cmd Env (List (String × V) × M)}
    {c : Front.Site Env (List (String × V) × M)}
    {ret : Front.Return (List (String × V) × M) V} {p θ s q q'}
    (run : Front.Exec e a (Front.start e.resources f) .ok false p) (ready : Front.Ready e p c)
    (hp : p θ s) (h : c.spec.post .ok (c.args θ s) q) (h' : c.spec.post .ok (c.args θ s) q')
    (ne : ret (c.leave s .ok q) ≠ ret (c.leave s .ok q')) :
    ¬ ReturnCoverage D returns e g f (.seq a (.call c)) ret :=
  no_coverage (.seq run (.call ready (.inl rfl))) ⟨s, q, hp, h, rfl⟩ ⟨s, q', hp, h', rfl⟩ ne

end

/-! ### 2. Figure 2a with the contracts as printed -/

section
open Enc Front Front.Linear Front.Data
variable {D : Decl} {W : Type}

/-- Null in the typed store. -/
@[expose] def nullV : Val D := ⟨.null, .dyn .null⟩
/-- A natural value in the typed store. -/
@[expose] def natV (n : Nat) : Val D := ⟨.nat n, .dyn .nat⟩
/-- Figure 2a null test. -/
@[expose] def isNull (v : Val D) : Option (Val D) :=
  some ⟨.bool (match v.val with | .null => true | _ => false), .dyn .bool⟩
/-- Address of the second cell. -/
@[expose] def succV (v : Val D) : Option (Val D) :=
  match v.val with | .nat n => some (natV (n+1)) | _ => none

/-- The else branch of `reverse'`, up to and including `y := prepend(h, y)`. -/
@[expose] def reverseBody (prep : Spec W (State D)) (args : W → State D → W)
    (ret : Store D → Val D) (base rest : Cmd W (State D))
    (locals : List String := []) : Cmd W (State D) :=
  Linear.cond (.un isNull (.var "x")) base
    (.seq (.prim (atom (lookup "h" (.var "x"))))
      (.seq (.prim (atom (lookup "t" (.un succV (.var "x")))))
        (.seq (.call (site prep ["a", "x"] locals
          (fun s => [(s.lookup "h").getD nullV, (s.lookup "y").getD nullV]) args "y" ret))
          rest)))

/-- One node at 5, 6 and `y = null`. -/
@[expose] def oneNode (a : Val D) : State D :=
  ([("x", natV 5), ("y", nullV), ("h", nullV), ("t", nullV), ("r", nullV)],
    ((emptyMem D).set 5 (some a)).set 6 (some nullV))

theorem step_branch {S : Type} {e : Engine W S} {t : S → Bool} {a b : Cmd W S} {p : Path W S}
    {θ : W} {s : S} (safe : Safe e (.branch t a b) p) (m : p θ s) (v : Bool) (h : t s = v) :
    ∃ q, Safe e (if v then a else b) q ∧ q θ s :=
  ⟨branchPath p t v, fun _ _ _ z => safe _ _ _ (.branch v z), m, h⟩

theorem step_ok {e : Engine W (State D)} {i : State D → Result D} {b : Cmd W (State D)}
    {p : Path W (State D)} {θ : W} {s t : State D}
    (safe : Safe e (.seq (.prim (atom i)) b) p) (m : p θ s) (h : i s = .ok t) :
    ∃ q, Safe e b q ∧ q θ t :=
  ⟨_, safe.second (.prim (k := .ok) (by decide)), s, m, id,
    show (i s).Is .ok t from h ▸ ⟨rfl, rfl⟩⟩

/-- If `prepend`'s precondition means `list(x, α)` on the callee's entire heap (so null
forces the empty heap), then `reverse'` cannot be verified from any precondition
that admits the one-node input. -/
theorem fig2_not_verified {V' : Type} (e : Engine W (State D)) (g : Guard W (State D))
    (f prep : Spec W (State D)) (args : W → State D → W) (r : Store D → Val D)
    (base rest : Cmd W (State D)) (ret : Return (State D) V') (θ : W) (a : Val D)
    (pre : f.pre θ (oneNode a))
    (exact : ∀ w s, prep.pre w s → s.1.lookup "x" = some nullV → s.2 = emptyMem D) :
    ∀ locals, ¬ Verified e g f (reverseBody prep args r base rest locals) ret := by
  intro locals v
  obtain ⟨_, s1, m1⟩ := step_branch v.safe (initial.mpr pre) true rfl
  obtain ⟨_, s2, m2⟩ := step_branch s1 m1 false rfl
  obtain ⟨_, s3, m3⟩ := step_ok s2 m2 (t := put (oneNode a) "h" a) rfl
  obtain ⟨_, s4, m4⟩ := step_ok s3 m3 (t := put (put (oneNode a) "h" a) "t" nullV) rfl
  have bad := exact _ _ ((s4.first.ready m4).2.1 _ _ m4) rfl
  have := congrArg (fun m : Mem D => m.get 6) bad
  simp [site, put, oneNode, Mem.set, emptyMem] at this
end

end Papers.arxiv_2611_28916.Limits
