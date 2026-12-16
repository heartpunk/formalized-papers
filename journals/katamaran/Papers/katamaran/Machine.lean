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

public import Papers.katamaran.Symbolic

public section

namespace Papers.katamaran

/-!
§6.1 gives the shape of the operational semantics and the statement of adequacy.
Here are explicit small steps for the printed core with registers and memory
passed to foreign functions. Ghost heap chunks do not occur in this machine.
-/

variable {L : Language} {R M G A B D U V : Type}

/-- A possibly nondeterministic external operation. -/
abbrev ForeignOp (L : Language) (R M : Type) :=
  ∀ f, L.arg f → R × M → L.result f → R × M → Prop

/-- The interpretation relation between machine states and abstract chunks. -/
abbrev Ownership (L : Language) (R M : Type) := R × M → List L.chunk → Prop

/-- A function has a body or it is foreign. Foreign operations may change global
registers and memory nondeterministically. Ghost operations can use identity steps. -/
@[expose] def Program (L : Language) (R M : Type) :=
  (∀ f, Option (Exp L (L.arg f) (L.result f))) × ForeignOp L R M

/-- Lookup of a function's body. -/
@[expose] def Program.body (P : Program L R M) :
    ∀ f, Option (Exp L (L.arg f) (L.result f)) := P.1

/-- The transition relation on calls without bodies. -/
@[expose] def Program.foreign (P : Program L R M) : ForeignOp L R M := P.2

/-- Evaluation contexts, indexed by final and current store and result types. -/
inductive Stack (L : Language) (U V : Type) : Type → Type → Type 1 where
  | halt : Stack L U V U V
  | bind {G A B : Type} (b : Exp L (G × A) B) (k : Stack L U V G B) : Stack L U V G A
  | drop {G A B : Type} (k : Stack L U V G B) : Stack L U V (G × A) B
  | restore {G A B : Type} (s : G) (k : Stack L U V G B) : Stack L U V A B

/-- A machine evaluates a typed expression or delivers a value to its caller. -/
inductive State (L : Language) (R M U V : Type) : Type 1 where
  | run {G A : Type} (e : Exp L G A) (s : G) (g : R × M) (k : Stack L U V G A)
  | done {G A : Type} (v : A) (s : G) (g : R × M) (k : Stack L U V G A)

/-- A single transition. Internal calls unfold the actual body without consulting
a contract. A return restores the caller's local variables and keeps global effects. -/
inductive Step (P : Program L R M) {U V : Type} :
    State L R M U V → State L R M U V → Prop where
  | ret {G A : Type} (x : Term G A) (s : G) (g : R × M) (k : Stack L U V G A) :
      Step P (.run (.ret x) s g k) (.done (x.eval s) s g k)
  | set {G A : Type} (f : G × A → G) (x : Term G A) (s : G) (g : R × M)
      (k : Stack L U V G Unit) :
      Step P (.run (.set f x) s g k) (.done () (f (s, x.eval s)) g k)
  | letE {G A B : Type} (e : Exp L G A) (b : Exp L (G × A) B)
      (s : G) (g : R × M) (k : Stack L U V G B) :
      Step P (.run (.letE e b) s g k) (.run e s g (.bind b k))
  | yes {G A : Type} (b : Term G Bool) (t f : Exp L G A)
      (s : G) (g : R × M) (k : Stack L U V G A) (h : b.eval s = true) :
      Step P (.run (.ite b t f) s g k) (.run t s g k)
  | no {G A : Type} (b : Term G Bool) (t f : Exp L G A)
      (s : G) (g : R × M) (k : Stack L U V G A) (h : b.eval s = false) :
      Step P (.run (.ite b t f) s g k) (.run f s g k)
  | left {G A B D : Type} (x : Term G (A ⊕ B)) (l : Exp L (G × A) D)
      (r : Exp L (G × B) D) (s : G) (g : R × M) (k : Stack L U V G D)
      (a : A) (h : x.eval s = .inl a) :
      Step P (.run (.split x l r) s g k) (.run l (s, a) g (.drop k))
  | right {G A B D : Type} (x : Term G (A ⊕ B)) (l : Exp L (G × A) D)
      (r : Exp L (G × B) D) (s : G) (g : R × M) (k : Stack L U V G D)
      (b : B) (h : x.eval s = .inr b) :
      Step P (.run (.split x l r) s g k) (.run r (s, b) g (.drop k))
  | call {G : Type} (f : L.name) (x : Term G (L.arg f))
      (s : G) (g : R × M) (k : Stack L U V G (L.result f))
      (e : Exp L (L.arg f) (L.result f)) (h : P.body f = some e) :
      Step P (.run (.call f x) s g k) (.run e (x.eval s) g (.restore s k))
  | foreign {G : Type} (f : L.name) (x : Term G (L.arg f))
      (s : G) (g g' : R × M) (k : Stack L U V G (L.result f))
      (v : L.result f) (ext : P.body f = none) (h : P.foreign f (x.eval s) g v g') :
      Step P (.run (.call f x) s g k) (.done v s g' k)
  | bind {G A B : Type} (b : Exp L (G × A) B) (s : G) (g : R × M)
      (k : Stack L U V G B) (v : A) :
      Step P (.done v s g (.bind b k)) (.run b (s, v) g (.drop k))
  | drop {G A B : Type} (s : G × A) (g : R × M) (k : Stack L U V G B) (v : B) :
      Step P (.done v s g (.drop k)) (.done v s.1 g k)
  | restore {G A B : Type} (s : A) (g : R × M) (t : G) (k : Stack L U V G B) (v : B) :
      Step P (.done v s g (.restore t k)) (.done v t g k)

/-- Finite small-step runs, indexed by their length. -/
inductive Steps (P : Program L R M) {U V : Type} :
    Nat → State L R M U V → State L R M U V → Prop where
  | refl (x : State L R M U V) : Steps P 0 x x
  | more {n : Nat} {x y z : State L R M U V}
      (first : Step P x y) (rest : Steps P n y z) : Steps P (n + 1) x z

/-- Interpretation of a finite separating conjunction, invariant under exchange
and permitting the discard of unused chunks at the final true continuation. -/
@[expose] def Model (L : Language) (R M : Type) :=
  {owns : Ownership L R M //
    (∀ g, owns g []) ∧
    (∀ {g h r}, List.Perm h r → owns g h → owns g r) ∧
    (∀ {g} (h excess r), owns g ((h ++ excess) ++ r) → owns g (h ++ r))}

/-- The model's ownership relation. -/
@[expose] def Model.owns (I : Model L R M) : Ownership L R M := I.val

/-- An empty footprint requires no resources. -/
theorem Model.empty (I : Model L R M) (g : R × M) : I.owns g [] := I.property.1 g

/-- Exchange conjuncts without losing ownership. -/
theorem Model.exchange (I : Model L R M) {g h r} (p : List.Perm h r) :
    I.owns g h → I.owns g r := I.property.2.1 p

/-- Discard the final unused resources. -/
theorem Model.discard (I : Model L R M) {g} (h excess r : List L.chunk) :
    I.owns g ((h ++ excess) ++ r) → I.owns g (h ++ r) := I.property.2.2 h excess r

variable {P : Program L R M}

/-- User obligations on external operations only, including frame preservation. -/
@[expose] def ForeignValid (P : Program L R M) (I : Model L R M) : Prop :=
  ∀ f, P.body f = none →
    ∀ i r g v g', Holds i (L.spec f).req → I.owns g ((L.spec f).input i ++ r) →
      P.foreign f ((L.spec f).pattern.eval i) g v g' →
        ∃ z, Holds (i, v, z) (L.spec f).ens ∧
          I.owns g' ((L.spec f).output i v z ++ r)

/-- Every body must be verified. This includes recursive and mutually recursive
functions, regardless of which functions are reachable from the initial call. -/
@[expose] def Verified (P : Program L R M) (solve : Solver) : Prop :=
  ∀ f e, P.body f = some e → (VC solve (L.spec f) e).sat ()

/-- An intermediate return to the current continuation, with the frame intact and
strictly fewer steps left to the same terminal configuration. -/
@[expose] def Returned (P : Program L R M) (I : Model L R M)
    (n : Nat) (k : Stack L U V G A) (q : Cont L.chunk G A)
    (frame : List L.chunk) (terminal : State L R M U V) : Prop :=
  ∃ v t h g m, m < n ∧ q v t h ∧ I.owns g (h ++ frame) ∧
    Steps P m (.done v t g k) terminal



/-- Inversion principle for dependent configurations. Matching the source first
avoids having to infer equality of function names from equality of return types. -/
@[expose] def Next (P : Program L R M) (x y : State L R M U V) : Prop :=
  match x with
  | .run (.ret t) s g k => y = .done (t.eval s) s g k
  | .run (.set f t) s g k => y = .done () (f (s, t.eval s)) g k
  | .run (.letE e b) s g k => y = .run e s g (.bind b k)
  | .run (.ite b t f) s g k =>
      (b.eval s = true ∧ y = .run t s g k) ∨ (b.eval s = false ∧ y = .run f s g k)
  | .run (.split x l r) s g k =>
      (∃ a, x.eval s = .inl a ∧ y = .run l (s, a) g (.drop k)) ∨
      (∃ b, x.eval s = .inr b ∧ y = .run r (s, b) g (.drop k))
  | .run (.call f t) s g k =>
      (∃ e, P.body f = some e ∧ y = .run e (t.eval s) g (.restore s k)) ∨
      (∃ v g', P.body f = none ∧ P.foreign f (t.eval s) g v g' ∧ y = .done v s g' k)
  | .done _ _ _ .halt => False
  | .done v s g (.bind b k) => y = .run b (s, v) g (.drop k)
  | .done v s g (.drop k) => y = .done v s.1 g k
  | .done v _ g (.restore t k) => y = .done v t g k

/-- Every constructor of Step has the advertised successor. -/
theorem Step.next {x y : State L R M U V} (h : Step P x y) : Next P x y := by
  cases h with
  | ret | set | letE | bind | drop | restore => rfl
  | yes _ _ _ _ _ _ hb => exact .inl ⟨hb, rfl⟩
  | no _ _ _ _ _ _ hb => exact .inr ⟨hb, rfl⟩
  | left _ _ _ _ _ _ a hb => exact .inl ⟨a, hb, rfl⟩
  | right _ _ _ _ _ _ b hb => exact .inr ⟨b, hb, rfl⟩
  | call _ _ _ _ _ e hb => exact .inl ⟨e, hb, rfl⟩
  | foreign _ _ _ _ _ _ v hf hv => exact .inr ⟨v, _, hf, hv, rfl⟩

/-- All valid internal triples follow from symbolic verification. -/
theorem verified_body {solve : Solver} (ok : Pointwise.Spec solve)
    (all : Verified P solve) (f : L.name) (e : Exp L (L.arg f) (L.result f))
    (body : P.body f = some e) (i : (L.spec f).scope) :
    Triple L (Holds i (L.spec f).req) e ((L.spec f).pattern.eval i)
      ((L.spec f).input i) (ensures (L.spec f) i) :=
  vc_sound _ _ (symbolic_sound ok _ _ (all f e body)) i

/-- Partial correctness of derivable triples. The induction on trace length
discharges calls to arbitrary functions, including recursive calls. -/
theorem triple_steps {solve : Solver} (ok : Pointwise.Spec solve)
    (all : Verified P solve) {I : Model L R M} (ext : ForeignValid P I)
    (vout : V) (tout : U) (gout : R × M)
    {n : Nat} {p : Prop} {e : Exp L G A} {s : G} {h : List L.chunk}
    {q : Cont L.chunk G A} (tr : Triple L p e s h q)
    {g : R × M} {frame : List L.chunk} {k : Stack L U V G A}
    (pre : p) (own : I.owns g (h ++ frame))
    (steps : Steps P n (.run e s g k) (.done vout tout gout .halt)) :
    Returned P I n k q frame (.done vout tout gout .halt) := by
  induction n using Nat.strongRecOn generalizing G A p e s h q g frame k with
  | ind n ih =>
    induction tr with
    | ret hp =>
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        subst_vars
        exact ⟨_, _, _, _, _, Nat.lt_succ_self _, hp pre, own, tail⟩
    | set hp =>
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        subst_vars
        exact ⟨_, _, _, _, _, Nat.lt_succ_self _, hp pre, own, tail⟩
    | consequence hpre hpost _ itr =>
      obtain ⟨v, t, r, g', m, hm, hq, ho, ht⟩ := itr (hpre pre) own steps
      exact ⟨v, t, r, g', m, hm, hpost _ _ _ hq, ho, ht⟩
    | existsPre _ itr =>
      obtain ⟨b, hb⟩ := pre
      exact itr b hb own steps
    | ite it iff' _ _ =>
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        rcases hn with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
        · obtain ⟨v, t, r, g', m, hm, rest⟩ := ih _ (Nat.lt_succ_self _) it ⟨pre, hb⟩ own tail
          exact ⟨v, t, r, g', m, Nat.lt_succ_of_lt hm, rest⟩
        · obtain ⟨v, t, r, g', m, hm, rest⟩ :=
            ih _ (Nat.lt_succ_self _) iff' ⟨pre, hb⟩ own tail
          exact ⟨v, t, r, g', m, Nat.lt_succ_of_lt hm, rest⟩
    | split il ir _ _ =>
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        rcases hn with ⟨a, hb, rfl⟩ | ⟨b, hb, rfl⟩
        · obtain ⟨v, t, r, g', m, hm, hq, ho, ht⟩ :=
            ih _ (Nat.lt_succ_self _) (il a) ⟨pre, hb⟩ own tail
          cases ht with
          | more pop remaining =>
            have hn := pop.next
            simp only [Next] at hn
            subst_vars
            exact ⟨v, t.1, r, g', _, by omega, hq, ho, remaining⟩
        · obtain ⟨v, t, r, g', m, hm, hq, ho, ht⟩ :=
            ih _ (Nat.lt_succ_self _) (ir b) ⟨pre, hb⟩ own tail
          cases ht with
          | more pop remaining =>
            have hn := pop.next
            simp only [Next] at hn
            subst_vars
            exact ⟨v, t.1, r, g', _, by omega, hq, ho, remaining⟩
    | letE first second _ _ =>
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        subst_vars
        obtain ⟨a, s', h', g', m, hm, hq, ho, ht⟩ :=
          ih _ (Nat.lt_succ_self _) first pre own tail
        cases ht with
        | more bind rest =>
          have hn := bind.next
          simp only [Next] at hn
          subst_vars
          obtain ⟨v, t, r, g'', m', hm', hq', ho', ht'⟩ :=
            ih _ (by omega) (second a s' h') hq ho rest
          cases ht' with
          | more pop remaining =>
            have hn := pop.next
            simp only [Next] at hn
            subst_vars
            exact ⟨v, t.1, r, g'', _, by omega, hq', ho', remaining⟩
    | @call G p f x s h q i r args req perm post =>
      have initial := I.exchange ((perm pre).append_right frame) own
      unfold produce at initial
      rw [List.append_assoc] at initial
      cases steps with
      | more st tail =>
        have hn := st.next
        simp only [Next] at hn
        rcases hn.symm with ⟨v, g2, hf, hv, rfl⟩ | ⟨body, hb, rfl⟩
        · rw [args pre] at hv
          obtain ⟨z, hz, hown⟩ := ext f hf _ _ _ _ _ (req pre) initial hv
          rw [← List.append_assoc] at hown
          exact ⟨v, s, _, _, _, Nat.lt_succ_self _, post v z hz, hown, tail⟩
        · rw [args pre] at tail
          obtain ⟨v, t, cells, g', m, hm, ⟨z, hz, hc⟩, hown, ht⟩ :=
            ih _ (Nat.lt_succ_self _) (verified_body ok all f body hb i) (req pre) initial tail
          obtain ⟨excess, hperm, _⟩ := consume_frame hc
          have hr := I.discard _ _ _ (I.exchange (hperm.append_right _) hown)
          rw [← List.append_assoc] at hr
          cases ht with
          | more ret remaining =>
            have hn := ret.next
            simp only [Next] at hn
            subst_vars
            exact ⟨v, s, _, g', _, by omega, post v z hz, hr, remaining⟩


/-- A terminal configuration has no successor, so it cannot change its result. -/
theorem terminal_result {n : Nat} {x y : V} {s t : U} {g g' : R × M}
    (h : Steps P n (.done x s g .halt) (.done y t g' .halt)) : x = y := by
  cases h with
  | refl => rfl
  | more st _ => exact False.elim st.next

/-- A pure contract contributes no required or ensured spatial predicate. -/
@[expose] def PureSpec {C : Type} (c : Contract C A B) : Prop :=
  c.pre = [] ∧ c.post = []

/-- Lemma 6.1. On any finite reduction to a value, a pure contract's postcondition
holds. The optional witness is an existential inside the pure postcondition.
No termination, determinism or validity of internal contracts is assumed. -/
theorem adequacy_pure {solve : Solver} (ok : Pointwise.Spec solve)
    (all : Verified P solve) {I : Model L R M} (ext : ForeignValid P I)
    (f : L.name) (pure : PureSpec (L.spec f)) (i : (L.spec f).scope)
    (s t : G) (γ γ' : R) (μ μ' : M) (v : L.result f)
    (pre : Holds i (L.spec f).req)
    (run : ∃ n, Steps P n
      (.run (.call f (.lit ((L.spec f).pattern.eval i))) s (γ, μ) .halt)
      (.done v t (γ', μ') .halt)) :
    ∃ z, Holds (i, v, z) (L.spec f).ens := by
  obtain ⟨n, steps⟩ := run
  let q : Cont L.chunk G (L.result f) :=
    fun y _ _ => ∃ z, Holds (i, y, z) (L.spec f).ens
  have tr : Triple L (Holds i (L.spec f).req) (.call f (.lit ((L.spec f).pattern.eval i)))
      s [] q := by
    refine Triple.call i [] (fun _ => rfl) id ?_ ?_
    · intro _
      simp [produce, Contract.input, pure.1]
    · exact fun _ z hz => ⟨z, hz⟩
  obtain ⟨y, _, _, _, _, _, hq, _, tail⟩ :=
    triple_steps ok all ext _ _ _ tr (frame := []) pre (I.empty _) steps
  exact terminal_result tail ▸ hq


/-- Lemma 6.1 for a closed program needs no external proofs. The trivial model
discharges every resource obligation because no primitive can use those resources. -/
theorem adequacy_closed {solve : Solver} (ok : Pointwise.Spec solve)
    (all : Verified P solve) (closed : ∀ f, ∃ e, P.body f = some e)
    (f : L.name) (pure : PureSpec (L.spec f)) (i : (L.spec f).scope)
    (s t : G) (γ γ' : R) (μ μ' : M) (v : L.result f)
    (pre : Holds i (L.spec f).req)
    (run : ∃ n, Steps P n
      (.run (.call f (.lit ((L.spec f).pattern.eval i))) s (γ, μ) .halt)
      (.done v t (γ', μ') .halt)) :
    ∃ z, Holds (i, v, z) (L.spec f).ens := by
  let trivialModel : Model L R M :=
    ⟨fun _ _ => True, fun _ => trivial, fun _ => id, fun _ _ _ => id⟩
  have ext : ForeignValid P trivialModel := by
    intro g missing
    obtain ⟨e, someBody⟩ := closed g
    rw [someBody] at missing
    contradiction
  exact adequacy_pure ok all ext f pure i s t γ γ' μ μ' v pre run

end Papers.katamaran
