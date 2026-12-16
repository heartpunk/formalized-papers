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

public import Papers.katamaran.Shallow

public section

namespace Papers.katamaran

/-!
§§3.4, 4 and 5. The symbolic interpreter threads an accessibility witness into
each continuation. The refinement proof never computes with a specific solver.
-/

variable {C G A B D : Type} {L : Language} {w u : World} {solve : Solver}

/-- Heap-aware symbolic continuation, with a symbolic local store. -/
abbrev K (C G A : Type) (w : World) := Sym A w → Sym G w → Cells C w → Tree w.ctx

/-- Fig. 12 with the additional §4 heap. -/
abbrev SHeap (C G A : Type) (w : World) :=
  Box (K C G A) w → Sym G w → Cells C w → Tree w.ctx

/-- The logical relation at the type of a boxed heap continuation. -/
@[expose] def PostRel (i : Val w) (k : Box (K C G A) w) (l : Cont C G A) : Prop :=
  ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
    ∀ v s h, satisfies j (k a v s h) (l (v.eval j.val) (s.eval j.val) (realize j h))

/-- Pop after returning from a let or case branch. -/
@[expose] def popS (k : Box (K C G A) w) (a : Arrow w u) : Box (K C (G × B) A) u :=
  fun b v t => k (a.then b) v (.app Prod.fst t)

/-- Pop retains relatedness across the initial and final changes of world. -/
theorem post_pop {i : Val w} {k : Box (K C G A) w} {l : Cont C G A}
    (post : PostRel i k l) (a : Arrow w u) (j : Val u) (hj : a.pull j = i) :
    PostRel j (popS (B := B) k a) (pop l) :=
  fun b _ hj' v t h =>
    post _ _ (a.compat b hj hj') v (.app Prod.fst t) h

/-- Instantiate a list of symbolic chunks with an arbitrary tuple of terms. -/
@[expose] def instanceOf (x : Sym G w) (cs : List (Term G C)) : Cells C w :=
  cs.map (Term.sub x)

/-- Instantiation of chunks commutes with evaluation. -/
theorem realize_instance (i : Val w) (x : Sym G w) (cs : List (Term G C)) :
    realize i (instanceOf x cs) = cs.map (Term.eval (x.eval i.val)) := by
  simp [realize, instanceOf, List.map_map, Function.comp_def]

/-- Consumption of a pure and spatial assertion. -/
@[expose] def check (solve : Solver) (w : World) (x : Sym A w) (p : Path A)
    (cs : List (Term A C)) (h : Cells C w) : S (Cells C) w :=
  fun k => guard solve .angelic w (transport x p) fun a _ =>
    consumeS solve (move a (instanceOf x cs)) (move a h) fun b => k (a.then b)

/-- Consuming an assertion refines a conjunction with the shallow heap search. -/
theorem refine_check (ok : Pointwise.Spec solve) (i : Val w) (x : Sym A w)
    (p : Path A) (cs : List (Term A C)) (h : Cells C w)
    (k : Box (Post (Cells C)) w) (l : List C → Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ r, satisfies j (k a r) (l (realize j r))) :
    satisfies i (check solve w x p cs h k)
      (Holds (x.eval i.val) p ∧ consume (cs.map (Term.eval (x.eval i.val))) (realize i h) l) := by
  unfold check
  apply refine_assert ok _ _ _ (holds_transport _ _ _)
  intro u a j hj
  rw [← realize_instance i x cs, ← realize_move a j hj (instanceOf x cs),
    ← realize_move a j hj h]
  exact refine_consume ok j _ _ _ _ fun b j' hj' => post _ _ (a.compat b hj hj')

/-- Produce the postcondition of a called function for a fresh result and witness. -/
@[expose] def returnS (solve : Solver) (c : Contract C A B) (w : World)
    (x : Sym c.scope w) (r : Cells C w) (k : Box (K C G B) w) (s : Sym G w) :
    Tree w.ctx :=
  choose .demonic (B × c.witness) w fun a vz =>
    let yz := Term.pair (persist x a) vz
    guard solve .demonic _ (transport yz c.ens) fun b _ =>
      k (a.then b) (.app Prod.fst (persist vz b)) (persist s (a.then b))
        (move b (instanceOf yz c.post) ++ move (a.then b) r)

/-- The universal continuation used by the shallow call. -/
theorem refine_return (ok : Pointwise.Spec solve) (c : Contract C A B) (i : Val w)
    (x : Sym c.scope w) (r : Cells C w) (k : Box (K C G B) w) (s : Sym G w)
    (l : Cont C G B) (post : PostRel i k l) :
    satisfies i (returnS solve c w x r k s)
      (∀ v z, Holds (x.eval i.val, v, z) c.ens →
        l v (s.eval i.val) (produce (c.output (x.eval i.val) v z) (realize i r))) := by
  intro hs v z
  let j := extend i (v, z)
  let a := weaken w (B × c.witness)
  let yz := Term.pair (persist x a) (newest w (B × c.witness))
  have hy : yz.eval j.val = (x.eval i.val, v, z) := by
    change ((persist x a).eval j.val, v, z) = _
    rw [eval_persist (i := i) a j rfl]
  have eqp : Holds j.val (transport yz c.ens) ↔ Holds (x.eval i.val, v, z) c.ens := by
    rw [holds_transport, hy]
  change (∀ vz, _) at hs
  refine refine_assume ok j _ _ eqp ?_ (hs (v, z))
  intro u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  have h := post _ i' hab (.app Prod.fst (persist (newest w (B × c.witness)) b))
    (persist s (a.then b)) (move b (instanceOf yz c.post) ++ move (a.then b) r)
  have hr : ∀ xs ys : Cells C u, realize i' (xs ++ ys) = realize i' xs ++ realize i' ys :=
    fun _ _ => List.map_append
  rw [hr, realize_move _ _ hi', realize_instance, hy, realize_move _ _ hab,
    eval_persist _ _ hab, Term.eval, eval_persist _ _ hi'] at h
  exact h

/-- Symbolic counterpart of Fig. 7. All live values are transported before reuse. -/
@[expose] def invokeS (solve : Solver) (c : Contract C A B) (w : World)
    (x : Sym A w) : SHeap C G B w :=
  fun k s h =>
    choose .angelic c.scope w fun a y =>
      guard solve .angelic _ [.eq (persist x a) (Term.sub y c.pattern)] fun b _ =>
        check solve _ (persist y b) c.req c.pre (move (a.then b) h) fun d r =>
          let e := (a.then b).then d
          returnS solve c _ (persist y (b.then d)) r (fun g => k (e.then g)) (persist s e)

/-- Refinement factors the call through a particular angelic witness. -/
theorem refine_invoke (ok : Pointwise.Spec solve) (c : Contract C A B) (i : Val w)
    (x : Sym A w) (k : Box (K C G B) w) (s : Sym G w) (h : Cells C w)
    (l : Cont C G B) (post : PostRel i k l) :
    satisfies i (invokeS solve c w x k s h)
      (invoke c (x.eval i.val) l (s.eval i.val) (realize i h)) := by
  intro hs
  obtain ⟨y, hy⟩ := hs
  let a := weaken w c.scope
  let j := extend i y
  let t := newest w c.scope
  have eqp : Holds j.val [.eq (persist x a) (Term.sub t c.pattern)] ↔
      x.eval i.val = c.pattern.eval y := by
    rw [holds_one, Atom.holds, eval_persist (i := i) a j rfl, Term.eval_sub]
    rfl
  refine ⟨y, refine_assert ok j _ _ eqp ?_ hy⟩
  intro u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  have ht : (persist t b).eval i'.val = y := eval_persist b i' hi' t
  rw [← ht, ← realize_move _ _ hab h]
  apply refine_check ok
  intro v d j' hj' r
  have he := (a.then b).compat d hab hj'
  rw [ht, ← eval_persist _ _ he s,
    ← show (persist t (b.then d)).eval j'.val = y from
      eval_persist _ _ (b.compat d hi' hj') t]
  exact refine_return ok c j' _ r _ _ l fun g i'' hi'' =>
    post _ _ (Arrow.compat _ g he hi'')


/-- A summand arm introduces an arbitrary payload and then assumes a constructor
equation. In particular neither branch uses host-language scrutiny of the sum. -/
@[expose] def arm (solve : Solver) (w : World) (x : Sym D w) (inj : A → D)
    (run : ∀ u, SHeap C (G × A) B u) : SHeap C G B w :=
  fun k s h =>
    choose .demonic A w fun a y =>
      guard solve .demonic _ [.eq (persist x a) (.app inj y)] fun b _ =>
        run _ (popS k (a.then b)) (.pair (persist s (a.then b)) (persist y b))
          (move (a.then b) h)

/-- The interpreter refinement obligation, stated at every admissible world. -/
@[expose] def Sim (run : ∀ w, SHeap C G A w) (wp : WHeap C G A) : Prop :=
  ∀ {w} (i : Val w) (k : Box (K C G A) w) (l : Cont C G A), PostRel i k l →
    ∀ s h, satisfies i (run w k s h) (wp l (s.eval i.val) (realize i h))

/-- One sum arm implements a universally guarded branch. -/
theorem refine_arm (ok : Pointwise.Spec solve) (i : Val w) (x : Sym D w) (inj : A → D)
    {run : ∀ u, SHeap C (G × A) B u} {wp : WHeap C (G × A) B}
    (ih : Sim run wp) (k : Box (K C G B) w) (l : Cont C G B) (post : PostRel i k l)
    (s : Sym G w) (h : Cells C w) :
    satisfies i (arm solve w x inj run k s h)
      (∀ y, x.eval i.val = inj y → wp (pop l) (s.eval i.val, y) (realize i h)) := by
  intro hs y
  let a := weaken w A
  let j := extend i y
  have eqp : Holds j.val [.eq (persist x a) (.app inj (newest w A))] ↔
      x.eval i.val = inj y := by
    rw [holds_one, Atom.holds, eval_persist (i := i) a j rfl]
    rfl
  refine refine_assume ok j _ _ eqp ?_ (hs y)
  intro u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  have hf := ih i' _ _ (post_pop post _ _ hab)
    (.pair (persist s (a.then b)) (persist (newest w A) b)) (move (a.then b) h)
  rw [Term.eval, eval_persist _ _ hab, eval_persist _ _ hi', realize_move _ _ hab] at hf
  exact hf

/-- Symbolic counterpart of §2.5's interpreter, following §3.4. -/
@[expose] def Exec (solve : Solver) {G A : Type} :
    Exp L G A → ∀ w, SHeap L.chunk G A w
  | .ret x => fun w k s h => k (Arrow.id w) (Term.sub s x) s h
  | .set f x => fun w k s h =>
      k (Arrow.id w) (.lit ()) (.app f (.pair s (Term.sub s x))) h
  | .letE e b => fun w k s h =>
      Exec solve e w (fun a x t r => Exec solve b _ (popS k a) (.pair t x) r) s h
  | .ite b t f => fun w k s h =>
      .conj
        (guard solve .demonic w [.eq (Term.sub s b) (.lit true)] fun a _ =>
          Exec solve t _ (fun d => k (a.then d)) (persist s a) (move a h))
        (guard solve .demonic w [.eq (Term.sub s b) (.lit false)] fun a _ =>
          Exec solve f _ (fun d => k (a.then d)) (persist s a) (move a h))
  | .split x l r => fun w k s h =>
      .conj (arm solve w (Term.sub s x) Sum.inl (Exec solve l) k s h)
        (arm solve w (Term.sub s x) Sum.inr (Exec solve r) k s h)
  | .call f x => fun w k s h => invokeS solve (L.spec f) w (Term.sub s x) k s h

/-- Guard a Boolean branch, passing the substituted state to its body. -/
theorem refine_if (ok : Pointwise.Spec solve) (i : Val w) (b : Term G Bool) (v : Bool)
    {run : ∀ u, SHeap C G A u} {wp : WHeap C G A} (ih : Sim run wp)
    (k : Box (K C G A) w) (l : Cont C G A) (post : PostRel i k l)
    (s : Sym G w) (h : Cells C w) :
    satisfies i
      (guard solve .demonic w [.eq (Term.sub s b) (.lit v)] fun a _ =>
        run _ (fun d => k (a.then d)) (persist s a) (move a h))
      (b.eval (s.eval i.val) = v → wp l (s.eval i.val) (realize i h)) := by
  apply refine_assume ok
  · simp [Atom.holds, Term.eval]
  · intro u a j hj
    rw [← eval_persist _ _ hj s, ← realize_move _ _ hj h]
    exact ih j _ _ (fun d _ hd => post _ _ (a.compat d hj hd)) _ _

/-- §5 fundamental lemma at the type of expressions. -/
theorem refine_exec (ok : Pointwise.Spec solve) (e : Exp L G A) :
    Sim (Exec solve e) (exec e) := by
  induction e with
  | ret x =>
    intro w i k l post s h
    have hx := post (Arrow.id w) i rfl (Term.sub s x) s h
    rw [Term.eval_sub] at hx
    exact hx
  | set f x =>
    intro w i k l post s h
    have hx := post (Arrow.id w) i rfl (.lit ()) (.app f (.pair s (Term.sub s x))) h
    rw [Term.eval, Term.eval, Term.eval, Term.eval_sub] at hx
    exact hx
  | letE e b ih ik =>
    intro w i k l post s h
    rw [Exec, exec]
    apply ih i
    intro u a j hj v t r
    exact ik j _ _ (post_pop post a j hj) (.pair t v) r
  | ite b t f it iff' =>
    intro w i k l post s h hv
    exact ⟨refine_if ok i b true it k l post s h hv.1,
      refine_if ok i b false iff' k l post s h hv.2⟩
  | split x _ _ il ir =>
    intro w i k l post s h hv
    have hl := refine_arm ok i (Term.sub s x) Sum.inl il k l post s h hv.1
    have hr := refine_arm ok i (Term.sub s x) Sum.inr ir k l post s h hv.2
    rw [Term.eval_sub] at hl hr
    exact ⟨hl, hr⟩
  | call f x =>
    intro w i k l post s h
    have hx := refine_invoke ok (L.spec f) i (Term.sub s x) k s h l post
    rw [Term.eval_sub] at hx
    exact hx

/-- §3.4. Assume the precondition in the initially unconstrained world and
produce its chunks. Discard the final store and assert the postcondition. -/
@[expose] def VC (solve : Solver) (c : Contract L.chunk A B) (e : Exp L A B) : Tree Unit :=
  .quant .demonic c.scope <|
    let w : World := ⟨Unit × c.scope, []⟩
    let x : Sym c.scope w := .app Prod.snd .var
    guard solve .demonic w (transport x c.req) fun a _ =>
      let y := persist x a
      Exec solve e _ (fun b v _ h =>
        choose .angelic c.witness _ fun d z =>
          let yz := Term.pair (persist y (b.then d)) (.pair (persist v d) z)
          check solve _ yz c.ens c.post (move d h) fun _ _ => .top)
        (Term.sub y c.pattern) (instanceOf y c.pre)

/-- Lemma 5.1. Every successful symbolic condition yields a shallow condition. -/
theorem symbolic_sound (ok : Pointwise.Spec solve) (c : Contract L.chunk A B)
    (e : Exp L A B) (h : (VC solve c e).sat ()) : vc c e := by
  intro x
  let w : World := ⟨Unit × c.scope, []⟩
  let i : Val w := ⟨((), x), holds_nil _⟩
  let t : Sym c.scope w := .app Prod.snd .var
  have he : Holds i.val (transport t c.req) ↔ Holds x c.req := holds_transport _ _ _
  refine refine_assume ok i _ _ he ?_ (h x)
  intro u a j hj
  have ht : (persist t a).eval j.val = x := eval_persist a j hj t
  rw [← ht, ← Term.eval_sub (persist t a) j.val c.pattern]
  unfold Contract.input
  rw [← realize_instance j (persist t a)]
  apply refine_exec ok e j
  intro v b k hk r s hs hsat
  obtain ⟨z, hz⟩ := hsat
  let d := weaken v c.witness
  let i' := extend k z
  let yz := Term.pair (persist (persist t a) (b.then d))
    (.pair (persist r d) (newest v c.witness))
  have hy : yz.eval i'.val = ((persist t a).eval j.val, r.eval k.val, z) := by
    have hd : d.pull i' = k := rfl
    unfold yz
    rw [Term.eval, Term.eval, eval_persist _ _ (b.compat d hk hd),
      eval_persist _ _ hd]
    rfl
  have hcheck := refine_check ok i' yz c.ens c.post (move d hs)
    (fun _ _ => .top) (fun _ => True) (fun _ _ _ _ _ => trivial) hz
  rw [hy, realize_move (i := k) d i' rfl] at hcheck
  exact ⟨z, hcheck⟩

end Papers.katamaran
