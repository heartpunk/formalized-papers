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
The identity solver preserves and reflects VC validity, including spatial calls.
The reverse search proof follows PR9Check in the review linked in README.md.
-/

namespace Deferred

open Pointwise

variable {C G A B D : Type} {L : Language} {w u : World}

/-- Reverse implication at continuation type. -/
@[expose] def Covers (i : Val w) (k : Box (K C G A) w) (l : Cont C G A) : Prop :=
  ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
    ∀ v s h, l (v.eval j.val) (s.eval j.val) (realize j h) → (k a v s h).sat j.val

/-- Null solver guard, universal polarity. -/
theorem assumeSat (i : Val w) (p : Path w.ctx) (k : Box (Post One) w)
    (post : Holds i.val p → ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      (k a .unit).sat j.val) : (guard defer .demonic w p k).sat i.val :=
  fun h => post h.2 _ _ (advance_descend i _ h)

/-- Null solver guard, existential polarity. -/
theorem assertSat (i : Val w) (p : Path w.ctx) (k : Box (Post One) w)
    (hp : Holds i.val p)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      (k a .unit).sat j.val) : (guard defer .angelic w p k).sat i.val :=
  ⟨⟨rfl, hp⟩, post _ _ (advance_descend i (residualOnly p) ⟨rfl, hp⟩)⟩

theorem realize_append (i : Val w) (xs ys : Cells C w) :
    realize i (xs ++ ys) = realize i xs ++ realize i ys := List.map_append

/-- Converse of `refine_search` for the identity solver. -/
theorem searchSat {w : World} (i : Val w) (cs h : Cells C w) (k : Box (Post (Cells C)) w)
    (l : List C → Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ r, l (realize j r) → (k a r).sat j.val)
    (pre : consume (realize i cs) (realize i h) l) : (searchS defer cs h k).sat i.val := by
  cases cs with
  | nil => rw [searchS]; exact post _ i rfl h pre
  | cons c cs =>
    obtain ⟨xs, x, ys, hh, hc, hk⟩ := pre
    obtain ⟨xs', t', rfl, hxs, ht⟩ := List.map_eq_append_iff.mp hh
    obtain ⟨x', ys', rfl, hx, hys⟩ := List.map_eq_cons_iff.mp ht
    rw [searchS]
    refine (sat_alternatives _ _ _).mpr ⟨(x', xs' ++ ys'), (mem_picks _ _ _).mpr
      ⟨xs', ys', rfl, rfl⟩, ?_⟩
    refine assertSat i _ _ ((holds_one _ _).mpr (hc.trans hx.symm)) ?_
    intro u a j hj
    apply searchSat j (move a cs) (move a (xs' ++ ys')) _ l
    · intro v b j' hj' r hr
      exact post _ _ (a.compat b hj hj') r hr
    · rw [realize_move a j hj, realize_move a j hj, realize_append]
      change consume _ (xs'.map _ ++ ys'.map _) l
      rw [hxs, hys]
      exact hk
termination_by cs.length
decreasing_by subst_vars; simp [move]

theorem checkSat (i : Val w) (x : Sym A w) (p : Path A) (cs : List (Term A C))
    (h : Cells C w) (k : Box (Post (Cells C)) w) (l : List C → Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ r, l (realize j r) → (k a r).sat j.val)
    (hp : Holds (x.eval i.val) p)
    (pre : consume (cs.map (Term.eval (x.eval i.val))) (realize i h) l) :
    (check defer w x p cs h k).sat i.val := by
  unfold check
  apply assertSat i _ _ ((holds_transport _ _ _).mpr hp)
  intro u a j hj
  rw [consumeS_eq]
  apply searchSat j _ _ _ l
  · exact fun b j' hj' => post _ _ (a.compat b hj hj')
  · rw [realize_move a j hj, realize_move a j hj, realize_instance]
    exact pre

/-- All allowed results and existential witnesses are covered. -/
theorem returnSat (c : Contract C A B) (i : Val w) (x : Sym c.scope w)
    (r : Cells C w) (k : Box (K C G B) w) (s : Sym G w)
    (l : Cont C G B) (post : Covers i k l)
    (pre : ∀ v z, Holds (x.eval i.val, v, z) c.ens →
        l v (s.eval i.val) (produce (c.output (x.eval i.val) v z) (realize i r))) :
    (returnS defer c w x r k s).sat i.val := by
  rintro ⟨v, z⟩
  let a := weaken w (B × c.witness)
  let j := extend i (v, z)
  let yz := Term.pair (persist x a) (newest w (B × c.witness))
  have hy : yz.eval j.val = (x.eval i.val, v, z) := by
    change ((persist x a).eval j.val, v, z) = _
    rw [eval_persist (i := i) a j rfl]
  apply assumeSat j
  intro hp u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  apply post _ i' hab
  have hr : ∀ xs ys : Cells C u, realize i' (xs ++ ys) = realize i' xs ++ realize i' ys :=
    fun _ _ => List.map_append
  have hv := (holds_transport _ _ _).mp hp
  rw [hy] at hv
  rw [hr, realize_move _ _ hi', realize_instance, hy, realize_move _ _ hab,
    eval_persist _ _ hab, Term.eval, eval_persist _ _ hi']
  exact pre v z hv

/-- Choose the shallow argument valuation at the symbolic call. -/
theorem invokeSat (c : Contract C A B) (i : Val w) (x : Sym A w)
    (k : Box (K C G B) w) (s : Sym G w) (h : Cells C w)
    (l : Cont C G B) (post : Covers i k l)
    (pre : invoke c (x.eval i.val) l (s.eval i.val) (realize i h)) :
    (invokeS defer c w x k s h).sat i.val := by
  obtain ⟨y, hx, hy, hp⟩ := pre
  let a := weaken w c.scope
  let j := extend i y
  let t := newest w c.scope
  refine ⟨y, ?_⟩
  apply assertSat j
  · rw [holds_one, Atom.holds, eval_persist (i := i) a j rfl, Term.eval_sub]
    exact hx
  intro u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  have ht : (persist t b).eval i'.val = y := eval_persist b i' hi' t
  refine checkSat i' _ _ _ _ _ (fun r => ∀ v z, Holds (y, v, z) c.ens →
    l v (s.eval i.val) (produce (c.output y v z) r)) ?_ (by rw [ht]; exact hy)
    (by rw [ht, realize_move _ _ hab]; exact hp)
  intro v d j' hj' r hr
  have he := (a.then b).compat d hab hj'
  apply returnSat c j' _ _ _ _ l (fun g _ hg => post _ _ (Arrow.compat _ g he hg))
  rw [eval_persist _ _ (b.compat d hi' hj'), eval_persist _ _ he]
  exact hr

/-- Continuation coverage survives popping a binding. -/
theorem covers_pop {i : Val w} {k : Box (K C G A) w} {l : Cont C G A}
    (post : Covers i k l) (a : Arrow w u) (j : Val u) (hj : a.pull j = i) :
    Covers j (popS (B := B) k a) (pop l) :=
  fun b _ hj' v t h => post _ _ (a.compat b hj hj') v (.app Prod.fst t) h

/-- Reverse direction at the type of computations. -/
@[expose] def Generates (run : ∀ w, SHeap C G A w) (wp : WHeap C G A) : Prop :=
  ∀ {w} (i : Val w) (k : Box (K C G A) w) (l : Cont C G A), Covers i k l →
    ∀ s h, wp l (s.eval i.val) (realize i h) → (run w k s h).sat i.val

/-- A constructor branch specializes its universal quantifier to the payload. -/
theorem armSat (i : Val w) (x : Sym D w) (inj : A → D)
    {run : ∀ u, SHeap C (G × A) B u} {wp : WHeap C (G × A) B}
    (ih : Generates run wp) (k : Box (K C G B) w) (l : Cont C G B) (post : Covers i k l)
    (s : Sym G w) (h : Cells C w)
    (pre : ∀ y, x.eval i.val = inj y → wp (pop l) (s.eval i.val, y) (realize i h)) :
    (arm defer w x inj run k s h).sat i.val := by
  intro y
  let a := weaken w A
  let j := extend i y
  apply assumeSat j
  intro hp u b i' hi'
  have hab : (a.then b).pull i' = i := a.compat b rfl hi'
  apply ih i' _ _ (covers_pop post _ _ hab)
  rw [Term.eval, eval_persist _ _ hab, eval_persist _ _ hi', realize_move _ _ hab]
  rw [holds_one, Atom.holds, eval_persist (i := i) a j rfl] at hp
  exact pre y hp

/-- A Boolean branch uses the concrete branch condition. -/
theorem ifSat (i : Val w) (b : Term G Bool) (v : Bool)
    {run : ∀ u, SHeap C G A u} {wp : WHeap C G A} (ih : Generates run wp)
    (k : Box (K C G A) w) (l : Cont C G A) (post : Covers i k l)
    (s : Sym G w) (h : Cells C w)
    (pre : b.eval (s.eval i.val) = v → wp l (s.eval i.val) (realize i h)) :
    (guard defer .demonic w [.flag (Term.sub s b) v] fun a _ =>
      run _ (fun d => k (a.then d)) (persist s a) (move a h)).sat i.val := by
  apply assumeSat i
  intro hp u a j hj
  apply ih j _ l (fun d _ hd => post _ _ (a.compat d hj hd))
  rw [eval_persist _ _ hj s, realize_move _ _ hj h]
  rw [holds_one, Atom.holds, Term.eval_sub] at hp
  exact pre hp

/-- Structural induction lifts a proof through the null-solver interpreter. -/
theorem generates (e : Exp L G A) :
    Generates (Exec defer e) (exec e) := by
  induction e with
  | ret x =>
    intro w i k l post s h hv
    apply post (Arrow.id w) i rfl (Term.sub s x) s h
    rw [Term.eval_sub]
    exact hv
  | set f x =>
    intro w i k l post s h hv
    apply post (Arrow.id w) i rfl (.lit ()) (.app f (.pair s (Term.sub s x))) h
    simp only [Term.eval, Term.eval_sub]
    exact hv
  | letE e b ih ik =>
    intro w i k l post s h hv
    rw [Exec]
    refine ih i _ _ ?_ _ _ hv
    intro u a j hj v t r
    exact ik j _ _ (covers_pop post a j hj) (.pair t v) r
  | ite b t f it iff' =>
    intro w i k l post s h hv
    exact ⟨ifSat i b true it k l post s h hv.1, ifSat i b false iff' k l post s h hv.2⟩
  | split x _ _ il ir =>
    intro w i k l post s h hv
    exact ⟨armSat i (Term.sub s x) Sum.inl il k l post s h (by rw [Term.eval_sub]; exact hv.1),
      armSat i (Term.sub s x) Sum.inr ir k l post s h (by rw [Term.eval_sub]; exact hv.2)⟩
  | call f x =>
    intro w i k l post s h hv
    apply invokeSat (L.spec f) i (Term.sub s x) k s h l post
    rw [Term.eval_sub]
    exact hv

/-- Lift any successful shallow VC, retaining the final spatial consumption. -/
theorem defer_valid (c : Contract L.chunk A B) (e : Exp L A B) (h : vc c e) :
    (VC defer c e).sat () := by
  intro x
  let w : World := ⟨Unit × c.scope, []⟩
  let i : Val w := ⟨((), x), holds_nil _⟩
  let t : Sym c.scope w := .last
  apply assumeSat i
  intro hp u a j hj
  have ht : (persist t a).eval j.val = x := eval_persist a j hj t
  apply generates e j _ (ensures c x)
  · intro v b k hk r s hs hsat
    obtain ⟨z, hz, hc⟩ := hsat
    let d := weaken v c.witness
    let i' := extend k z
    have hd : d.pull i' = k := rfl
    refine ⟨z, ?_⟩
    let yz := Term.pair (persist (persist t a) (b.then d))
      (.pair (persist r d) (newest v c.witness))
    have hy : yz.eval i'.val = (x, r.eval k.val, z) := by
      unfold yz
      rw [Term.eval, Term.eval, eval_persist _ _ (b.compat d hk hd), ht, eval_persist _ _ hd]
      rfl
    refine checkSat i' yz _ _ _ _ (fun _ => True) (fun _ _ _ _ _ => trivial) ?_ ?_
    · rw [hy]; exact hz
    · rw [hy, realize_move d i' hd]; exact hc
  · rw [Term.eval_sub, realize_instance, ht]
    exact h x ((holds_transport _ _ _).mp hp)

theorem defer_iff (c : Contract L.chunk A B) (e : Exp L A B) :
    (VC defer c e).sat () ↔ vc c e :=
  ⟨symbolic_sound defer_ok c e, defer_valid c e⟩

end Deferred

end Papers.katamaran
