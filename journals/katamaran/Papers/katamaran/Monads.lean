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

public import Papers.katamaran.Constraints

public section

namespace Papers.katamaran

/-!
Figs. 2, 12 and 19. Predicate transformers and their logical relation.
The indexed continuation has to work in every compatible future world, even a
world with fewer variables after unification. Neither executor invokes the other.
-/

variable {A B G : Type} {w u : World} {X Y : Family}

/-- Shallow pure specification monad. -/
abbrev W (A : Type) := (A → Prop) → Prop

/-- Unit of the shallow monad. -/
@[expose] def W.ret (x : A) : W A := fun k => k x

/-- Composition in the shallow monad. -/
@[expose] def W.bind (m : W A) (f : A → W B) : W B := fun k => m fun x => f x k

/-- Postcondition in the world of the returned symbolic value. -/
abbrev Post (X : Family) (w : World) := X w → Tree w.ctx

/-- Fig. 12 symbolic pure specification monad. -/
abbrev S (X : Family) (w : World) := Box (Post X) w → Tree w.ctx

/-- Unit of the symbolic monad, using T. -/
@[expose] def S.ret (x : X w) : S X w := fun k => k (Arrow.id w) x

/-- Fig. 12 bind. The second continuation is moved along the first arrow by 4. -/
@[expose] def S.bind (m : S X w) (f : Box (fun v => X v → S Y v) w) : S Y w :=
  fun k => m fun a x => f a x (fun b => k (a.then b))

/-- A symbolic unit type living in the same universe as the syntax. -/
abbrev One (_ : World) := PUnit.{2}

/-- Arbitrary angelic and demonic choice. -/
@[expose] def choose (m : Mode) (A : Type) (w : World) : S (Sym A) w :=
  fun k => .quant m A (k (weaken w A) (newest w A))

/-- Solver failure prunes an assumed contradiction and rejects an asserted one. -/
@[expose] def failure (m : Mode) (G : Type) : Tree G :=
  match m with
  | .angelic => .bot
  | .demonic => .top

/-- Consume a triangular solver answer in the current world. -/
@[expose] def guardResult (m : Mode) (w : World) (result : Option (Solution w.ctx)) :
    S One w := fun k =>
  match result with
  | none => failure m w.ctx
  | some s => .guard m s (k (advance w s) .unit)

/-- Fig. 12. Introduce residual constraints after applying every unification. -/
@[expose] def guard (solve : Solver) (m : Mode) (w : World) (p : Path w.ctx) :
    S One w := guardResult m w (solve w p)

/-- Fig. 19 relation between open symbolic and shallow objects. -/
abbrev Rel (X : Family) (A : Type) := ∀ {w : World}, Val w → X w → A → Prop

/-- First-order relation. -/
@[expose] def value (A : Type) : Rel (Sym A) A := fun i x a => x.eval i.val = a

/-- Implication at the proposition type. -/
@[expose] def satisfies (i : Val w) (t : Tree w.ctx) (p : Prop) : Prop := t.sat i.val → p

/-- Fig. 19 boxed relation. -/
@[expose] def boxed (R : Rel X A) (i : Val w) (x : Box X w) (a : A) : Prop :=
  ∀ {u} (b : Arrow w u) (j : Val u), b.pull j = i → R j (x b) a

/-- Fig. 19 relation for functions. -/
@[expose] def arrowRel (R : Rel X A) (T : Rel Y B) :
    Rel (fun u => X u → Y u) (A → B) :=
  fun i f g => ∀ x a, R i x a → T i (f x) (g a)

/-- Unfolding the box and arrow cases at the type of a continuation. -/
@[expose] def Related (R : Rel X A) (i : Val w) (k : Box (Post X) w) (l : A → Prop) :
    Prop :=
  ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
    ∀ x y, R j x y → satisfies j (k a x) (l y)

/-- Monadic refinement quantifies over arbitrary related continuations. -/
@[expose] def Refines (R : Rel X A) (i : Val w) (x : S X w) (y : W A) : Prop :=
  ∀ k l, Related R i k l → satisfies i (x k) (y l)

/-- Unit refinement. -/
theorem refine_ret {R : Rel X A} {i : Val w} {x : X w} {y : A} (h : R i x y) :
    Refines R i (S.ret x) (W.ret y) :=
  fun _ _ post => post (Arrow.id w) i rfl _ _ h

/-- Bind refinement uses composition of compatible changes of world. -/
theorem refine_bind {R : Rel X A} {T : Rel Y B} {i : Val w} {x : S X w} {y : W A}
    {f : Box (fun v => X v → S Y v) w} {g : A → W B}
    (hx : Refines R i x y)
    (hf : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      ∀ z t, R j z t → Refines T j (f a z) (g t)) :
    Refines T i (S.bind x f) (W.bind y g) := by
  intro k l post
  apply hx (fun a z => f a z (fun b => k (a.then b))) (fun t => g t l)
  intro u a j hj z t hz
  apply hf a j hj z t hz _ _
  intro v b i' hi'
  exact post (a.then b) i' (a.compat b hj hi')

/-- Both directions of choice use the same fresh-variable witness. -/
theorem refine_choose (m : Mode) (i : Val w) (A : Type) :
    Refines (value A) i (choose m A w) m.choose := by
  intro k l post h
  cases m with
  | demonic =>
    intro a
    exact post (weaken w A) (extend i a) rfl (newest w A) a rfl (h a)
  | angelic =>
    obtain ⟨a, ha⟩ := h
    exact ⟨a, post (weaken w A) (extend i a) rfl (newest w A) a rfl ha⟩

/-- Refinement needs correctness only for the answer being consumed. -/
theorem refine_guardResult (m : Mode) (i : Val w) (p : Path w.ctx)
    (result : Option (Solution w.ctx))
    (ok : match result with
      | none => ¬Holds i.val p
      | some s => Holds i.val p ↔ s.holds i.val)
    (k : Box (Post One) w) (q : Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      satisfies j (k a .unit) q) :
    satisfies i (guardResult m w result k) (m.guard (Holds i.val p) q) := by
  cases result with
  | none =>
    cases m with
    | demonic => exact fun _ hp => False.elim (ok hp)
    | angelic => exact fun hf => False.elim hf
  | some s =>
    have hs : Holds i.val p ↔ s.holds i.val := ok
    have call := fun (a : s.holds i.val) =>
      post _ _ (advance_descend i s a)
    cases m with
    | demonic => exact fun hk hp => call (hs.mp hp) (hk (hs.mp hp))
    | angelic => exact fun hk => ⟨hs.mpr hk.1, call hk.1 hk.2⟩

/-- Guard refinement in continuation form. A solver may both prune and shrink the
context. The continuation receives a valuation compatible with the original one. -/
theorem refine_guard {solve : Solver} (ok : Pointwise.Spec solve) (m : Mode)
    (i : Val w) (p : Path w.ctx) (k : Box (Post One) w) (q : Prop)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      satisfies j (k a .unit) q) :
    satisfies i (guard solve m w p k) (m.guard (Holds i.val p) q) := by
  apply refine_guardResult m i p (solve w p) _ k q post
  have h := ok w p
  cases he : solve w p <;> rw [he] at h <;> exact h _ i.property

/-- Assumption version for an arbitrary concrete interpretation. -/
theorem refine_assume {solve : Solver} (ok : Pointwise.Spec solve) (i : Val w)
    (p : Path w.ctx) (k : Box (Post One) w) {q r : Prop} (e : Holds i.val p ↔ q)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      satisfies j (k a .unit) r) :
    satisfies i (guard solve .demonic w p k) (q → r) :=
  fun h hq => refine_guard ok .demonic i p k r post h (e.mpr hq)

/-- Assertion version for an arbitrary concrete interpretation. -/
theorem refine_assert {solve : Solver} (ok : Pointwise.Spec solve) (i : Val w)
    (p : Path w.ctx) (k : Box (Post One) w) {q r : Prop} (e : Holds i.val p ↔ q)
    (post : ∀ {u} (a : Arrow w u) (j : Val u), a.pull j = i →
      satisfies j (k a .unit) r) :
    satisfies i (guard solve .angelic w p k) (q ∧ r) := by
  intro h
  obtain ⟨hp, hr⟩ := refine_guard ok .angelic i p k r post h
  exact ⟨e.mp hp, hr⟩

end Papers.katamaran
