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

public import Papers.katamaran.Heap

public section

namespace Papers.katamaran

/-!
Figs. 1–8. Stores, tuples of function parameters and logical contexts are products
of object types. Names are replaced by projections and single-variable updates.
Pure operations use terms. Effectful subexpressions are named with let, which
pushes a rightmost binding and pops it on return.
-/

/-- Contracts, including the §4 spatial extension. Existentials in a required
footprint are extra logical parameters. In an ensured footprint they are output
witnesses. Both use Unit for an empty telescope. -/
structure Contract (C A B : Type) where
  /-- Contract variables, including any ghost parameters. -/
  scope : Type
  /-- Tuple of actual argument patterns. -/
  pattern : Term scope A
  /-- Pure precondition. -/
  req : Path scope
  /-- Required spatial footprint. -/
  pre : List (Term scope C)
  /-- Existential variables bound in the postcondition. -/
  witness : Type
  /-- Pure constraints on the result and witnesses. -/
  ens : Path (scope × B × witness)
  /-- Returned spatial footprint. -/
  post : List (Term (scope × B × witness) C)

/-- Signature of a mutually recursive program, including any external functions. -/
structure Language where
  /-- Function identifiers. -/
  name : Type
  /-- Spatial predicate symbols applied to their arguments. -/
  chunk : Type
  /-- Tuple of parameter types. -/
  arg : name → Type
  /-- Return type of each function. -/
  result : name → Type
  /-- Specifications used for calls. -/
  spec : ∀ f, Contract chunk (arg f) (result f)

variable {C A B D G : Type} {L : Language}

/-- Typed Fig. 1 core. A constructor-discriminating match has branches over payload
tuples. For lists the view sends nil to inl () and cons to inr (head,tail). -/
inductive Exp (L : Language) : Type → Type → Type 1 where
  | ret {G A : Type} (x : Term G A) : Exp L G A
  | set {G A : Type} (update : G × A → G) (x : Term G A) : Exp L G Unit
  | letE {G A B : Type} (x : Exp L G A) (k : Exp L (G × A) B) : Exp L G B
  | ite {G A : Type} (b : Term G Bool) (t f : Exp L G A) : Exp L G A
  | split {G A B D : Type} (x : Term G (A ⊕ B)) (l : Exp L (G × A) D)
      (r : Exp L (G × B) D) : Exp L G D
  | call {G : Type} (f : L.name) (x : Term G (L.arg f)) : Exp L G (L.result f)

/-- Fig. 4 effectful assignment. The auxiliary binding is discarded after updating
the original store. -/
@[expose] def assign (update : G × A → G) (e : Exp L G A) : Exp L G Unit :=
  .letE e (.set (fun p => (update p.1, p.2)) (.app Prod.snd .var))

/-- Instantiate the required heap. -/
@[expose] def Contract.input (c : Contract C A B) (i : c.scope) : List C :=
  c.pre.map (Term.eval i)

/-- Instantiate the ensured heap. -/
@[expose] def Contract.output (c : Contract C A B) (i : c.scope) (v : B)
    (z : c.witness) : List C :=
  c.post.map (Term.eval (i, v, z))

/-- Fig. 2 and §4, with an uncurried state transformer for the heap. -/
abbrev Cont (C G A : Type) := A → G → List C → Prop

/-- The store- and heap-transforming shallow monad. -/
abbrev WHeap (C G A : Type) := Cont C G A → G → List C → Prop

/-- Pop the last binding. The earlier bindings keep any changes. -/
@[expose] def pop (k : Cont C G A) : Cont C (G × B) A :=
  fun v s h => k v s.1 h

/-- Fig. 7. Choose the specification valuation angelically. Consume its precondition,
then produce the postcondition for every allowed result and output witness. -/
@[expose] def invoke (c : Contract C A B) (x : A) : WHeap C G B :=
  fun k s h =>
    ∃ i, x = c.pattern.eval i ∧ Holds i c.req ∧
      consume (c.input i) h fun r =>
        ∀ v z, Holds (i, v, z) c.ens → k v s (produce (c.output i v z) r)

/-- Figs. 2–4 and 7. Control flow is propositional, including the payload choices. -/
@[expose] def exec {G A : Type} : Exp L G A → WHeap L.chunk G A
  | .ret x => fun k s h => k (x.eval s) s h
  | .set f x => fun k s h => k () (f (s, x.eval s)) h
  | .letE e b => fun k =>
    exec e (fun x s h => exec b (pop k) (s, x) h)
  | .ite b t f => fun k s h =>
    (b.eval s = true → exec t k s h) ∧ (b.eval s = false → exec f k s h)
  | .split x l r => fun k s h =>
    (∀ a, x.eval s = .inl a → exec l (pop k) (s, a) h) ∧
    (∀ b, x.eval s = .inr b → exec r (pop k) (s, b) h)
  | .call f x => fun k s h => invoke (L.spec f) (x.eval s) k s h

/-- §2.1 the alternative angelic and demonic Boolean guards agree. -/
theorem bool_variants (b : Bool) (p q : Prop) :
    ((b = true → p) ∧ (b = false → q)) ↔
      ((b = true ∧ p) ∨ (b = false ∧ q)) := by
  cases b <;> simp

/-- §2.5 monotonicity of every generated shallow predicate transformer. -/
theorem exec_mono (e : Exp L G A) (s : G) (h : List L.chunk)
    {k l : Cont L.chunk G A} (weaken : ∀ v s h, k v s h → l v s h) :
    exec e k s h → exec e l s h := by
  induction e generalizing h with
  | ret | set => exact weaken _ _ _
  | letE _ _ ih ik =>
    exact ih s h (fun v t hs => ik (t, v) hs (fun x y r => weaken x y.1 r))
  | ite _ _ _ it iff' =>
    exact fun hx => ⟨fun hb => it _ _ weaken (hx.1 hb), fun hb => iff' _ _ weaken (hx.2 hb)⟩
  | split _ _ _ il ir =>
    exact fun hx =>
      ⟨fun a he => il _ _ (fun x y r => weaken x y.1 r) (hx.1 a he),
       fun b he => ir _ _ (fun x y r => weaken x y.1 r) (hx.2 b he)⟩
  | call =>
    rintro ⟨i, e, p, hc⟩
    exact ⟨i, e, p, consume_mono _ _ (fun _ h' v z post => weaken _ _ _ (h' v z post)) hc⟩

/-- Fig. 8 program logic in derivation form. The call rule never unfolds a body.
Its existential precondition and consequence steps are also provided independently. -/
inductive Triple (L : Language) : {G A : Type} → Prop → Exp L G A → G →
    List L.chunk → Cont L.chunk G A → Prop where
  | ret {G A : Type} {p : Prop} {x : Term G A} {s : G} {h : List L.chunk} {k : Cont L.chunk G A}
      (ok : p → k (x.eval s) s h) : Triple L p (.ret x) s h k
  | set {G A : Type} {p : Prop} {x : Term G A} {f : G × A → G}
      {s : G} {h : List L.chunk} {k : Cont L.chunk G Unit}
      (ok : p → k () (f (s, x.eval s)) h) : Triple L p (.set f x) s h k
  | letE {G A B : Type} {p : Prop} {e : Exp L G A} {b : Exp L (G × A) B}
      {s : G} {h : List L.chunk} {k : Cont L.chunk G B} {mid : Cont L.chunk G A}
      (first : Triple L p e s h mid)
      (second : ∀ v s' h', Triple L (mid v s' h') b (s', v) h' (pop k)) :
      Triple L p (.letE e b) s h k
  | ite {G A : Type} {p : Prop} {b : Term G Bool} {t f : Exp L G A}
      {s : G} {h : List L.chunk} {k : Cont L.chunk G A}
      (yes : Triple L (p ∧ b.eval s = true) t s h k)
      (no : Triple L (p ∧ b.eval s = false) f s h k) :
      Triple L p (.ite b t f) s h k
  | split {G A B D : Type} {p : Prop} {x : Term G (A ⊕ B)} {l : Exp L (G × A) D}
      {r : Exp L (G × B) D} {s : G} {h : List L.chunk} {k : Cont L.chunk G D}
      (left : ∀ a, Triple L (p ∧ x.eval s = .inl a) l (s, a) h (pop k))
      (right : ∀ b, Triple L (p ∧ x.eval s = .inr b) r (s, b) h (pop k)) :
      Triple L p (.split x l r) s h k
  | call {G : Type} {p : Prop} {f : L.name} {x : Term G (L.arg f)}
      {s : G} {h : List L.chunk} {k : Cont L.chunk G (L.result f)}
      (i : (L.spec f).scope) (r : List L.chunk)
      (args : p → x.eval s = (L.spec f).pattern.eval i)
      (pre : p → Holds i (L.spec f).req)
      (frame : p → h.Perm (produce ((L.spec f).input i) r))
      (post : ∀ v z, Holds (i, v, z) (L.spec f).ens →
        k v s (produce ((L.spec f).output i v z) r)) :
      Triple L p (.call f x) s h k
  | consequence {G A : Type} {e : Exp L G A} {p q : Prop}
      {s : G} {h : List L.chunk} {k l : Cont L.chunk G A}
      (pre : p → q) (post : ∀ v s' h', k v s' h' → l v s' h')
      (tr : Triple L q e s h k) : Triple L p e s h l
  | existsPre {G A B : Type} {e : Exp L G A} {p : B → Prop}
      {s : G} {h : List L.chunk} {k : Cont L.chunk G A}
      (all : ∀ b, Triple L (p b) e s h k) : Triple L (∃ b, p b) e s h k

/-- Shorthand for the special case of consequence with unchanged postcondition. -/
theorem Triple.pre {p q : Prop} {e : Exp L G A} {s h k}
    (tr : Triple L q e s h k) (f : p → q) : Triple L p e s h k :=
  .consequence f (fun _ _ _ => id) tr

/-- Lemma 2.1 in its alternative, unconditional form. -/
theorem shallow_sound (e : Exp L G A) (s : G) (h : List L.chunk) (k : Cont L.chunk G A) :
    Triple L (exec e k s h) e s h k := by
  induction e generalizing h with
  | ret => exact .ret id
  | set => exact .set id
  | letE e b ih ik => exact .letE (ih _ _ _) (fun _ _ _ => ik _ _ _)
  | ite _ _ _ it iff' =>
    exact .ite ((it _ _ _).pre (fun p => p.1.1 p.2))
      ((iff' _ _ _).pre (fun p => p.1.2 p.2))
  | split _ _ _ il ir =>
    exact .split (fun a => (il _ _ _).pre (fun p => p.1.1 a p.2))
      (fun b => (ir _ _ _).pre (fun p => p.1.2 b p.2))
  | call f x =>
    let c := L.spec f
    let valid (i : c.scope) (r : List L.chunk) :=
      x.eval s = c.pattern.eval i ∧ Holds i c.req ∧ h.Perm (produce (c.input i) r) ∧
      ∀ v z, Holds (i, v, z) c.ens → k v s (produce (c.output i v z) r)
    apply Triple.pre (q := ∃ i r, ∃ _ : PLift (valid i r), True)
    · apply Triple.existsPre
      intro i
      apply Triple.existsPre
      intro r
      apply Triple.existsPre
      intro hv
      have hv := hv.down
      exact .call i r (fun _ => hv.1) (fun _ => hv.2.1) (fun _ => hv.2.2.1) hv.2.2.2
    · rintro ⟨i, he, hp, hc⟩
      obtain ⟨r, hr, hk⟩ := consume_frame hc
      exact ⟨i, r, ⟨⟨he, hp, hr, hk⟩⟩, trivial⟩

/-- The continuation checks both parts of a postcondition. Any remaining chunks
are unused, corresponding to the final true continuation. -/
@[expose] def ensures (c : Contract C A B) (i : c.scope) : Cont C A B :=
  fun v _ h => ∃ z, Holds (i, v, z) c.ens ∧ consume (c.output i v z) h (fun _ => True)

/-- §2.4 function verification condition. -/
@[expose] def vc (c : Contract L.chunk A B) (e : Exp L A B) : Prop :=
  ∀ i, Holds i c.req → exec e (ensures c i) (c.pattern.eval i) (c.input i)

/-- Corollary 2.2. The initial store comes from instantiating the argument pattern. -/
theorem vc_sound (c : Contract L.chunk A B) (e : Exp L A B) (h : vc c e) (i : c.scope) :
    Triple L (Holds i c.req) e (c.pattern.eval i) (c.input i) (ensures c i) :=
  (shallow_sound _ _ _ _).pre (h i)

end Papers.katamaran
