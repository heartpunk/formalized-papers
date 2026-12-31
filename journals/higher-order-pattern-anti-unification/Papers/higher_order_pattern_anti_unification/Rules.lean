module

/- Source: Baumgartner, Kutsia, Levy, Villaret (2017), Definition 1,
the Dec, Abs, Sol and Mer rules in §3, and Theorem 1 in §4.
https://doi.org/10.1007/s10817-016-9383-3 (CC BY 4.0).
Independent relational representation. Terms in the accumulated substitution
are representatives modulo typed βη conversion; composition is not a
normalization algorithm.
-/

public import Papers.higher_order_pattern_anti_unification.Closure
public import Papers.higher_order_pattern_anti_unification.Substitution

public section

namespace Papers.higher_order_pattern_anti_unification

/-- Paper §2 size: one node for a head and one for each abstraction.
Application itself contributes only the sizes of its operands. -/
@[expose] def Term.nodeSize : Term → Nat
  | .bound _ | .free _ | .const _ => 1
  | .lam _ b => 1 + b.nodeSize
  | .app h x => h.nodeSize + x.nodeSize

theorem Term.nodeSize_pos (t : Term) : 0 < t.nodeSize := by
  induction t <;> simp [Term.nodeSize, *] <;> omega

theorem Term.nodeSize_apps (h : Term) (xs : List Term) :
    (h.apps xs).nodeSize = h.nodeSize + (xs.map Term.nodeSize).sum := by
  induction xs generalizing h with
  | nil => simp [Term.apps]
  | cons x xs ih =>
    change ((Term.app h x).apps xs).nodeSize = _
    rw [ih]
    simp [Term.nodeSize, Nat.add_assoc]

theorem openAt_nodeSize (v : Symbol) (k : Nat) (t : Term) :
    (openAt v k t).nodeSize = t.nodeSize := by
  induction t generalizing k with
  | bound i => simp [openAt]; split <;> simp [Term.nodeSize] <;> split <;> rfl
  | free v | const v => rfl
  | lam a b ih => simp [openAt, Term.nodeSize, ih]
  | app f x ihf ihx => simp [openAt, Term.nodeSize, ihf, ihx]

/-- AUP arguments are opened, named binders; any nested lambda continues
to use de Bruijn indices. The generalization symbol is a separate variable. -/
structure AUP where
  /-- Generalization symbol of this AUP. -/
  generalizer : Symbol
  /-- Ordered opened binder vector. -/
  args : List Symbol
  /-- Left normal input term. -/
  left : Term
  /-- Right normal input term. -/
  right : Term
  /-- Common result type of the two input terms. -/
  result : Ty
  deriving DecidableEq, Repr

/-- The curried function type from the opened binder types to the AUP result. -/
@[expose] def AUP.metaType (q : AUP) : Ty :=
  q.args.foldr (fun v a => .arr v.ty a) q.result

/-- A well-typed generalization variable, distinct opened binders,
and two normal inputs of the same result type. -/
@[expose] def AUP.wellFormed (q : AUP) : Prop :=
  q.generalizer.ty = q.metaType ∧ q.args.Nodup ∧
  LongNormal [] q.left q.result ∧ LongNormal [] q.right q.result

/-- Opened binder names and free occurrences in both inputs. -/
@[expose] def AUP.variables (q : AUP) : List Symbol :=
  q.args ++ q.left.freeOccurrences ++ q.right.freeOccurrences

/-- The η-expanded call of the generalization variable with its ordered
argument vector. Higher-type arguments are themselves expanded. -/
@[expose] def AUP.call (q : AUP) : Term :=
  etaExpand q.result ((Term.free q.generalizer).apps (q.args.map fun v => etaExpand v.ty (.free v)))

/-- The sum of the paper's node sizes of the two input terms, excluding the argument vector. -/
@[expose] def AUP.weight (q : AUP) : Nat := q.left.nodeSize + q.right.nodeSize

theorem AUP.weight_pos (q : AUP) : 0 < q.weight := by
  have h := q.left.nodeSize_pos
  unfold AUP.weight
  omega

/-- A, S, σ in Definition 1. Lists represent finite collections; selecting
an element may reorder these lists, but reordering is not itself a step. -/
structure State where
  /-- AUPs still requiring transformation. -/
  pending : List AUP
  /-- Solved disagreement AUPs available for merging. -/
  store : List AUP
  /-- Accumulated simultaneous free-variable substitution. -/
  subst : FiniteSubstitution
  deriving Repr

/-- The pending and stored AUPs, in that order. -/
@[expose] def State.problems (st : State) : List AUP := st.pending ++ st.store

/-- All symbols to avoid when allocating fresh names,
including active AUPs and substitution images. -/
@[expose] def State.symbols (st : State) : List Symbol :=
  st.problems.flatMap (fun q => q.generalizer :: q.variables) ++
    st.subst.flatMap (fun q => q.1 :: q.2.freeOccurrences)

/-- Typing and freshness invariants for active AUPs, well-typed accumulated substitutions,
and trimmed base-type disagreements in the store. -/
@[expose] def State.wellFormed (st : State) : Prop :=
  (∀ q ∈ st.problems, q.wellFormed) ∧
  (st.problems.map AUP.generalizer).Nodup ∧
  (∀ q ∈ st.problems, ∀ p ∈ st.problems, q.generalizer ∉ p.variables) ∧
  (∀ v, (st.subst.apply v).typeOf [] = some v.ty) ∧
  (∀ q ∈ st.store, (∃ b, q.result = .base b) ∧
    ∀ v ∈ q.args, v ∈ q.left.freeOccurrences ∨ v ∈ q.right.freeOccurrences)

/-- Fresh variable allocation is a side condition of the rules, independent
of the chosen allocation strategy. -/
@[expose] def State.fresh (st : State) (vs : List Symbol) : Prop :=
  vs.Nodup ∧ ∀ v ∈ vs, v ∉ st.symbols

/-- The leftmost head of an application spine. -/
@[expose] def Term.head : Term → Term
  | .app f _ => f.head
  | t => t

/-- A constant or an opened binder named in this AUP's argument vector. -/
@[expose] def RigidHead (args : List Symbol) : Term → Prop
  | .const _ => True
  | .free v => v ∈ args
  | _ => False

/-- The child AUPs of Dec have corresponding input subterms and inherit
the argument vector. Their result types are fixed by these well-typed
subterms; only their fresh generalization variable names are chosen. -/
structure DecChildren (q : AUP) (ts ss : List Term) (qs : List AUP) : Prop where
  lefts : qs.map AUP.left = ts
  rights : qs.map AUP.right = ss
  args : ∀ c ∈ qs, c.args = q.args
  typed : ∀ c ∈ qs, c.wellFormed

/-- Abs aligns the two opened binders to one fresh variable of the common
argument type, rather than choosing unrelated left/right names. -/
@[expose] def absChild (q : AUP) (v X : Symbol) (b : Ty) (t s : Term) : AUP :=
  ⟨X, q.args ++ [v], openAt v 0 t, openAt v 0 s, b⟩

/-- Sol discards precisely those argument variables that occur freely in
neither side, without changing the order of retained variables. -/
@[expose] def solChild (q : AUP) (Y : Symbol) : AUP :=
  ⟨Y, q.args.filter (fun v => decide (v ∈ q.left.freeOccurrences ∨
    v ∈ q.right.freeOccurrences)), q.left, q.right, q.result⟩

/-- Different heads, or a shared free head not named in the opened binder vector. -/
@[expose] def clash (q : AUP) : Prop :=
  q.left.head ≠ q.right.head ∨
  ∃ v, q.left.head = .free v ∧ q.right.head = .free v ∧ v ∉ q.args

/-- The four rewrite rules, preserving the source algebraic operations.
The accumulated substitution is composed in the paper's postfix order.
No ambient normalization is silently assumed: the accumulated raw
representatives require later βη reasoning. -/
inductive Step : State → State → Prop where
  | dec (st : State) (q : AUP) (rest cs : List AUP) (h : Term)
      (ts ss : List Term) (b : String) :
      st.wellFormed → st.pending.Perm (q :: rest) →
      q.result = .base b → RigidHead q.args h →
      q.left = h.apps ts → q.right = h.apps ss →
      DecChildren q ts ss cs → st.fresh (cs.map AUP.generalizer) →
      Step st ⟨cs ++ rest, st.store,
        st.subst.comp [(q.generalizer, close q.args (h.apps (cs.map AUP.call)))]⟩
  | abs (st : State) (q : AUP) (rest : List AUP) (a b : Ty)
      (t s : Term) (v X : Symbol) :
      st.wellFormed → st.pending.Perm (q :: rest) →
      q.result = .arr a b → q.left = .lam a t → q.right = .lam a s →
      v.ty = a → st.fresh [v, X] →
      X.ty = (absChild q v X b t s).metaType →
      Step st ⟨absChild q v X b t s :: rest, st.store,
        st.subst.comp [(q.generalizer, close (q.args ++ [v]) (absChild q v X b t s).call)]⟩
  | sol (st : State) (q : AUP) (rest : List AUP) (Y : Symbol) (b : String) :
      st.wellFormed → st.pending.Perm (q :: rest) →
      q.result = .base b → clash q → st.fresh [Y] →
      Y.ty = (solChild q Y).metaType →
      Step st ⟨rest, solChild q Y :: st.store,
        st.subst.comp [(q.generalizer, close q.args (solChild q Y).call)]⟩
  | mer (st : State) (q r : AUP) (rest : List AUP) (f : Symbol → Symbol) :
      st.wellFormed → st.store.Perm (q :: r :: rest) →
      PermutingMatcher q.args r.args [(q.left,r.left),(q.right,r.right)] f →
      Step st ⟨st.pending, q :: rest,
        st.subst.comp [(r.generalizer, close r.args
          (etaExpand q.result ((Term.free q.generalizer).apps
            (q.args.map fun v => etaExpand (f v).ty (.free (f v))))))]⟩

/-- The paper's measure 2|A| + |S| excludes arguments and substitutions. -/
@[expose] def weight (qs : List AUP) : Nat := (qs.map AUP.weight).sum

/-- The paper's termination measure: twice pending weight plus stored weight. -/
@[expose] def State.measure (st : State) : Nat := 2 * weight st.pending + weight st.store

theorem weight_perm {xs ys : List AUP} (h : xs.Perm ys) :
    weight xs = weight ys := by
  induction h with
  | nil => rfl
  | cons q h ih => change q.weight + weight _ = q.weight + weight _; rw [ih]
  | swap a b xs => simp [weight, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem weight_append (xs ys : List AUP) : weight (xs ++ ys) = weight xs + weight ys := by
  simp [weight, List.sum_append]

theorem weight_cons (q : AUP) (qs : List AUP) : weight (q :: qs) = q.weight + weight qs := rfl

theorem weight_columns (cs : List AUP) :
    weight cs = ((cs.map AUP.left).map Term.nodeSize).sum +
      ((cs.map AUP.right).map Term.nodeSize).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [weight_cons, List.map_cons, List.sum_cons, AUP.weight, ih]
    omega

theorem dec_weight (q : AUP) (cs : List AUP) (h : Term) (ts ss : List Term)
    (l : q.left = h.apps ts) (r : q.right = h.apps ss)
    (child : DecChildren q ts ss cs) :
    weight cs < q.weight := by
  rw [weight_columns, child.lefts, child.rights, AUP.weight, l, r,
    Term.nodeSize_apps, Term.nodeSize_apps]
  have hp := h.nodeSize_pos
  omega

theorem abs_weight (q : AUP) (a b : Ty) (v X : Symbol) (t s : Term)
    (l : q.left = .lam a t) (r : q.right = .lam a s) :
    (absChild q v X b t s).weight < q.weight := by
  simp [AUP.weight, absChild, openAt_nodeSize, l, r, Term.nodeSize]
  omega

theorem sol_weight (q : AUP) (Y : Symbol) : (solChild q Y).weight = q.weight := rfl

/-- Theorem 1's strict decrease for the actual four-rule transition system. -/
theorem Step.decreases {st st' : State} (h : Step st st') :
    st'.measure < st.measure := by
  cases h with
  | dec q rest cs head ts ss b wf hp ty rigid l r child fr =>
    have eq := weight_perm hp
    have lt := dec_weight q cs head ts ss l r child
    simp only [State.measure, weight_append, weight_cons] at eq ⊢
    omega
  | abs q rest a b t s v X wf hp ty l r vty fr xty =>
    have eq := weight_perm hp
    have lt := abs_weight q a b v X t s l r
    simp only [State.measure, weight_cons] at eq ⊢
    omega
  | sol q rest Y b wf hp ty clash fr yty =>
    have eq := weight_perm hp
    have pos := q.weight_pos
    simp only [State.measure, weight_cons, sol_weight] at eq ⊢
    omega
  | mer q r rest f wf hp mat =>
    have eq := weight_perm hp
    have pos := r.weight_pos
    simp only [State.measure, weight_cons] at eq ⊢
    omega

theorem step_terminates : WellFounded (fun s' s : State => Step s s') :=
  Subrelation.wf (fun h => Step.decreases h) (measure State.measure).wf

/-- Quantify over the actual finite reduction sequences. The number of
steps is at most the initial measure, not yet a runtime cost bound. -/
inductive Steps : State → Nat → State → Prop where
  | refl (st : State) : Steps st 0 st
  | cons {s t u : State} {n : Nat} : Step s t → Steps t n u → Steps s (n+1) u

theorem Steps.bound {s u : State} {n : Nat} (h : Steps s n u) : n + u.measure ≤ s.measure := by
  induction h with
  | refl s => simp
  | cons h _ ih =>
    have lt := h.decreases
    omega

end Papers.higher_order_pattern_anti_unification
