module

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0

Independent AI-assisted study of Ádám Kurucz, Péter Bereczky and Dániel
Horpácsi, Unification and anti-unification in applicative matching logic
(2026), doi:10.1016/j.jlamp.2026.101128. Article CC BY 4.0.
See README.md for artifact revisions and scope.
-/

public import Papers.applicative_matching.Journal

public section

namespace Papers.applicative_matching
namespace Example3

variable {D : Type} {m : Model D}

/-- Injectivity restricted to applications in the ordinary term language. -/
def ConstructorSep (m : Model D) : Prop :=
  ∀ f t g u, term f → term t → term g → term u → Separates m f t g u

theorem fromPairing (a : Algebra D) (h : Pairing a) : ConstructorSep a.model := by
  intro f t g u hf ht hg hu e
  have j := (termEquality a (p := .app f t) (q := .app g u) ⟨hf, ht⟩ ⟨hg, hu⟩).mp e
  obtain ⟨s, r⟩ := h _ _ _ _ j
  exact ⟨(termEquality a hf hg).mpr s, (termEquality a ht hu).mpr r⟩

/-- In Figure 5 variables supply data, never function heads. Reserve 4 for definedness. -/
@[expose] def dataTerm (head : Bool) : Pat → Prop
  | .sym c => c ≠ 4
  | .var _ => head = false
  | .app f t => dataTerm true f ∧ dataTerm false t
  | .bot | .imp _ _ => False

theorem dataTermIsTerm {p : Pat} {head : Bool} (h : dataTerm head p) : term p := by
  induction p generalizing head with
  | var | sym => exact True.intro
  | bot | imp => exact False.elim h
  | app f t ih it => exact ⟨ih h.1, it h.2⟩

/-- Separation on the constructor-headed applications used in the example. -/
def DataSep (m : Model D) : Prop :=
  ∀ f t g u, dataTerm true f → dataTerm false t → dataTerm true g → dataTerm false u →
    Separates m f t g u

theorem restrictSep (h : ConstructorSep m) : DataSep m :=
  fun f t g u hf ht hg hu =>
    h f t g u (dataTermIsTerm hf) (dataTermIsTerm ht) (dataTermIsTerm hg) (dataTermIsTerm hu)

private theorem decAt (pre : Problem) (h : DataSep m)
    {f t g u : Pat} {l r : Problem}
    (ht : dataTerm true f ∧ dataTerm false t ∧ dataTerm true g ∧ dataTerm false u)
    (tail : Run m (pre ++ (f,g) :: (t,u) :: l) r) :
    Run m (pre ++ (.app f t,.app g u) :: l) r := by
  refine .next (.perm List.perm_middle) (.next (.dec _ _ _ _ _
    (h _ _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2)) ?_)
  exact .next (.perm (.cons _ List.perm_middle.symm)) (.next (.perm List.perm_middle.symm) tail)

private theorem dropAt (pre : Problem) {p : Pat} {l r : Problem}
    (tail : Run m (pre ++ l) r) : Run m (pre ++ (p,p) :: l) r :=
  .next (.perm List.perm_middle) (.next (.drop _ _) tail)

private theorem orientAt (pre : Problem) {p : Pat} {x : Nat} {l r : Problem}
    (_hn : ∀ y, p ≠ .var y) (tail : Run m (pre ++ (.var x,p) :: l) r) :
    Run m (pre ++ (p,.var x) :: l) r :=
  .next (.perm List.perm_middle) (.next (.orient _ _ _) (.next (.perm List.perm_middle.symm) tail))

private theorem elimAt (pre : Problem) {p : Pat} {x : Nat} {l r : Problem}
    (_hn : ¬ occurs x p)
    (tail : Run m (rewriteAll x p pre ++ (.var x,p) :: rewriteAll x p l) r) :
    Run m (pre ++ (.var x,p) :: l) r := by
  refine .next (.perm List.perm_middle) (.next (.elim _ _ _) ?_)
  rw [show rewriteAll x p (pre ++ l) = rewriteAll x p pre ++ rewriteAll x p l from
    List.map_append]
  exact .next (.perm List.perm_middle.symm) tail

/-- Final displayed row, in x,z,y order. -/
@[expose] def lastRow : Problem :=
  [(.var 0, succ (succ (.sym 0))), (.var 2, .sym 0), (.var 1, succ (.sym 0))]

/-- Figure 5 stops at a solved row. The printed Elimination rule still applies. -/
theorem solvedNotTerminal : solvedForm lastRow ∧ ¬ terminal lastRow := by
  constructor
  · simp [solvedForm, lastRow, succ, occurs]
  · intro h
    exact h _ (.refl _) _ (.elim _ _ _ (by simp [occurs, succ]))

/-- One tactic application per printed rule. Preceding pairs are restored in display
order after each move. All side conditions are discharged on the selected terms. -/
theorem figureFiveData (h : DataSep m) : Run m [(lhs, rhs)] lastRow := by
  let x : Pat := .var 0
  let y : Pat := .var 1
  let z : Pat := .var 2
  let o : Pat := .sym 0
  let xy := (x, succ y)
  let zo := (z, o)
  let xt := (x, succ (succ z))
  apply decAt [] h
  · simp [dataTerm, succ, cons]
  apply decAt [] h
  · simp [dataTerm, succ]
  apply dropAt []
  apply decAt [xy] h
  · simp [dataTerm, succ, cons]
  apply decAt [xy] h
  · simp [dataTerm, succ]
  apply dropAt [xy]
  apply decAt [xy] h
  · simp [dataTerm]
  apply dropAt [xy]
  apply orientAt [xy] (by intro i hne; cases hne)
  apply decAt [xy, zo] h
  · simp [dataTerm, succ]
  apply decAt [xy, zo] h
  · simp [dataTerm, succ]
  apply dropAt [xy, zo]
  apply decAt [xy, zo] h
  · simp [dataTerm, succ]
  apply dropAt [xy, zo]
  apply orientAt [xy, zo] (by intro i hne; cases hne)
  apply dropAt [xy, zo, xt]
  apply elimAt [xy] (by simp [o, occurs])
  apply elimAt [] (by change ¬ occurs 0 (succ y); simp [occurs, succ, y])
  apply decAt [xy, zo] h
  · simp [dataTerm, replace, succ, z, y, o, xy]
  apply dropAt [xy, zo]
  apply elimAt [xy, zo] (by change ¬ occurs 1 (succ o); simp [occurs, succ, o])
  exact .stop _

theorem figureFive (h : ConstructorSep m) : Run m [(lhs, rhs)] lastRow :=
  figureFiveData (restrictSep h)

theorem asDataBindings (h : DataSep m) : Run m [(lhs, rhs)] (equations answer) := by
  have perm : List.Perm lastRow (equations answer) :=
    .cons _ (.swap _ _ [])
  have append {l s : Problem} (t : Run m l s) :
      ∀ r, List.Perm s r → Run m l r := by
    induction t with
    | stop => exact fun _ e => .next (.perm e) (.stop _)
    | next step _ ih => exact fun r e => .next step (ih r e)
  exact append (figureFiveData h) _ perm

theorem asBindings (h : ConstructorSep m) : Run m [(lhs, rhs)] (equations answer) :=
  asDataBindings (restrictSep h)

theorem viaTrace (h : ConstructorSep m) (hl : Functional m lhs) (hr : Functional m rhs)
    (d : D) : (den m lhs d ∧ den m rhs d) ↔ den m lhs d ∧ holds m answer :=
  (conjunction m (asBindings h) hl hr d).1

end Example3


namespace Comparison

/-- Curried input prefix shared by Figure 4a and Figure 4b. -/
theorem sameArity (f g a b x y : Nat) :
    let fx := Pat.app (.sym f) (.var x)
    let gb := Pat.app (.sym g) (.sym b)
    let ay := (Pat.sym a, Pat.var y)
    let xb := (Pat.var x, Pat.sym b)
    let fg := (Pat.sym f, Pat.sym g)
    Decision [(.app fx (.sym a), .app gb (.var y))] (some [ay, (fx, gb)]) ∧
    List.Perm [ay, (fx, gb)] [(fx, gb), ay] ∧
    Decision [(fx, gb), ay] (some [xb, fg, ay]) ∧
    List.Perm [xb, fg, ay] [fg, xb, ay] :=
  ⟨.dec _ _ _ _ _, .swap _ _ _, .dec _ _ _ _ _, .swap _ _ _⟩

theorem sameHead (f a b x y : Nat) :
    let r := [(Pat.var x, Pat.sym b), (Pat.sym a, Pat.var y)]
    Decision ((.sym f, .sym f) :: r) (some r) ∧
      ∀ e ∈ r, ¬ Decision [e] none := by
  refine ⟨.drop _ _, ?_⟩
  intro e h bad
  rcases List.mem_cons.mp h with rfl | h
  · cases bad with
    | fail _ _ _ h => cases h
    | clashR _ _ _ _ nv => exact nv x rfl
  · obtain rfl := List.mem_singleton.mp h
    cases bad with
    | clashL _ _ _ _ nv => exact nv y rfl

theorem distinctHeads (f g a b x y : Nat) (h : f ≠ g) :
    Decision [(.sym f, .sym g), (.var x, .sym b), (.sym a, .var y)] none :=
  .clashL _ _ _ (by simp [Ne.symm h]) (by intro i e; cases e)

theorem arityMismatch (f a x y : Nat) :
    let fx := Pat.app (.sym f) (.var x)
    let ay := (Pat.sym a, Pat.var y)
    Decision [(.app fx (.sym a), .app (.sym f) (.var y))]
      (some [ay, (fx, .sym f)]) ∧
    List.Perm [ay, (fx, .sym f)] [(fx, .sym f), ay] ∧
    Decision [(fx, .sym f), ay] none :=
  ⟨.dec _ _ _ _ _, .swap _ _ _, .clashR _ _ _ (by intro e; cases e)
    (by intro i e; cases e)⟩

end Comparison

/-- The prose reading of Theorem 5 has x free in both terms. Even the initial
problem with both terms x admits every element by Definition 25. -/
theorem proseFailure {D : Type} (m : Model D) (x : Nat) (z : D) (h : z ≠ m.root x) :
    occurs x (.var x) ∧ printed m (.var x) [(x, .var x, .var x)] z ∧
      ¬ (den m (.var x) z ∨ den m (.var x) z) := by
  refine ⟨rfl, ?_, fun e => e.elim h h⟩
  refine ⟨fun i => if i = x then z else m.root i,
    fun i hi => ite_eq_right (show i ≠ x from hi),
    (show z = (if x = x then z else m.root x) by simp), Or.inl ?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  rfl

namespace Page16

open Example3

/-- A schedule selects a residual index, starting at zero. Delete2 keeps the
earlier of its two arguments. This replay uses only the ground data of p. 16. -/
inductive Action where
  /-- Split two applications at the indicated index. -/
  | split (i : Nat)
  /-- Delete identical terms. -/
  | close (i : Nat)
  /-- Reuse the first variable for the second. -/
  | share (i j : Nat)

/-- Replace one index and shift later names to account for the new arity. -/
def renumber (i : Nat) (grow : Bool) (p : Pat) : Pat → Pat
  | .var x => if x < i then .var x else if x = i then p else
      .var (if grow then x + 1 else x - 1)
  | .app f t => .app (renumber i grow p f) (renumber i grow p t)
  | .sym x => .sym x
  | .bot => .bot
  | .imp f t => .imp (renumber i grow p f) (renumber i grow p t)

/-- Replay a Table 3 action on a ground-input template and its ordered residual pairs.
Invalid indices, unequal joins and inapplicable actions stop the computation. -/
def act (s : Pat × Problem) : Action → Option (Pat × Problem)
  | .split i => do
    let some (.app f a, .app g b) := s.2[i]? | none
    return (renumber i true (.app (.var i) (.var (i+1))) s.1,
      s.2.take i ++ [(f,g), (a,b)] ++ s.2.drop (i+1))
  | .close i => do
    let (a,b) ← s.2[i]?
    guard (a = b)
    return (renumber i false a s.1, s.2.eraseIdx i)
  | .share i j => do
    let a ← s.2[i]?
    let b ← s.2[j]?
    guard (i < j ∧ a = b)
    return (renumber j false (.var i) s.1, s.2.eraseIdx j)

/-- Closed inputs are the lists (3,2) and (2,3). -/
@[expose] def input : Pat × Problem :=
  let two := succ (succ (.sym 0))
  let three := succ two
  (.var 0, [(cons three (cons two (.sym 3)), cons two (cons three (.sym 3)))])

/-- The first five actions produce distinct holes for the two copies of cons. -/
@[expose] def first : List Action := [.split 0, .split 1, .close 2, .split 0, .split 2]

/-- Delete2 and the subsequent sequence of eliminations and decompositions. -/
@[expose] def rest : List Action :=
  [.share 0 2, .close 0, .split 0, .close 0, .split 0, .close 0,
   .split 1, .close 1, .split 1, .close 1]

theorem sharing :
    let c := Pat.sym 2
    let two := succ (succ (.sym 0))
    let three := succ two
    let a := (three,two)
    let b := (two,three)
    let before := Pat.app (.app (.var 0) (.var 1))
      (.app (.app (.var 2) (.var 3)) (.sym 3))
    let after := Pat.app (.app (.var 0) (.var 1))
      (.app (.app (.var 0) (.var 2)) (.sym 3))
    first.foldlM act input = some (before, [(c,c),a,(c,c),b]) ∧
      (first ++ [Action.share 0 2]).foldlM act input = some (after, [(c,c),a,b]) := by
  exact ⟨rfl, rfl⟩

/-- The displayed final state, with opposite ordered pairs left distinct. -/
@[expose] def result : Pat × Problem :=
  let o := Pat.sym 0
  (cons (succ (succ (.var 0))) (cons (succ (succ (.var 1))) (.sym 3)),
    [(succ o, o), (o, succ o)])

theorem replay : (first ++ rest).foldlM act input = some result := by
  rfl

/-- Translate the template to pair keys, failing on dangling variables and logical operators. -/
def decode (l : Problem) : Pat → Option Shape
  | .var x => l[x]?.map Shape.hole
  | .app f t => do return .app (← decode l f) (← decode l t)
  | .sym c => some (.fixed (.sym c))
  | _ => none

theorem compareSchedules :
    let two := succ (succ (.sym 0))
    let three := succ two
    let p := cons three (cons two (.sym 3))
    let q := cons two (cons three (.sym 3))
    decode result.2 result.1 = some (generalize p q) := by
  simp [result, cons, succ, decode, generalize]

end Page16

namespace ConstructorModel

/-- Use finite trees as values, reserving the bottom *tag* for definedness.
Symbol 4 denotes that tag. Ordinary symbols denote distinct leaf values. -/
def trees (v : Nat → Pat) : Model Pat :=
  (v, fun i z => z = if i = 4 then .bot else .sym i,
    fun f t z => f = .bot ∨ z = .app f t)

theorem definedness (v : Nat → Pat) (i : Nat) (z : Pat) :
    den (trees v) (.app (.sym 4) (.var i)) z :=
  ⟨.bot, v i, rfl, rfl, Or.inl rfl⟩

/-- Ordinary constructor applications remain ordinary heads at the next argument. -/
theorem appValue (v : Nat → Pat) {f t a b : Pat}
    (hf : den (trees v) f = fun z => z = a)
    (ht : den (trees v) t = fun z => z = b) (ha : a ≠ .bot) :
    den (trees v) (.app f t) = fun z => z = .app a b := by
  simp only [den, hf, ht]
  funext z
  simp [trees, Model.apply, ha]

theorem constructorInj (v : Nat → Pat) {f t g u a b c e : Pat}
    (hf : den (trees v) f = fun z => z = a)
    (ht : den (trees v) t = fun z => z = b)
    (hg : den (trees v) g = fun z => z = c)
    (hu : den (trees v) u = fun z => z = e)
    (ha : a ≠ .bot) (hc : c ≠ .bot) : Separates (trees v) f t g u := by
  intro eq
  rw [appValue v hf ht ha, appValue v hg hu hc] at eq
  have he : Pat.app a b = .app c e := Eq.mp (congrFun eq (.app a b)) rfl
  obtain ⟨rfl, rfl⟩ := Pat.app.inj he
  exact ⟨hf.trans hg.symm, ht.trans hu.symm⟩

open Example3

theorem dataValue (v : Nat → Pat) {p : Pat} {head : Bool} (h : dataTerm head p) :
    ∃ a, den (trees v) p = (fun z => z = a) ∧ (head = true → a ≠ .bot) := by
  induction p generalizing head with
  | var x => exact ⟨v x, rfl, fun e => by cases (show head = false from h).symm.trans e⟩
  | sym c =>
    refine ⟨.sym c, ?_, by intro _ ne; cases ne⟩
    have hc : c ≠ 4 := h
    simp [den, Model.symbol, trees, hc]
  | bot | imp => exact False.elim h
  | app f t ih it =>
    obtain ⟨a, ha, na⟩ := ih (head := true) h.1
    obtain ⟨b, hb, _⟩ := it (head := false) h.2
    exact ⟨.app a b, appValue v ha hb (na rfl), by intro _ ne; cases ne⟩

theorem dataSep (v : Nat → Pat) : DataSep (trees v) := by
  intro f t g u hf ht hg hu
  obtain ⟨_, fval, nf⟩ := dataValue v hf
  obtain ⟨_, tval, _⟩ := dataValue v ht
  obtain ⟨_, gval, ng⟩ := dataValue v hg
  obtain ⟨_, uval, _⟩ := dataValue v hu
  exact constructorInj v fval tval gval uval (nf rfl) (ng rfl)

/-- The Figure 5 trace now works in the same model as the definedness check. -/
theorem figureWithDefinedness (v : Nat → Pat) (z : Pat) :
    (den (trees v) lhs z ∧ den (trees v) rhs z) ↔ den (trees v) lhs z ∧ holds (trees v) answer := by
  obtain ⟨a, ha, _⟩ := dataValue v (p := lhs) (head := false)
    (by simp [dataTerm, lhs, cons, succ])
  obtain ⟨b, hb, _⟩ := dataValue v (p := rhs) (head := false)
    (by simp [dataTerm, rhs, cons, succ])
  exact (conjunction _ (asDataBindings (dataSep v)) ⟨a, ha⟩ ⟨b, hb⟩ z).1

/-- The two counterexamples coexist with definedness and constructor separation.
Observe the leaf 1 when every input variable denotes leaf 0. -/
theorem bothReadings :
    let m := trees (fun _ => .sym 0)
    let z := Pat.sym 1
    let post := deleteLast 0 (.var 0) (.var 1)
    ¬ printed m (.var 0) [(0, .var 1, .var 1)] z ∧
      printed m post.1 post.2 z ∧
      ¬ (den m (.var 1) z ∨ den m (.var 1) z) ∧
      printed m (.var 1) [(1, .var 1, .var 1)] z := by
  intro m z post
  have h : z ≠ m.root 1 := by change Pat.sym 1 ≠ .sym 0; decide
  obtain ⟨before, after, _⟩ := deleteQuantifiers m 0 1 (by decide) z
  obtain ⟨_, init, bad⟩ := proseFailure m 1 z h
  exact ⟨fun e => h (before.mp e), after, bad, init⟩

end ConstructorModel

namespace Binding

open ConstructorModel

/-- Free element variables of the binder-free fragment in first-occurrence order. -/
@[expose] def names : Pat → List Nat
  | .var x => [x]
  | .sym _ | .bot => []
  | .app f t | .imp f t => (names f ++ names t).eraseDups

/-- Index an existential environment using a term's enumeration. The fallback is
the original valuation at names outside the enumeration. -/
@[expose] def lookup {D : Type} (v : Nat → D) (xs : List Nat) (env : List D) (i : Nat) : D :=
  env[xs.idxOf i]?.getD (v i)

/-- Definedness of existentially bound overlap, with explicit binding lists.
The two occurrences may read different slots of the same environment. -/
def overlap {D : Type} (m : Model D) (p q : Pat) (xs ys : List Nat) : Prop :=
  ∃ env : List D, env.length = max xs.length ys.length ∧
    ∃ z, den (revalue m (lookup m.root xs env)) p z ∧
      den (revalue m (lookup m.root ys env)) q z

/-- Section 4.4 permits the union as a common enumeration. -/
def shared {D : Type} (m : Model D) (p q : Pat) : Prop :=
  let xs := (names p ++ names q).eraseDups
  overlap m p q xs xs

/-- Separate zero-based enumerations as in HARP's experimental Unif.v.
For singleton supports there is no dependence on the order of a set fold. -/
def separate {D : Type} (m : Model D) (p q : Pat) : Prop :=
  overlap m p q (names p) (names q)

private theorem succDen (v : Nat → Pat) :
    den (trees v) (Example3.succ (.var 1)) =
      fun z => z = .app (.sym 1) (v 1) :=
  appValue v (a := .sym 1) (b := v 1) (f := .sym 1) (t := .var 1)
    rfl rfl (by intro h; cases h)

private theorem noFixedTree (a : Pat) : a ≠ .app (.sym 1) a := by
  induction a with
  | app f t _ ih =>
    intro h
    obtain ⟨rfl, eq⟩ := Pat.app.inj h
    exact ih eq
  | _ => intro h; cases h

/-- x against S y, with x and y distinct. This compares encodings.
No terminal-run premise from the unfinished HARP proof is used. -/
theorem differentSlots (v : Nat → Pat) :
    shared (trees v) (.var 0) (Example3.succ (.var 1)) ∧
    ¬ separate (trees v) (.var 0) (Example3.succ (.var 1)) := by
  constructor
  · let c := Pat.sym 0
    let sc := Pat.app (.sym 1) c
    refine ⟨[sc, c], rfl, sc, rfl, ?_⟩
    change den (trees (lookup v [0, 1] [sc, c])) (Example3.succ (.var 1)) sc
    rw [succDen]
    rfl
  · rintro ⟨env, len, z, hx, hy⟩
    change env.length = 1 at len
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
    change z = a at hx
    change den (trees (lookup v [1] [a])) (Example3.succ (.var 1)) z at hy
    rw [succDen] at hy
    change z = Pat.app (.sym 1) a at hy
    exact noFixedTree a (hx.symm.trans hy)

end Binding
end Papers.applicative_matching
