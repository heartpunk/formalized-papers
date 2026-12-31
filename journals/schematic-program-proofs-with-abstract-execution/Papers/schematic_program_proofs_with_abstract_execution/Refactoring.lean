module

/- Dominic Steinhöfel and Reiner Hähnle, Schematic Program Proofs with Abstract Execution.
Journal of Automated Reasoning 68, article 7 (2024). https://doi.org/10.1007/s10817-023-09692-0
© The Authors 2024, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
AI-assisted independent formalization. Original Lean code MIT OR Apache-2.0.
-/

public import Papers.schematic_program_proofs_with_abstract_execution.Stores

@[expose] public section

namespace Papers.schematic_program_proofs_with_abstract_execution

namespace Refactoring

variable {S E T : Type}

/-- A sequential fragment can diverge or produce a normal or abrupt completion.
Abrupt values retain the resulting state, as needed by a handler. -/
abbrev Expr (S E T : Type) := S → Option (Except E T × S)

/-- A statement has no normal payload. -/
abbrev Stmt (S E : Type) := Expr S E Unit

/-- Sequence, forwarding state and preserving abrupt exits. -/
def bind {U : Type} (p : Expr S E T) (next : T → Expr S E U) : Expr S E U := fun s =>
  match p s with
  | none => none
  | some (.error e, t) => some (.error e, t)
  | some (.ok v, t) => next v t

/-- Pure expression. -/
def ret (t : T) : Expr S E T := fun s => some (.ok t, s)

/-- Sequential composition for statements. -/
def followed (p q : Stmt S E) := bind p (fun _ => q)

/-- If with a possibly effectful, partial or throwing guard. -/
def cond (g : Expr S E Bool) (p q : Stmt S E) : Stmt S E :=
  bind g (fun b => if b then p else q)

/-- Pull a postfix out of both conditional branches. The guard can itself exit. -/
theorem commonPostfix (g : Expr S E Bool) (p q r : Stmt S E) :
    cond g (followed p r) (followed q r) = followed (cond g p q) r := by
  funext s
  unfold followed cond bind
  cases g s with
  | none => rfl
  | some t =>
    rcases t with ⟨(_ | (_ | _)), t⟩ <;> rfl

/-- Pulling out a prefix is precisely commuting the prefix and the guard. -/
theorem commonPrefix (g : Expr S E Bool) (p q r : Stmt S E)
    (slide : bind g (fun b => bind r (fun _ => ret b)) = bind r (fun _ => g)) :
    cond g (followed r p) (followed r q) = followed r (cond g p q) := by
  let select := fun b : Bool => if b then p else q
  calc
    _ = bind (bind g (fun b => bind r (fun _ => ret b))) select := by
      funext s
      simp only [cond, followed, bind]
      cases g s with
      | none => rfl
      | some t =>
        rcases t with ⟨(_ | b), t⟩
        · rfl
        · cases d : r t with
          | none => cases b <;> simp [bind, d]
          | some z =>
            rcases z with ⟨(_ | v), u⟩ <;> cases b <;> simp [bind, d, ret, select]
    _ = _ := by
      rw [slide]
      funext s
      unfold followed cond bind
      cases r s with
      | none => rfl
      | some z => rcases z with ⟨(_ | v), t⟩ <;> rfl

/-- Short-circuit disjunction, with the second test executed only after a false first test. -/
def orElseTest (g h : Expr S E Bool) := bind g (fun b => if b then ret true else h)

/-- Short-circuit conjunction. -/
def andThenTest (g h : Expr S E Bool) := bind g (fun b => if b then h else ret false)

/-- Section 5.1.3, the sequential variant. No extra purity condition on g or h. -/
theorem disjunction (g h : Expr S E Bool) (p : Stmt S E)
    (abrupt : ∀ s t, p s ≠ some (.ok (), t)) :
    followed (cond g p (ret ())) (cond h p (ret ())) =
      cond (orElseTest g h) p (ret ()) := by
  funext s
  unfold followed cond orElseTest bind
  cases g s with
  | none => rfl
  | some z =>
    rcases z with ⟨(_ | (_ | _)), t⟩
    · rfl
    · rfl
    · cases e : p t with
      | none => simp [ret, e]
      | some z =>
        rcases z with ⟨(_ | ⟨⟩), u⟩
        · simp [ret, e]
        · exact False.elim (abrupt t u e)

/-- Section 5.1.3, the nested variant. The common body may also return normally. -/
theorem conjunction (g h : Expr S E Bool) (p : Stmt S E) :
    cond g (cond h p (ret ())) (ret ()) = cond (andThenTest g h) p (ret ()) := by
  funext s
  unfold cond andThenTest bind
  cases g s with
  | none => rfl
  | some z => rcases z with ⟨(_ | (_ | _)), t⟩ <;> rfl

/-- An eager Java Boolean operator evaluates both operands, in order,
unless the first evaluation fails to complete normally. -/
def eager (op : Bool → Bool → Bool) (g h : Expr S E Bool) :=
  bind g (fun a => bind h (fun b => ret (op a b)))

/-- The second condition writes the observed bit and returns true. -/
def touch : Expr Bool Unit Bool := fun _ => some (.ok true, true)

/-- An unconditional throw, preserving the store at the time of the throw. -/
def throwNow : Stmt Bool Unit := fun s => some (.error (), s)

/-- Page 34. With an abrupt common body the sequential original skips the
second guard on a true first guard. Eager disjunction still performs its write. -/
theorem eagerOrChanges :
    let skipBody := ret (S := Bool) (E := Unit) ()
    (∀ s t, throwNow s ≠ some (.ok (), t)) ∧
    followed (cond (ret true) throwNow skipBody) (cond touch throwNow skipBody) false =
      some (.error (), false) ∧
    cond (eager (· || ·) (ret true) touch) throwNow skipBody false = some (.error (), true) :=
  ⟨fun _ _ h => (by cases h), rfl, rfl⟩

/-- Page 34. A false outer guard skips the nested test. Eager conjunction
can perform a write even when both programs complete normally. -/
theorem eagerAndChanges :
    let skipBody := ret (S := Bool) (E := Unit) ()
    cond (ret false) (cond touch throwNow skipBody) skipBody false = some (.ok (), false) ∧
    cond (eager (· && ·) (ret false) touch) throwNow skipBody false = some (.ok (), true) :=
  ⟨rfl, rfl⟩

/-- A catch-all handler. Restrict E to exceptions for this combinator. -/
def handle (p : Stmt S E) (q : E → Stmt S E) : Stmt S E := fun s =>
  match p s with
  | some (.error e, t) => q e t
  | t => t

/-- Pulling a non-throwing postfix outside the handler. -/
theorem afterCatch (p : Stmt S E) (q : E → Stmt S E) (r : Stmt S E)
    (safe : ∀ s e t, r s ≠ some (.error e, t)) :
    handle (followed p r) (fun e => followed (q e) r) = followed (handle p q) r := by
  funext s
  simp only [followed, handle, bind]
  cases p s with
  | none => rfl
  | some z =>
    rcases z with ⟨(_ | _), t⟩
    · rfl
    · dsimp only
      cases h : r t with
      | none => rfl
      | some z =>
        rcases z with ⟨(e | _), u⟩
        · exact False.elim (safe t e u h)
        · rfl

/-- Figure 6. The intermediate assignment is performed before attempting division. -/
def originalAverage (_error sum n : Int) : Int :=
  let avg := sum
  if n = 0 then avg else avg.tdiv n

/-- After method extraction, assignment to the caller occurs only on success. -/
def extractedAverage (error sum n : Int) : Int :=
  if n = 0 then error else sum.tdiv n

theorem emptyAverage (error : Int) (distinct : error ≠ 0) :
    originalAverage error 0 0 ≠ extractedAverage error 0 0 := by
  simpa [originalAverage, extractedAverage] using Ne.symm distinct

/-- Listing 6 returns the input in the fallback branch. -/
def originalReturn (i : Int) := if i = 0 then 1 else if i = 1 then 0 else i

/-- The extracted method of Listing 7 lacks this fallback. -/
def extractedReturn (i : Int) : Option Int :=
  if i = 0 then some 1 else if i = 1 then some 0 else none

theorem missingReturn (i : Int) (h : i ≠ 0) (g : i ≠ 1) :
    extractedReturn i = none ∧ originalReturn i = i := by
  simp [extractedReturn, originalReturn, h, g]

/-- Replace Exception with Test, p. 36. A may write just the first cell before
throwing. B reads that cell and writes only the second (relevant) cell. -/
def changeThenThrow : Stmt (Bool × Bool) Unit :=
  fun s => some (.error (), true, s.2)

/-- The handler normally copies the first bit to the second. -/
def copy : Stmt (Bool × Bool) Unit := fun s => some (.ok (), s.1, s.1)

/-- Both programs terminate, writes are disjoint, the handler is normal, and the
exception test is exact. The stated first sufficient condition misses a read dependency. -/
theorem exceptionTestFails :
    handle changeThenThrow (fun _ => copy) (false, false) = some (.ok (), true, true) ∧
    (if true then copy else changeThenThrow) (false, false) = some (.ok (), false, false) :=
  ⟨rfl, rfl⟩

/-- Reset all locations the throwing fragment may change before executing the handler. -/
def reset {L V : Type} (r : Region L) (defaults : Store L V)
    (q : Stmt (Store L V) E) : Stmt (Store L V) E := fun s => q (anon s r defaults)

/-- The proposed reset prefix neutralizes the protected writes in the exception branch. -/
theorem withReset {L V : Type} (r : Region L) (defaults : Store L V)
    (p : Stmt (Store L V) E) (q : E → Stmt (Store L V) E) (s t : Store L V) (e : E)
    (h : p s = some (.error e, t)) (fr : ∀ l, r l = false → t l = s l) :
    handle p (fun a => reset r defaults (q a)) s = reset r defaults (q e) s := by
  have eq : anon t r defaults = anon s r defaults := by
    funext l
    cases hr : r l with
    | false => simp [anon, hr, fr l hr]
    | true => simp [anon, hr]
  simp [handle, h, reset, eq]

/-- A pure throw test is exact even on diverging computations. -/
def ExactTest (p : Stmt S E) (test : S → Bool) : Prop :=
  ∀ s, test s = true ↔ ∃ e t, p s = some (.error e, t)

/-- The else branch runs P unchanged whenever the test rules out a throw. -/
theorem elseBranch {p : Stmt S E} {test : S → Bool} (exactTest : ExactTest p test)
    (q : E → Stmt S E) {s : S} (h : test s = false) :
    handle p q s = p s := by
  unfold handle
  cases r : p s with
  | none => rfl
  | some z =>
    rcases z with ⟨(e | _), t⟩
    · exact False.elim (Bool.false_ne_true (h.symm.trans ((exactTest s).mpr ⟨e, t, r⟩)))
    · rfl

/-- Whole p. 36 transformation. The same Q must be in scope outside catch,
so this branch has no access to the catch-local parameter. -/
theorem resetTest {L V : Type} (r : Region L) (defaults : Store L V)
    (p q : Stmt (Store L V) E) (test : Store L V → Bool) (precise : ExactTest p test)
    (frame : ∀ s e t, p s = some (.error e, t) → ∀ l, r l = false → t l = s l) :
    handle p (fun _ => reset r defaults q) =
      cond (fun s => some (.ok (!test s), s)) p (reset r defaults q) := by
  funext s
  cases h : test s with
  | false => simpa [cond, bind, h] using elseBranch precise (fun _ => reset r defaults q) h
  | true =>
    obtain ⟨e, t, he⟩ := (precise s).mp h
    simpa [cond, bind, h] using withReset r defaults p (fun _ => q) s t e he (frame s e t he)

/-- The protected fragment flips the first bit and throws. -/
def flipThrow : Stmt (Store Bool Bool) Unit :=
  fun s => some (.error (), applyPatch (write false (!s false)) s)

/-- The handler copies the first bit into the observed second bit. -/
def copyCell : Stmt (Store Bool Bool) Unit :=
  fun s => some (.ok (), applyPatch (write true (s false)) s)

/-- Observe the second cell of the poststate, including on exceptions. -/
def observed (v : Option (Except Unit Unit × Store Bool Bool)) : Option Bool :=
  v.map (fun t => t.2 true)

/-- Inserting a reset into the original handler is itself an edit. No default
that is independent of the first cell can preserve this program on all inputs,
even if the default is allowed to depend on the other cell. -/
theorem resetInsertionChanges (d : Store Bool Bool → Store Bool Bool)
    (indep : ∀ s t, s true = t true → d s false = d t false) :
    let prefixed : Stmt (Store Bool Bool) Unit := fun s => reset (!·) (d s) copyCell s
    ∃ s, observed (handle flipThrow (fun _ => copyCell) s) ≠
      observed (handle flipThrow (fun _ => prefixed) s) ∧
      observed (handle flipThrow (fun _ => prefixed) s) = observed (prefixed s) := by
  let zero := fun _ : Bool => false
  let s := fun i : Bool => if i then false else d zero false
  let t := applyPatch (write false (!s false)) s
  refine ⟨s, ?_, ?_⟩
  · change some (!d zero false) ≠ some (d t false)
    rw [indep t zero rfl]
    cases d zero false <;> decide
  · change some (d t false) = some (d s false)
    rw [indep t s rfl]

/-- A second sufficient case. Both writes avoid the observed locations and the
handler terminates normally on both inputs. -/
theorem noRelevantEffects {L V : Type} (r : Region L) (s t : Store L V)
    (q : Store L V → Store L V) (pFrame : Agree r t s)
    (qFrame : ∀ u, Agree r (q u) u) : value r (q t) = value r (q s) :=
  (agree_iff.mp (qFrame t)).trans ((agree_iff.mp pFrame).trans (agree_iff.mp (qFrame s)).symm)

/-- Retain the entire exit status and observe the specified memory. -/
def observeExit {L V : Type} (r : Region L) (p : Stmt (Store L V) E) (s : Store L V) :=
  (p s).map fun t => (t.1, value r t.2)

/-- Page 36's second sufficient case, including the nonexceptional branch.
Q completes normally on every input. Its frame avoids all relevant locations. -/
theorem irrelevantTest {L V : Type} (r : Region L) (p : Stmt (Store L V) E)
    (q : Store L V → Store L V) (test : Store L V → Bool) (precise : ExactTest p test)
    (pFrame : ∀ s e t, p s = some (.error e, t) → Agree r t s)
    (qFrame : ∀ u, Agree r (q u) u) :
    let runQ : Stmt (Store L V) E := fun s => some (.ok (), q s)
    observeExit r (handle p (fun _ => runQ)) =
      observeExit r (cond (fun s => some (.ok (!test s), s)) p runQ) := by
  intro runQ
  funext s
  unfold observeExit
  cases h : test s with
  | false =>
    rw [elseBranch precise _ h]
    simp [cond, bind, h]
  | true =>
    obtain ⟨e, t, he⟩ := (precise s).mp h
    have same := noRelevantEffects r s t q (pFrame _ _ _ he) qFrame
    simp [handle, he, cond, bind, h, runQ, same]

/-- A catch parameter really can affect Q. A test alone supplies no object
to a handler using that parameter, even when P writes no locations. -/
theorem payloadMatters :
    let p : Stmt Bool Bool := fun s => some (.error true, s)
    let q : Bool → Stmt Bool Bool := fun e _ => some (.ok (), e)
    handle p q false = some (.ok (), true) ∧
      cond (ret false) p (q false) false = some (.ok (), false) := ⟨rfl, rfl⟩

/-- The rule for sequential refinement on p. 40. -/
theorem hoare (p q : Stmt S E) (pre mid post : S → Prop)
    (left : ∀ s u, pre s → p s = some (.ok (), u) → mid u)
    (right : ∀ u t, mid u → q u = some (.ok (), t) → post t)
    (s t : S) (h : pre s) (done : followed p q s = some (.ok (), t)) : post t := by
  unfold followed bind at done
  cases e : p s with
  | none => simp [e] at done
  | some z =>
    rcases z with ⟨(_ | ⟨⟩), u⟩
    · simp [e] at done
    · rw [e] at done
      exact right u t (left s u h e) done

end Refactoring

end Papers.schematic_program_proofs_with_abstract_execution
