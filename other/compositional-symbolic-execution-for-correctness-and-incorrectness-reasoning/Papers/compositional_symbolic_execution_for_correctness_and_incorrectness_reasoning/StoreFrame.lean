module

/- Source paper attribution (adapted work):
Andreas Lööw, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun, Caroline Cronjäger,
Petar Maksimović and Philippa Gardner, “Compositional Symbolic Execution for Correctness
and Incorrectness Reasoning”, ECOOP 2024. https://doi.org/10.4230/LIPIcs.ECOOP.2024.25
See also the authors’ extended version, https://arxiv.org/abs/2407.10838v2.
Both PDFs carry CC BY 4.0 notices (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties. No endorsement is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
SPDX-License-Identifier: MIT OR Apache-2.0
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.FrameOX
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Testing

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace StoreFrame

open Core

/-- Extended §3, p. 25:10. Stores may overlap where their values agree. -/
@[expose] def Union (s f u : Store) : Prop :=
  ∀ x, (f x = none ∧ u x = s x) ∨ (u x = f x ∧ (s x = none ∨ s x = f x))

/-- Composition of full states uses disjointness only for the heaps. -/
@[expose] def Compose (s f u : State) : Prop :=
  Union s.sto f.sto u.sto ∧ Join s.heap f.heap u.heap

/-- Caller variables potentially assigned by a command, excluding the
separately reserved diagnostic slot. Callee locals have private scope. -/
@[expose] def writes : Cmd → List String
  | .atom (.assign x _) | .atom (.nondet x) | .atom (.lookup x _)
  | .atom (.new x _) | .atom (.sym x) | .call x _ _ => [x]
  | .atom _ => []
  | .seq a b | .branch _ a b => writes a ++ writes b

/-- Extended Appendix A, p. 25:33. Reserve err even for an implicit diagnostic. -/
@[expose] def Unmodified (f : Store) (c : Cmd) : Prop :=
  f "err" = none ∧ ∀ x ∈ writes c, f x = none

/-- Every variable used by the command has an initial binding. -/
@[expose] def Covered (s : Store) (c : Cmd) : Prop :=
  ∀ x ∈ c.pv, s x ≠ none

/-- UX of Lemma A.1, with a frame that excludes even the error slot.
The displayed UX implication omits the OX variable-coverage hypothesis. -/
@[expose] def PrintedUX (p : Policy) : Prop :=
  ∀ (γ : Core.Context) (c : Cmd) (s t f u : State) (o : Outcome),
    Run p γ c s o t → o ≠ .miss → Unmodified f.sto c → Compose t f u →
    ∃ v, Compose s f v ∧ Run p γ c v o u

/-- An unbound read fails. Adding just the missing binding makes the same
assignment succeed. No heap, function calls or reserved-name overlap occur. -/
theorem gap (p : Policy) : ¬ PrintedUX p := by
  let s : State := ⟨fun _ => none, empty⟩
  let f := put s "y" .null
  let c := Cmd.atom (.assign "x" (.var "y"))
  let v := evalError (.var "y")
  have step : Run p (fun _ => none) c s .err (put s "err" v) := .atom (w := .null) rfl
  have free : Unmodified f.sto c := by
    refine ⟨rfl, ?_⟩
    intro x hx
    have eq : x = "x" := by simpa [c, writes] using hx
    subst x
    rfl
  have joined : Compose (put s "err" v) f (put f "err" v) := by
    refine ⟨?_, right_unit _⟩
    intro x
    by_cases h : x = "y"
    · subst x
      exact .inr ⟨rfl, .inl rfl⟩
    · exact .inl ⟨by simp [f, put, s, h], by simp [f, put, s, h]⟩
  intro ux
  obtain ⟨a, j, run⟩ := ux _ _ _ _ _ _ _ step (by decide) free joined
  have y : a.sto "y" = some .null := by
    rcases j.1 "y" with ⟨impossible, _⟩ | ⟨eq, _⟩
    · cases impossible
    · exact eq
  unfold c at run
  cases run with
  | atom h => simp [Atom.step, Expr.eval, y] at h

private def patch (f b s : Store) : Store := fun x =>
  match f x with
  | none => s x
  | some _ => b x

private def changeStore (f b : Store) (s : State) : State := ⟨patch f b s.sto, s.heap⟩

private def Fixed (f a s : Store) : Prop := ∀ x, f x ≠ none → s x = a x

private def Agree (f a b : Store) (xs : List String) : Prop :=
  ∀ x ∈ xs, f x ≠ none → a x = b x

variable {a b f : Store} {s t : State} {o : Outcome} {p : Policy} {γ : Core.Context}

private theorem splitAgree {xs ys : List String} (h : Agree f a b (xs ++ ys)) :
    Agree f a b xs ∧ Agree f a b ys :=
  ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩

private theorem eval {e : Expr} (ok : Fixed f a s.sto) (agree : Agree f a b e.pv) :
    e.eval (changeStore f b s).sto = e.eval s.sto := by
  induction e with
  | lit => rfl
  | var x =>
    simp only [Expr.eval, changeStore, patch]
    cases h : f x with
    | none => rfl
    | some v =>
      have ne : f x ≠ none := by simp [h]
      exact ((ok x ne).trans (agree x List.mem_cons_self ne)).symm
  | binary op e d ih jh =>
    rw [Expr.eval, Expr.eval, ih (splitAgree agree).1, jh (splitAgree agree).2]

private theorem putFixed {x : String} (v : Val) (ok : Fixed f a s.sto)
    (free : f x = none) : Fixed f a (put s x v).sto := by
  intro y hy
  have ne : y ≠ x := fun h => hy (h ▸ free)
  simpa [put, ne] using ok y hy

private theorem changePut {x : String} (s : State) (b : Store) (v : Val) (free : f x = none) :
    changeStore f b (put s x v) = put (changeStore f b s) x v := by
  unfold changeStore put
  congr 1
  funext y
  by_cases h : y = x
  · subst y
    simp [patch, free]
  · simp [patch, h]

private theorem allocChange {i n : Nat} (b : Store) (ok : Fixed f a s.sto)
    (h : alloc s i n = some t) :
    Fixed f a t.sto ∧ alloc (changeStore f b s) i n = some (changeStore f b t) := by
  induction n generalizing t with
  | zero => cases h; exact ⟨ok, rfl⟩
  | succ n ih =>
    simp only [alloc, bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, eq⟩ := h
    obtain ⟨hu', run⟩ := ih hu
    split at eq
    · rename_i free
      cases eq
      exact ⟨hu', by rw [alloc, run]; simp [changeStore, free, setCell]⟩
    · cases eq

private theorem accessChange {e : Expr} {tag : String}
    {k k' : Nat → Val → Outcome × State}
    (ok : Fixed f a s.sto) (free : f "err" = none) (ag : Agree f a b e.pv)
    (step : access s e tag k = (o, t))
    (next : ∀ n v, k n v = (o, t) → Fixed f a t.sto ∧ k' n v = (o, changeStore f b t)) :
    Fixed f a t.sto ∧ access (changeStore f b s) e tag k' = (o, changeStore f b t) := by
  simp only [access, eval ok ag, show (changeStore f b s).heap = s.heap from rfl] at step ⊢
  split at step
  · cases step
    exact ⟨putFixed _ ok free, by simp only [fail, changePut _ _ _ free]⟩
  · rename_i n _
    cases he : s.heap n with
    | none =>
      rw [he] at step
      cases step
      exact ⟨putFixed _ ok free, by simp only [changePut _ _ _ free]⟩
    | some cell =>
      rw [he] at step
      cases cell with
      | freed =>
        cases step
        exact ⟨putFixed _ ok free, by simp only [fail, changePut _ _ _ free]⟩
      | live v => exact next n v step
  · cases step
    exact ⟨putFixed _ ok free, by simp only [fail, changePut _ _ _ free]⟩

private theorem atomChange {u : Atom} {w : Val} (ok : Fixed f a s.sto)
    (free : Unmodified f (.atom u)) (ag : Agree f a b u.pv)
    (step : u.step .repaired s w = some (o, t)) :
    Fixed f a t.sto ∧ u.step .repaired (changeStore f b s) w = some (o, changeStore f b t) := by
  have err := free.1
  cases u with
  | skip => cases step; exact ⟨ok, rfl⟩
  | sym x | nondet x =>
    have hx := free.2 x List.mem_cons_self
    cases w <;> cases step <;> exact ⟨putFixed _ ok hx, by rw [changePut _ _ _ hx]; rfl⟩
  | assign x e =>
    have hx := free.2 x List.mem_cons_self
    have he : Agree f a b e.pv := fun y hy => ag y (List.mem_cons_of_mem _ hy)
    rw [Atom.step, eval ok he]
    cases h : e.eval s.sto <;> simp only [Atom.step, h] at step <;> cases step
    · exact ⟨putFixed _ ok err, by simp only [fail, changePut _ _ _ err]⟩
    · exact ⟨putFixed _ ok hx, by simp only [changePut _ _ _ hx]⟩
  | error e =>
    rw [Atom.step, eval ok (e := e) ag]
    cases h : e.eval s.sto <;> simp only [Atom.step, h] at step <;> cases step <;>
      exact ⟨putFixed _ ok err, by simp only [fail, changePut _ _ _ err]⟩
  | assumeE e | assertE e =>
    rw [Atom.step, eval ok (e := e) ag]
    cases h : e.eval s.sto with
    | none =>
      simp only [Atom.step, h] at step
      cases step
      exact ⟨putFixed _ ok err, by simp only [fail, changePut _ _ _ err]⟩
    | some v =>
      cases v with
      | bool d =>
        cases d <;> simp only [Atom.step, h] at step <;> cases step
        all_goals first | exact ⟨ok, rfl⟩ | exact ⟨putFixed _ ok err, by rw [changePut _ _ _ err]⟩
      | _ => simp [Atom.step, h] at step
  | new x n =>
    have hx := free.2 x List.mem_cons_self
    cases w with
    | nat i =>
      simp only [Atom.step, Option.map_eq_some_iff] at step
      obtain ⟨u, hu, eq⟩ := step
      cases eq
      obtain ⟨fixed, run⟩ := allocChange b ok hu
      exact ⟨putFixed _ fixed hx, by rw [Atom.step, run, changePut _ _ _ hx]; rfl⟩
    | _ => cases step
  | lookup x e =>
    have hx := free.2 x List.mem_cons_self
    have he : Agree f a b e.pv := fun y hy => ag y (List.mem_cons_of_mem _ hy)
    simp only [Atom.step, Option.some.injEq] at step ⊢
    apply accessChange ok err he step
    intro n v eq
    cases eq
    exact ⟨putFixed _ ok hx, by rw [changePut _ _ _ hx]⟩
  | free e =>
    simp only [Atom.step, Option.some.injEq] at step ⊢
    apply accessChange ok err (e := e) ag step
    intro n v eq
    cases eq
    exact ⟨ok, rfl⟩
  | mutate e rhs =>
    have he := splitAgree (xs := e.pv) (ys := rhs.pv) ag
    simp only [Atom.step, Option.some.injEq] at step ⊢
    apply accessChange ok err he.1 step
    intro n v eq
    rw [eval ok he.2]
    cases h : rhs.eval s.sto <;> rw [h] at eq <;> cases eq
    · exact ⟨putFixed _ ok err, by simp only [fail, changePut _ _ _ err]⟩
    · exact ⟨ok, rfl⟩

private theorem enterChange {args : List Expr} {x name : String}
    (ok : Fixed f a s.sto) (ag : Agree f a b (Cmd.call x name args).pv) :
    enter γ name args (changeStore f b s) = enter γ name args s := by
  have aux : Agree f a b (args.flatMap Expr.pv) := fun y hy => ag y (List.mem_cons_of_mem _ hy)
  have eq : arguments (changeStore f b s).sto args = arguments s.sto args := by
    clear ag
    induction args with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons] at aux
      rw [arguments, arguments, eval ok (splitAgree aux).1, ih (splitAgree aux).2]
  rw [enter, enter, eq]
  rfl

private theorem leaveChange {x : String} {d : Impl} {u : State} {r : Outcome}
    (ok : Fixed f a s.sto) (hx : f x = none) (err : f "err" = none)
    (h : leave p x d s o u = (r, t)) (b : Store) :
    Fixed f a t.sto ∧ leave p x d (changeStore f b s) o u = (r, changeStore f b t) := by
  cases o with
  | ok =>
    cases e : d.result.eval u.sto <;> simp only [leave, e] at h ⊢ <;> cases h
    · refine ⟨putFixed _ (s := ⟨s.sto, u.heap⟩) ok err, ?_⟩
      rw [fail, changePut _ _ _ err]
      rfl
    · refine ⟨putFixed _ (s := ⟨s.sto, u.heap⟩) ok hx, ?_⟩
      rw [changePut _ _ _ hx]
      rfl
  | err | miss | abort =>
    cases h
    constructor
    · intro y hy
      have ne : y ≠ "err" := fun e => hy (e ▸ err)
      simp only [ite_eq_right ne]
      exact ok y hy
    · simp only [leave, changeStore, Prod.mk.injEq, State.mk.injEq, and_true, true_and]
      funext y
      by_cases e : y = "err"
      · subst y
        simp [patch, err]
      · simp [patch, e]

private theorem runChange {c : Cmd} (run : Run p γ c s o t)
    (ok : Fixed f a s.sto) (free : Unmodified f c) (ag : Agree f a b c.pv) :
    Fixed f a t.sto ∧ Run p γ c (changeStore f b s) o (changeStore f b t) := by
  induction run with
  | atom step =>
    obtain ⟨fix, go⟩ := atomChange ok free ag step
    exact ⟨fix, .atom go⟩
  | next _ _ ih jh =>
    obtain ⟨mid, first⟩ := ih ok
      ⟨free.1, fun x hx => free.2 x (List.mem_append_left _ hx)⟩ (splitAgree ag).1
    obtain ⟨last, second⟩ := jh mid
      ⟨free.1, fun x hx => free.2 x (List.mem_append_right _ hx)⟩ (splitAgree ag).2
    exact ⟨last, .next first second⟩
  | stop ne _ ih =>
    obtain ⟨fix, first⟩ := ih ok
      ⟨free.1, fun x hx => free.2 x (List.mem_append_left _ hx)⟩ (splitAgree ag).1
    exact ⟨fix, .stop ne first⟩
  | @branch l r e s t o v cond _ ih =>
    have testEq : test e (changeStore f b s) = .ok v := by
      rw [test, eval ok (splitAgree (splitAgree ag).1).1]
      exact cond
    have hf : Unmodified f (if v then l else r) := by
      cases v
      · exact ⟨free.1, fun x hx => free.2 x (List.mem_append_right _ hx)⟩
      · exact ⟨free.1, fun x hx => free.2 x (List.mem_append_left _ hx)⟩
    have ha : Agree f a b (if v then l else r).pv := by
      cases v
      · exact (splitAgree ag).2
      · exact (splitAgree (splitAgree ag).1).2
    obtain ⟨fix, go⟩ := ih ok hf ha
    exact ⟨fix, .branch testEq go⟩
  | badTest cond =>
    refine ⟨putFixed _ ok free.1, ?_⟩
    rw [changePut _ _ _ free.1]
    apply Run.badTest
    rw [test, eval ok (splitAgree (splitAgree ag).1).1]
    exact cond
  | badCall cond =>
    refine ⟨putFixed _ ok free.1, ?_⟩
    rw [changePut _ _ _ free.1]
    exact .badCall ((enterChange ok ag).trans cond)
  | @call x name args s t u z o r d enterEq body exitEq _ =>
    obtain ⟨fix, go⟩ := leaveChange ok (free.2 x List.mem_cons_self) free.1 exitEq b
    exact ⟨fix, .call ((enterChange ok ag).trans enterEq) body go⟩

private theorem onFrame (j : Union a f b) {x : String} (hx : f x ≠ none) :
    b x = f x ∧ (a x = none ∨ a x = f x) := (j x).resolve_left (fun h => hx h.1)

private theorem offFrame (j : Union a f b) {x : String} (hx : f x = none) :
    b x = a x := by
  rcases j x with h | ⟨hb, ha⟩
  · exact h.2
  · exact hb.trans (ha.elim (fun e => e.trans hx.symm) id).symm

private theorem patchEq (j : Union a f b) : patch f a b = a ∧ patch f b a = b := by
  constructor <;> funext x <;> unfold patch <;> cases h : f x
  · exact offFrame j h
  · rfl
  · exact (offFrame j h).symm
  · rfl

/-- A frame may contain a variable mentioned by the program, but cannot
supply an otherwise missing binding for such a variable. -/
@[expose] def Safe (s f : Store) (c : Cmd) : Prop :=
  ∀ x ∈ c.pv, f x ≠ none → s x ≠ none

variable {c : Cmd} {u v : State}

/-- Lemma A.1, OX, on the heap-preserving call convention. Variables may
overlap. The smaller execution either misses or reconstitutes the full result. -/
theorem ox (run : Run .repaired γ c u o t) (j : Compose s v u)
    (cover : Covered s.sto c) (free : Unmodified v.sto c) :
    (∃ z, Run .repaired γ c s .miss z) ∨
      ∃ z, Run .repaired γ c s o z ∧ Compose z v t := by
  have ag : Agree v.sto u.sto s.sto c.pv := by
    intro x hx h
    obtain ⟨eq, ha⟩ := onFrame j.1 h
    exact eq.trans (ha.resolve_left (cover x hx)).symm
  have start : changeStore v.sto s.sto ⟨u.sto, s.heap⟩ = s := by
    simp only [changeStore, (patchEq j.1).1]
  rcases Frame.run_small run j.2 with ⟨z, miss⟩ | ⟨k, go, split⟩
  · obtain ⟨_, small⟩ := runChange miss (fun _ _ => rfl) free ag
    rw [start] at small
    exact .inl ⟨_, small⟩
  · obtain ⟨fixed, small⟩ := runChange go (fun _ _ => rfl) free ag
    rw [start] at small
    refine .inr ⟨_, small, ?_, split⟩
    intro x
    cases h : v.sto x with
    | none => exact .inl ⟨rfl, by simp [changeStore, patch, h]⟩
    | some w =>
      have ne : v.sto x ≠ none := by simp [h]
      obtain ⟨eq, ha⟩ := onFrame j.1 ne
      exact .inr ⟨(fixed x ne).trans (eq.trans h), by simpa [changeStore, patch, h] using ha⟩

/-- A.5, Lemma A.1, corrected UX. Only frame-provided names that occur
in the program must already be present. The result includes the existence
of the input composition, derived from the output composition. -/
theorem ux (run : Run .repaired γ c s o t) (done : o ≠ .miss)
    (free : Unmodified v.sto c) (j : Compose t v u) (safe : Safe s.sto v.sto c) :
    ∃ z, Compose s v z ∧ Run .repaired γ c z o u := by
  have fixed : Fixed v.sto s.sto t.sto :=
    (runChange run (fun _ _ => rfl) free (b := s.sto) (a := s.sto) (fun _ _ _ => rfl)).1
  have ag : Agree v.sto s.sto u.sto c.pv := by
    intro x hx h
    obtain ⟨eq, ha⟩ := onFrame j.1 h
    rw [fixed x h] at ha
    exact (ha.resolve_left (safe x hx h)).trans eq.symm
  obtain ⟨k, split, go⟩ := Frame.run_back run done j.2
  obtain ⟨_, large⟩ := runChange go (fun _ _ => rfl) free ag
  have finish : changeStore v.sto u.sto ⟨t.sto, u.heap⟩ = u := by
    simp only [changeStore, (patchEq j.1).2]
  rw [finish] at large
  refine ⟨_, ⟨?_, split⟩, large⟩
  intro x
  cases h : v.sto x with
  | none => exact .inl ⟨rfl, by simp [changeStore, patch, h]⟩
  | some w =>
    have ne : v.sto x ≠ none := by simp [h]
    obtain ⟨eq, ha⟩ := onFrame j.1 ne
    rw [fixed x ne] at ha
    exact .inr ⟨by simpa [changeStore, patch, h] using eq, by simpa [h] using ha⟩

/-- Coverage from the printed OX rule suffices for every possible store frame. -/
theorem Covered.safe (h : Covered a c) (frame : Store) : Safe a frame c :=
  fun x occurs _ => h x occurs

/-- A.5, Lemma A.1 with the same variable coverage premise on both sides. -/
theorem ux_of_covered (run : Run .repaired γ c s o t) (done : o ≠ .miss)
    (cover : Covered s.sto c) (free : Unmodified v.sto c) (j : Compose t v u) :
    ∃ z, Compose s v z ∧ Run .repaired γ c z o u :=
  ux run done free j (cover.safe v.sto)

end StoreFrame
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
