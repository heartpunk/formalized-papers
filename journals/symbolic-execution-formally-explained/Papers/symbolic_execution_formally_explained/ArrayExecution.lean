module

/- Source paper attribution (adapted work):
Frank S. de Boer and Marcello Bonsangue, “Symbolic execution formally explained”,
Formal Aspects of Computing 33, 617–636 (2021). https://doi.org/10.1007/s00165-020-00527-y
The source is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
and provided without warranties. This AI-assisted Lean 4 adaptation formalizes symbolic
execution and its correspondence results. No endorsement by the authors is implied.
See README.md for attribution and notices.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Original contributions are dual-licensed MIT OR Apache-2.0.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.symbolic_execution_formally_explained.ArrayPass
public import Papers.symbolic_execution_formally_explained.ReceiverCheck

/-! # Execution of the explicit field-array algorithm (§4.1, p. 634)

Evaluate translated expressions in a base heap with the chosen allocations
but without the program writes. Reserve the right to change unused variables
and dead cells for future allocations. In particular the *strict* old-array
arm of a read must be defined even at a newly allocated identity.
-/

public section

namespace Papers.symbolic_execution_formally_explained.Heap.ArrayPass

private def Agrees (b B : State) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, B.vars x = b.vars x) ∧
    ∀ o ∈ b.live, ∀ f, B.fields o f = b.fields o f

private def cell (B t : State) (o : Obj) (f : Nat) : Value :=
  if o ∈ t.live then t.fields o f else B.fields o f

private def Reads (B t : State) (f : Nat) (a : Arr) : Prop :=
  ∀ j : Term, (read j a).eval B = (j.eval B).bind fun v =>
    match v with
    | .ref o => some (cell B t o f)
    | _ => none

private structure Models (b B t : State) (e : Env) : Prop where
  consistent : Consistent t
  live : b.live = t.live
  vars : ∀ x, B.vars x = b.vars x → (e.vars x).eval B = some (t.vars x)
  arrays : ∀ f, Reads B t f (e.arrays f)

variable {b B t u : State} {e : Env} {x c : Nat} {o : Obj} {h : Location} {v : Term}

private theorem Models.eval (g : Models b B t e) (w : Term)
    (ok : ∀ y ∈ w.names, B.vars y = b.vars y) :
    (translate e w).eval B = w.eval t := by
  induction w with
  | var y => exact g.vars _ (ok y (by simp [Term.names]))
  | read a f ih =>
    rw [translate, g.arrays, Term.eval, ih ok]
    cases r : a.eval t with
    | none => rfl
    | some z =>
      cases z with
      | ref p => simp [cell, eval_valid g.consistent _ r p rfl, State.read]
      | _ => rfl
  | app p args ih =>
    rw [translate, Term.eval, Term.eval]
    apply congrArg p.apply
    funext i
    exact ih i fun y hy => ok y (by
      rw [Term.names, List.mem_flatten]
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hy⟩)
  | _ => simp_all [translate, Term.eval, Term.names]

private theorem written {f : Nat} {a : Arr} {i w : Term} {z : Value}
    (old : Reads B t f a) (hi : i.eval B = some (.ref o)) (hw : w.eval B = some z)
    (cells : ∀ p, cell B u p f = if p = o then z else cell B t p f) :
    Reads B u f (.write a i w) := by
  intro j
  rw [read]
  split
  · rename_i eq
    have ij : i = j := by cases i <;> cases j <;> simp_all only [same, beq_iff_eq,
      Bool.false_eq_true]
    rw [← ij, hi, hw]
    simp [cells]
  · rw [Term.eval, Term.eval, hi, hw, old]
    cases j.eval B with
    | none => rfl
    | some q =>
      cases q with
      | ref p =>
        by_cases hp : p = o <;> simp [select, Value.asBool, cells, hp, Ne.symm, eq_comm]
      | _ => rfl

private theorem Models.assign_step (g : Models b B t e)
    (ah : ∀ y ∈ h.term.names, B.vars y = b.vars y)
    (av : ∀ y ∈ v.names, B.vars y = b.vars y) (step : Assign t h v u) :
    Models b B u (assign e h v) := by
  have hc := assign_consistent step g.consistent
  cases step with
  | @var y _ z hv =>
    refine ⟨hc, g.live, ?_, g.arrays⟩
    intro k hk
    by_cases ky : k = y
    · simp [assign, State.setVar, ky, g.eval _ av, hv]
    · simp [assign, State.setVar, ky, g.vars k hk]
  | @field a f _ p z ha hv =>
    refine ⟨hc, g.live, g.vars, ?_⟩
    intro k
    by_cases kf : k = f
    · subst k
      simp only [assign, ↓reduceIte]
      apply written (g.arrays f) ((g.eval a ah).trans ha) ((g.eval _ av).trans hv)
      intro q
      by_cases qp : q = p
      · simp [cell, State.setField, qp, eval_valid g.consistent _ ha p rfl]
      · simp [cell, State.setField, qp]
    · intro j
      simp only [assign, ite_eq_right kf, g.arrays k j]
      simp [cell, State.setField, kf]

private theorem Models.allocate (g : Models b B t e)
    (hx : B.vars x = .ref o) (ho : o ∉ t.live) (nil : ∀ f, B.fields o f = .nil) :
    Models (b.alloc x o) B (t.alloc x o) (bindName e x) := by
  refine ⟨alloc_consistent g.consistent _ _, by simp [State.alloc, g.live], ?_, ?_⟩
  · intro y hy
    by_cases yx : y = x
    · simp [yx, Term.eval, State.alloc, hx]
    · simp [yx, State.alloc, g.vars y (by simpa [State.alloc, yx] using hy)]
  · intro f j
    have sameCell : ∀ p, cell B (t.alloc x o) p f = cell B t p f := by
      intro p
      by_cases po : p = o <;> simp [cell, State.alloc, po, nil, ho]
    simp only [sameCell]
    exact g.arrays f j

private theorem Models.init (g : Models b B t e) (fs : List Nat)
    (hx : B.vars x = .ref o) (nil : ∀ f, cell B t o f = .nil) :
    Models b B t (initArrays x fs e) := by
  refine ⟨g.consistent, g.live, g.vars, ?_⟩
  intro f
  suffices ∀ a : Arr, Reads B t f a →
      Reads B t f (fs.foldl (fun d k => if f = k then d.write (.var x) .nil else d) a)
      from this _ (g.arrays f)
  induction fs with
  | nil => exact fun _ old => old
  | cons k ks ih =>
    intro a old
    rw [List.foldl_cons]
    apply ih
    split
    · apply written (i := .var x) (w := .nil) old (congrArg some hx) rfl
      intro p
      split
      · subst p; exact nil f
      · rfl
    · exact old

private theorem untouched (w : Term) (fresh : x ∉ w.names) :
    NewSub .checked x w w := by
  induction w with
  | nil => exact .nil
  | bool _ => exact .bool _
  | var y => exact .var (by simpa [Term.names, eq_comm] using fresh)
  | read _ _ ih => exact .read _ (ih fresh)
  | neg _ ih => exact .neg (ih fresh)
  | app _ args ih =>
    apply NewSub.app
    intro i
    exact ih i fun mem => fresh (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, mem⟩)
  | eq _ _ ia ib | conj _ _ ia ib =>
    simp only [Term.names, List.mem_append, not_or] at fresh
    first | exact .eq (ia fresh.1) (ib fresh.2) | exact .conj (ia fresh.1) (ib fresh.2)
  | ite _ _ _ ig ia ib =>
    simp only [Term.names, List.mem_append, not_or] at fresh
    exact .ite (ig fresh.1.1) (ia fresh.1.2) (ib fresh.2)

/-- Writes to the source destination cannot target the object just allocated. -/
private theorem copied (ct : Consistent t) (unused : o ∉ t.live) (fr : x ∉ h.term.names)
    (step : Assign (t.alloc x o) h (.var x) u) (f : Nat) :
    cell B u o f = .nil := by
  cases step with
  | var => simp [cell, State.setVar, State.alloc]
  | @field a k _ p z ha _ =>
    have old := (eval_new ct unused (untouched a (x := x) fr) (.inr rfl)).trans ha
    have ne : o ≠ p := fun eq => unused (eval_valid ct _ old o (by rw [eq]))
    simp [cell, State.setField, State.alloc, ne]

private def Bases (s b : State) (xs : List Nat) : Prop :=
  Consistent b ∧ ∀ retry p r, eraseWith retry .checked p xs = some r → r.eval s = p.eval b

private theorem Bases.alloc {s : State} {xs : List Nat} (base : Bases s b xs)
    (ho : o ∉ b.live) : Bases s (b.alloc x o) (x :: xs) := by
  refine ⟨alloc_consistent base.1 _ _, ?_⟩
  intro retry p r er
  rw [eraseWith, Option.bind_eq_some_iff] at er
  obtain ⟨q, sub, ok⟩ := er
  exact (base.2 retry q r ok).trans
    ((eval_new base.1 ho (substituteNew_iff.mp sub) (.inr rfl)).trans (prepare_eval ..))

private def Compatible (b t : State) (ρ : List Action) (e : Env) : Prop :=
  ∀ B, Agrees b B (ρ.flatMap Action.names) → Holds B e.pc ∧ Models b B t e

/-- For the forward direction follow the supplied execution (d = true).
For the converse pick any unused identities. A failed prefix retains a
false or undefined guard under every allowable change of base. R records
the fresh object between allocation and its immediately following copy. -/
private def Sim (s : State) (ρ : List Action) (e : Env)
    (R : State → State → Prop := fun _ _ => True) : Prop :=
  ∀ (tail : List Action) (d : Bool), Sorted s (ρ ++ tail) →
    (d = true → Finishes s (ρ ++ tail)) →
    ∃ b, Bases s b e.temps ∧
      ((d = false ∧ ∀ B, Agrees b B (ρ.flatMap Action.names) → ¬ Holds B e.pc) ∨
      ∃ t, Compatible b t ρ e ∧ R b t ∧ Sorted t tail ∧
        (d = true → Finishes t tail) ∧ (Finishes t tail → Finishes s (ρ ++ tail)))

variable {s : State} {ρ : List Action}

private theorem initial (hs : Consistent s) : Sim s [] start := by
  intro tail d sort run
  refine ⟨s, ⟨hs, fun _ _ _ eq => by cases eq; rfl⟩, .inr ⟨s, ?_, trivial, sort, run, id⟩⟩
  intro B ok
  refine ⟨rfl, hs, rfl, fun _ h => congrArg some h, ?_⟩
  intro f j
  rw [read, Term.eval]
  cases j.eval B with
  | none => rfl
  | some v =>
    cases v with
    | ref p =>
      by_cases hp : p ∈ s.live
      · simp [cell, hp, State.read, ok.2 p hp f]
      · simp [cell, hp, State.read]
    | _ => rfl

private theorem restrict {a : Action} (ok : Agrees b B ((ρ ++ [a]).flatMap Action.names)) :
    Agrees b B (ρ.flatMap Action.names) ∧ ∀ y ∈ a.names, B.vars y = b.vars y := by
  simp [Agrees] at ok
  exact ⟨⟨fun y hy => ok.1 y (.inl (List.mem_flatMap.mp hy)), fun p => ok.2 p.1 p.2⟩,
    fun y hy => ok.1 y (.inr hy)⟩

private theorem Sim.local_step {R : State → State → Prop} {a : Action} {out : Env}
    (sim : Sim s ρ e R) (temps : out.temps = e.temps)
    (keep : ∀ B, Holds B out.pc → Holds B e.pc)
    (step : ∀ b t, Compatible b t ρ e → R b t → ∀ tail, Sorted t (a :: tail) →
      (∀ B, Agrees b B ((ρ ++ [a]).flatMap Action.names) →
        (Holds B out.pc ↔ ∃ u, Act t a u)) ∧
      ∀ u, Act t a u → Compatible b u (ρ ++ [a]) out) :
    Sim s (ρ ++ [a]) out := by
  intro tail d sort fin
  rw [List.append_assoc, List.singleton_append] at sort fin ⊢
  obtain ⟨b, base, dead | ⟨t, good, r, st, ft, back⟩⟩ := sim _ d sort fin
  · exact ⟨b, temps.symm ▸ base, .inl ⟨dead.1, fun B h ok =>
      dead.2 B (restrict h).1 (keep B ok)⟩⟩
  refine ⟨b, by rw [temps]; exact base, ?_⟩
  obtain ⟨iff, valid⟩ := step b t good r tail st
  cases d with
  | true =>
    cases ft rfl with
    | cons act rest =>
      exact .inr ⟨_, valid _ act, trivial, st.2 _ act, fun _ => rest,
        fun done => back (.cons act done)⟩
  | false =>
    by_cases ok : out.pc.eval b = some (.data (.bool true))
    · obtain ⟨u, act⟩ := (iff b ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩).mp ok
      exact .inr ⟨u, valid _ act, trivial, st.2 _ act, nofun,
        fun done => back (.cons act done)⟩
    · exact .inl ⟨rfl, fun B h test => ok ((iff b ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩).mpr
        ((iff B h).mp test))⟩

private theorem Sim.test (sim : Sim s ρ e) (a : Term) :
    Sim s (ρ ++ [Action.test a]) { e with pc := .conj e.pc (translate e a) } := by
  apply sim.local_step (out := { e with pc := .conj e.pc (translate e a) })
    rfl (fun B ok => ((holds_conj B _ _).mp ok).1)
  intro b t good _ tail _
  have iff (B : State) (ok : Agrees b B ((ρ ++ [Action.test a]).flatMap Action.names)) :
      Holds B (.conj e.pc (translate e a)) ↔ Holds t a := by
    obtain ⟨old, vars⟩ := restrict ok
    obtain ⟨pc, model⟩ := good B old
    rw [holds_conj, and_iff_right pc]
    unfold Holds
    rw [model.eval a vars]
  constructor
  · intro B ok
    rw [iff B ok]
    constructor
    · exact fun hold => ⟨_, .test hold⟩
    · rintro ⟨_, act⟩
      cases act with | test hold => exact hold
  · intro u act B ok
    cases act with
    | test hold =>
      have g := (good B (restrict ok).1).2
      exact ⟨(iff B ok).mpr hold, g.consistent, g.live, g.vars, g.arrays⟩

private theorem Sim.store {R : State → State → Prop} (sim : Sim s ρ e R) (h : Location)
    (v : Term) (out : Env) (temps : out.temps = e.temps)
    (pc : out.pc = .conj e.pc (translate e (.conj h.term.delta v.delta)))
    (post : ∀ b B t u, R b t → Agrees b B (ρ.flatMap Action.names) →
      Assign t h v u → Models b B u (assign e h v) → Models b B u out) :
    Sim s (ρ ++ [Action.assign h v]) out := by
  apply sim.local_step temps (fun B ok => ((holds_conj B _ _).mp (pc ▸ ok)).1)
  intro b t good r tail st
  have names (B : State) (ok : Agrees b B ((ρ ++ [Action.assign h v]).flatMap Action.names)) :
      (∀ y ∈ h.term.names, B.vars y = b.vars y) ∧ (∀ y ∈ v.names, B.vars y = b.vars y) :=
    ⟨fun y hy => (restrict ok).2 y (List.mem_append_left _ hy),
      fun y hy => (restrict ok).2 y (List.mem_append_right _ hy)⟩
  have iff (B : State) (ok : Agrees b B ((ρ ++ [Action.assign h v]).flatMap Action.names)) :
      Holds B out.pc ↔ ∃ u, Act t (.assign h v) u := by
    obtain ⟨old, model⟩ := good B (restrict ok).1
    have agree (w : Term) (a : ∀ y ∈ w.names, B.vars y = b.vars y) :
        Holds B (translate e w.delta) ↔ Holds t w.delta := by
      unfold Holds
      rw [model.eval _ (fun y hy => a y (Decidable.byContradiction
        fun no => Forward.delta_free w no hy))]
    rw [pc, holds_conj, and_iff_right old, translate, holds_conj,
      agree _ (names B ok).1, agree _ (names B ok).2, delta_iff _ _ st.1.1,
      delta_iff _ _ st.1.2, ← assign_iff]
    constructor
    · exact fun ⟨u, step⟩ => ⟨u, .assign step⟩
    · rintro ⟨u, act⟩
      cases act with | assign step => exact ⟨_, step⟩
  refine ⟨iff, ?_⟩
  intro u act B ok
  refine ⟨(iff B ok).mpr ⟨_, act⟩, ?_⟩
  cases act with
  | assign step =>
    exact post b B t u r (restrict ok).1 step
      ((good B (restrict ok).1).2.assign_step (names B ok).1 (names B ok).2 step)

private theorem Sim.assign_one (sim : Sim s ρ e) (h : Location) (v : Term) :
    Sim s (ρ ++ [Action.assign h v]) (assign e h v) := by
  exact sim.store h v _ (by cases h <;> rfl) (by cases h <;> rfl) (fun _ _ _ _ _ _ _ => id)

private theorem before {n : Nat} (fr : x ∉ ρ.flatMap Action.names) (ho : (c, n) ∉ b.live)
    (ok : Agrees (b.alloc x (c, n)) B ((ρ ++ [Action.alloc x c]).flatMap Action.names)) :
    Agrees b B (ρ.flatMap Action.names) ∧ B.vars x = .ref (c, n) ∧
      ∀ f, B.fields (c, n) f = .nil := by
  obtain ⟨old, new⟩ := restrict ok
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    have ne : y ≠ x := fun h => fr (h ▸ hy)
    simpa [State.alloc, ne] using old.1 y hy
  · intro p hp f
    have ne : p ≠ (c, n) := fun h => ho (h ▸ hp)
    simpa [State.alloc, ne] using old.2 p (List.mem_cons_of_mem _ hp) f
  · simpa [State.alloc] using new x (by simp [Action.names])
  · intro f
    simpa [State.alloc] using old.2 (c, n) List.mem_cons_self f

private theorem Sim.alloc_one (sim : Sim s ρ e) (x c : Nat) (fr : x ∉ ρ.flatMap Action.names) :
    Sim s (ρ ++ [Action.alloc x c]) (bindName e x) (fun b t =>
      ∃ u o, Consistent u ∧ o ∉ u.live ∧ t = u.alloc x o ∧ b.vars x = .ref o) := by
  intro tail d sort fin
  rw [List.append_assoc, List.singleton_append] at sort fin ⊢
  obtain ⟨b, base, dead | ⟨t, good, _, st, ft, back⟩⟩ := sim _ d sort fin
  · obtain ⟨n, ho⟩ := fresh b c
    exact ⟨_, base.alloc ho, .inl ⟨dead.1, fun B h => dead.2 B (before fr ho h).1⟩⟩
  have model := (good b ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩).2
  obtain ⟨n, ho, rest⟩ : ∃ n, (c, n) ∉ t.live ∧
      (d = true → Finishes (t.alloc x (c, n)) tail) := by
    cases d with
    | false => obtain ⟨n, ho⟩ := fresh t c; exact ⟨n, ho, nofun⟩
    | true =>
      cases ft rfl with
      | cons act done =>
        cases act with
        | alloc _ _ n ho => exact ⟨n, ho, fun _ => done⟩
  have hb : (c, n) ∉ b.live := model.live.symm ▸ ho
  have act : Act t (.alloc x c) (t.alloc x (c, n)) := .alloc x c n ho
  refine ⟨_, base.alloc hb, .inr ⟨_, ?_, ⟨t, (c, n), model.consistent, ho, rfl, by
    simp [State.alloc]⟩, st.2 _ act, rest, fun done => back (.cons act done)⟩⟩
  intro B ok
  obtain ⟨old, hx, nil⟩ := before fr hb ok
  exact ⟨(good B old).1, (good B old).2.allocate hx ho nil⟩

private theorem Sim.create_one (sim : Sim s ρ e) (x c : Nat) (h : Location) (fs : List Nat)
    (fr : x ∉ ρ.flatMap Action.names) (fh : x ∉ h.term.names) :
    Sim s (ρ ++ [Action.alloc x c, .assign h (.var x)]) (create e x fs h) := by
  rw [show ρ ++ [Action.alloc x c, .assign h (.var x)] =
    (ρ ++ [Action.alloc x c]) ++ [Action.assign h (.var x)] by simp]
  apply (sim.alloc_one x c fr).store h (.var x) _ (by cases h <;> rfl) (by cases h <;> rfl)
  rintro b B t u ⟨z, o, hz, ho, rfl, hx⟩ ok step model
  exact model.init fs (((restrict ok).2 x (by simp [Action.names])).trans hx)
    (copied hz ho fh step)

private theorem Sim.call (sim : Sim s ρ e) (decl : Nat → List Nat)
    (ys : List Nat) (args : List Term) :
    let chunk := List.zipWith (fun y a => Action.assign (.var y) a) ys args
    Sim s (ρ ++ chunk) (process decl e chunk) := by
  induction ys generalizing ρ e args with
  | nil => simpa [process] using sim
  | cons y ys ih =>
    cases args with
    | nil => simpa [process] using sim
    | cons a args =>
      simpa [process] using ih (sim.assign_one (.var y) a) args

private theorem simulation {D : Nat → Option Method} {code : Code} {q : Code × List Action}
    (hs : Consistent s) (gen : Star (Generate D) (code, []) q) (decl : Nat → List Nat) :
    Sim s q.2 (process decl start q.2) := by
  induction gen with
  | refl => exact initial hs
  | tail pre step ih =>
    cases step with
    | create fr =>
      simp only at ih ⊢
      rw [resume pre, process, ite_eq_left rfl, process]
      exact ih.create_one _ _ _ _ (fun mem => fr (by simp [reserved, mem]))
        (fun mem => fr (by simp [reserved, Code.names, mem]))
    | call =>
      simp only at ih ⊢
      rw [resume pre, callActions, process]
      simpa using (ih.test _).call decl _ _
    | assign | ret =>
      simp only at ih ⊢
      rw [resume pre, process, process]
      exact ih.assign_one _ _
    | yes | no | again | exit =>
      simp only at ih ⊢
      rw [resume pre, process, process]
      exact ih.test _

private theorem checkedWith (retry : Bool) {D : Nat → Option Method} {code rest : Code}
    {decl : Nat → List Nat}
    {p : Term} (gen : Star (Generate D) (code, []) (rest, ρ)) (hs : Consistent s)
    (sort : Sorted s ρ)
    (ok : eraseWith retry .checked (process decl start ρ).pc
      (process decl start ρ).temps = some p) :
    (∃ u, Star Step (s, ρ) (u, [])) ↔ Holds s p := by
  have sim : Sim s ρ (process decl start ρ) := simulation hs gen decl
  rw [← finishes_iff]
  constructor
  · intro fin
    obtain ⟨b, base, dead | ⟨t, good, _⟩⟩ := sim [] true (by simpa) (by simpa)
    · cases dead.1
    · unfold Holds
      rw [base.2 retry _ _ ok]
      exact (good b ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩).1
  · intro hold
    obtain ⟨b, base, result⟩ := sim [] false (by simpa) nofun
    unfold Holds at hold
    rw [base.2 retry _ _ ok] at hold
    rcases result with dead | ⟨t, _, _, _, _, back⟩
    · exact (dead.2 b ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ hold).elim
    · simpa using back (.done _)

/-- For any reachable program prefix and any field declaration lists, a returned
checked condition characterizes concrete execution, including potential faults.
Receiver sorting justifies the use of the definedness test on each assignment. -/
theorem checked {D : Nat → Option Method} {code rest : Code} {decl : Nat → List Nat}
    {p : Term} (gen : Star (Generate D) (code, []) (rest, ρ)) (hs : Consistent s)
    (sort : Sorted s ρ) (ok : run .checked decl ρ = some p) :
    (∃ u, Star Step (s, ρ) (u, [])) ↔ Holds s p :=
  checkedWith false gen hs sort ok

/-- The recovered checked condition is exact under the same hypotheses as the raw one. -/
theorem recover_checked {D : Nat → Option Method} {code rest : Code} {decl : Nat → List Nat}
    {p : Term} (gen : Star (Generate D) (code, []) (rest, ρ)) (hs : Consistent s)
    (sort : Sorted s ρ) (ok : recover .checked decl ρ = some p) :
    (∃ u, Star Step (s, ρ) (u, [])) ↔ Holds s p :=
  checkedWith true gen hs sort ok

/-- Two distinct variables denote the same receiver. The array pass retains the
new name in the true branch of an equality conditional when reading via the alias.
This is a syntax failure, even with the checked comparison and a declared field. -/
theorem alias_failure (m : Policy) :
    let guard := Term.eq (.read (.var 2) 0) .nil
    let trace := FieldAllocation.trace (.neg guard)
    let code := Code.create (.field (.var 3) 0) 0 (.branch guard .done .done .done)
    Star (Generate (fun _ => none)) (code, []) (.done, trace) ∧
    Consistent FieldAllocation.start ∧ (∀ a ∈ trace, OneClass.Typed a) ∧
    Sorted FieldAllocation.start trace ∧ Finishes FieldAllocation.start trace ∧
    run m fields trace = none := by
  intro guard trace code
  have typed : ∀ a ∈ trace, OneClass.Typed a :=
    FieldAllocation.typed (.neg (.eq (.read (.var _)) .nil))
  refine ⟨?_, FieldAllocation.consistent, typed,
    OneClass.sorted FieldAllocation.consistent ⟨fun _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h)⟩ typed, ?_, ?_⟩
  · refine .tail (.tail (.refl _) (.create (x := 4) ?_)) .no
    simp [reserved, Code.names, Location.term, guard, Term.names]
  · refine .cons (.alloc 4 0 1 (by decide))
      (.cons (.assign (.field (o := (0, 0)) rfl rfl)) (.cons (.test ?_) (.done _)))
    simp [Holds, guard, Term.eval, State.alloc, State.setField, State.read, FieldAllocation.start,
      Value.asBool]
  · let a := Term.ite (.eq (.var 3) (.var 2)) (.var 4) (.read (.var 2) 0)
    let r := Term.ite (.eq (.var 4) (.var 2)) .nil a
    let g := Term.conj (.bool true)
      (.conj (.conj (.neg (.eq (.var 3) .nil)) (.bool true)) (.bool true))
    let p := Term.conj g (.neg (.eq r .nil))
    change (substituteNew m 4 p).bind (fun q => erase m q []) = none
    cases h : substituteNew m 4 p with
    | none => rfl
    | some q =>
      have normal := (substituteNew_iff.mp h).normal
      simp [p, r, a, Normal] at normal

/-- Supply the receiver check of §4 when a caller has static reference marks. -/
theorem recover_typed {D : Nat → Option Method} {code rest : Code} {decl : Nat → List Nat}
    {p : Term} (vars refs : Nat → Bool)
    (gen : Star (Generate D) (code, []) (rest, ρ)) (hs : Consistent s)
    (fit : ReceiverCheck.Fits vars refs s) (typed : ρ.all (ReceiverCheck.accepts vars refs) = true)
    (ok : recover .checked decl ρ = some p) :
    (∃ u, Star Step (s, ρ) (u, [])) ↔ Holds s p :=
  recover_checked gen hs (ReceiverCheck.sorted vars refs hs fit typed) ok

private theorem noSub {p : Term} (m : Policy) (h : ¬ Normal 4 p) :
    substituteNew m 4 p = none := by
  cases e : substituteNew m 4 p with
  | none => rfl
  | some r => exact (h (substituteNew_iff.mp e).normal).elim

private theorem single (m : Policy) (p : Term) (bad : ¬ Normal 4 p)
    (ok : Normal 4 (normalizeEq p)) (holds : Holds (FieldAllocation.start.alloc 4 (0, 1)) p) :
    ∃ r, eraseWith true m p [4] = some r ∧ Holds FieldAllocation.start r := by
  obtain ⟨r, sub⟩ := (normal_iff m 4 _).mp ok
  refine ⟨r, ?_, ?_⟩
  · rw [eraseWith, prepare, noSub m bad]
    change (substituteNew m 4 (normalizeEq p)).bind _ = some r
    rw [substituteNew_iff.mpr sub]
    rfl
  · have valid := (normalizeEq_eval (FieldAllocation.start.alloc 4 (0, 1)) p).trans holds
    exact (eval_new FieldAllocation.consistent (o := (0, 1)) (by decide) sub
      (.inl (by rw [valid]; simp))).trans valid

/-- Recovery strictly extends the domain of the full array pass. Use both
orientations of the alias test, with the same store as alias_failure. -/
theorem recovered_alias (m : Policy) :
    let a := Term.read (.var 2) 0
    let test := fun b => FieldAllocation.trace (.neg b)
    run m fields (test (.eq a .nil)) = none ∧
      (∃ r, recover m fields (test (.eq a .nil)) = some r ∧ Holds FieldAllocation.start r) ∧
      (∃ r, recover m fields (test (.eq .nil a)) = some r ∧ Holds FieldAllocation.start r) := by
  refine ⟨(alias_failure m).2.2.2.2.2, ?_, ?_⟩
  all_goals
    apply single m (process fields start _).pc
    · simp [Normal, process, create, bindName, assign, translate, initArrays,
        Location.term, Term.delta, read, same, FieldAllocation.trace]
    · simp [Normal, process, create, bindName, assign, translate, initArrays,
        Location.term, Term.delta, read, same, FieldAllocation.trace,
        normalizeEq, pairs, alternatives]
    · simp [Holds, process, create, bindName, assign, translate, initArrays,
        Location.term, Term.delta, read, same, FieldAllocation.trace, FieldAllocation.start,
        Term.eval, State.alloc, State.read, select, Value.asBool]

/-- Follow the alias once more. Even when field 0 is declared and initialized
on the fresh object, equality recovery cannot move a read through a conditional.
The source branch is generated, sorted and executable. -/
theorem receiver_gap (m : Policy) :
    let b := Term.eq (.read (.read (.var 2) 0) 0) .nil
    let ρ := FieldAllocation.trace b
    let code := Code.create (.field (.var 3) 0) 0 (.branch b .done .done .done)
    Star (Generate (fun _ => none)) (code, []) (.done, ρ) ∧
      Sorted FieldAllocation.start ρ ∧ Finishes FieldAllocation.start ρ ∧
      recover m fields ρ = none := by
  intro b ρ code
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine .tail (.tail (.refl _) (.create (x := 4) ?_)) .yes
    simp [reserved, Code.names, Location.term, b, Term.names]
  · exact OneClass.sorted FieldAllocation.consistent
      ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
      (FieldAllocation.typed (.eq (.read (.read (.var _))) .nil))
  · refine .cons (.alloc 4 0 1 (by decide))
      (.cons (.assign (.field (o := (0, 0)) rfl rfl)) (.cons (.test ?_) (.done _)))
    simp [Holds, b, Term.eval, State.alloc, State.setField, State.read, FieldAllocation.start]
  · let p := (process fields start ρ).pc
    change eraseWith true m p [4] = none
    have bad : ¬ Normal 4 p ∧ ¬ Normal 4 (normalizeEq p) := by
      simp [p, b, ρ, Normal, process, create, bindName, assign, translate, initArrays,
        Location.term, Term.delta, read, same, FieldAllocation.trace,
        normalizeEq, pairs, alternatives]
    rw [eraseWith, prepare, noSub m bad.1]
    change (substituteNew m 4 (normalizeEq p)).bind _ = none
    rw [noSub m bad.2]
    rfl

end Papers.symbolic_execution_formally_explained.Heap.ArrayPass
