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
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Testing
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Discrepancies
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Verification
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.EndToEnd

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Verify.ReturnExample

open Core

/-- A.1 fails on zero. We complete B.1’s success-only Eval-Div using §4 and Lemma C.5. -/
@[expose] def divideZero : Expr := .binary .div (.lit (.nat 1)) (.lit (.nat 0))

/-- The entire body succeeds. The separate return expression faults. -/
@[expose] def procedure : Impl := ⟨[], [], .atom .skip, divideZero⟩

/-- The successful post is False, the error post is err ∈ Val on the empty heap. -/
@[expose] def errDefined : Simple :=
  pureA ⟨[0], fun θ => some (θ 0).isSome⟩

/-- Empty precondition, no additional existential variables. -/
@[expose] def spec : Spec where
  args := []
  pre := []
  post o := if o = .err then [[errDefined]] else []
  witnesses _ := []
  result := 0

/-- A matching plan with a single pure check and no learned outputs. -/
@[expose] def plan (qs : List Simple) : List Instr := qs.map fun q => ⟨q, fun _ => some .pure, []⟩

/-- The implementation of §6 using the pure plan needed here. -/
@[expose] def ops : Ops :=
  ⟨fun m qs => Consume m (plan qs), fun qs => Abort (plan qs), Produce⟩

/-- Effect of the assignment error on an arbitrary symbolic store. -/
@[expose] def signal (s : Sym) : Sym :=
  { s with sto := fun ε => (s.sto ε).map fun u =>
      (put ⟨u, empty⟩ "err" (evalError divideZero)).sto }

/-- Symbolic evaluation of skip followed by ret := 1/0 has only the failed assignment
branch. The diagnostic contains the source expression. -/
@[expose] def execute : Engine := fun s o t => o = .err ∧ t = signal s

/-- The corresponding concrete body including the assignment. -/
@[expose] def code : Function := body .printed noFunctions procedure

/-- The source function has no unbound variables or conflicting names. -/
theorem well_formed : procedure.wellScoped ∧ wellScoped spec := by
  constructor
  · simp [Impl.wellScoped, procedure, divideZero, Cmd.pv, Atom.pv, Expr.pv]
  · refine ⟨by simp [names, spec], ?_⟩
    intro o ho
    rcases ho with rfl | rfl <;> simp [spec, errDefined, pureA]

/-- The only possible concrete execution of C followed by the return assignment. -/
theorem run_iff {σ z : State} {o : Outcome} :
    code.run σ o z ↔ o = .err ∧ z = put σ "err" (evalError divideZero) := by
  constructor
  · intro hr
    cases hr with
    | next skip assign =>
      cases skip with
      | atom hs =>
        change some (Outcome.ok, σ) = some _ at hs
        cases hs
        cases assign with
        | atom ha =>
          change some (fail σ (evalError divideZero)) = some (o, z) at ha
          cases ha
          exact ⟨rfl, rfl⟩
    | stop ne skip =>
      cases skip with
      | atom hs =>
        change some (Outcome.ok, σ) = some (o, z) at hs
        cases hs
        contradiction
  · rintro ⟨rfl, rfl⟩
    exact .next (t := σ) (.atom (w := .null) rfl) (.atom (w := .null) rfl)

/-- Correspondence of this branch with a derivation in the printed inline semantics. -/
theorem branch_trace (σ : State) :
    ∃ Q, Trace .printed noFunctions
      (.seq procedure.body (.atom (.assign "ret" procedure.result))) (ground σ) .err Q ∧
      Q.run [] = some (put σ "err" (evalError divideZero)) := by
  exact ⟨_, .next (.fixed rfl ⟨[], σ, rfl⟩)
    (.fixed rfl ⟨[], put σ "err" (evalError divideZero), rfl⟩), rfl⟩

/-- The body simulation holds for all symbolic inputs, independently of hidden resources. -/
theorem sound (d : Preds) : Sound d execute code := by
  intro s _ _ ε σ o z hs hr
  obtain ⟨rfl, rfl⟩ := run_iff.mp hr
  refine ⟨signal s, ε, ⟨rfl, rfl⟩, .refl ε, hs.1, ?_, hs.2.2⟩
  exact Option.map_eq_some_iff.mpr ⟨_, hs.2.1, rfl⟩

/-- A produced empty precondition cannot introduce a resource. -/
theorem produced {s : Sym} (h : ops.prod [spec.pre] (seedSub spec) (seed code spec) s) :
    s.res = [] ∧ ∀ ε, s.sto ε = some (entry code spec ((seedSub spec).val ε)) := by
  obtain ⟨qs, hq, r, p, h, _, rfl⟩ := h
  have : qs = [] := List.mem_singleton.mp hq
  subst qs
  cases h
  exact ⟨rfl, fun _ => rfl⟩

/-- The logical slot of err denotes the diagnostic in every model. -/
theorem binding {s : Sym} (h : ops.prod [spec.pre] (seedSub spec) (seed code spec) s)
    (ε : Env) : (postSub spec .err (signal s)).val ε 0 = some (evalError divideZero) := by
  change ((s.sto ε).map _).bind _ = _
  rw [(produced h).2 ε]
  rfl

/-- The actual implementation meets the seven interface properties on every operation
the checker uses for this declaration. -/
theorem laws (d : Preds) : Laws d ops execute code spec := by
  have w : (seed code spec).wf := by
    refine ⟨⟨[], ?_⟩, fun ε _ => ⟨⟨_, rfl⟩, empty, rfl⟩⟩
    intro n hn
    contradiction
  refine ⟨theorem6_produce w, ?_⟩
  rintro s prod o t ⟨rfl, rfl⟩ _ qs hq
  have h : qs = [errDefined] := List.mem_singleton.mp hq
  subst qs
  have ws := (produce_sound (d := d) prod w).2.1
  have wt : (signal s).wf := by
    refine ⟨ws.1, fun ε hp => ?_⟩
    obtain ⟨⟨u, hu⟩, hr⟩ := ws.2 ε hp
    exact ⟨⟨_, Option.map_eq_some_iff.mpr ⟨_, hu, rfl⟩⟩, hr⟩
  exact theorem6_consume (l := plan [errDefined]) (List.Perm.refl _)
    (by simp [planned, plan, Instr.names, errDefined, pureA, postSub, spec]) wt
    (fun ε _ i hi => by
      have : i = 0 := List.mem_singleton.mp hi
      subst i
      exact ⟨_, binding prod ε⟩)

/-- The pure postcondition cannot abort. -/
theorem no_fault {s : Sym} (prod : ops.prod [spec.pre] (seedSub spec) (seed code spec) s) :
    ¬ Fault ⟨errDefined, fun _ => some .pure, []⟩ (postSub spec .err (signal s)) (signal s) := by
  intro h
  cases h with
  | input h =>
    obtain ⟨_, _, impossible⟩ := h
    exact impossible ⟨.pure, rfl⟩
  | missing _ h =>
    obtain ⟨_, hp, impossible⟩ := h
    exact impossible ⟨_, _, _, .unit, hp, .pure, rfl, rfl⟩
  | output _ pick h =>
    cases pick with
    | spatial perm =>
      have eq := perm.length_eq
      simp [signal, (produced prod).1] at eq
    | unit =>
      obtain ⟨ε, _, bad⟩ := h
      apply bad
      let i : Instr := ⟨errDefined, fun _ => some .pure, []⟩
      let θ := (i.learn (postSub spec .err (signal s)) (fun _ => some .pure)).val ε
      have hv : θ 0 = some (evalError divideZero) := binding prod ε
      have hb : bound θ [0] := by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨_, hv⟩
      change errDefined.eval θ = some .pure
      simp [errDefined, pureA, Term.eval, hb, restrict, hv]

/-- VerifyOX therefore accepts the declaration, using the ordinary consume and produce
implementations on every reachable branch. -/
theorem accepts : verifyOX ops execute code spec := by
  rintro s prod o t ⟨rfl, rfl⟩
  refine ⟨Or.inr rfl, [errDefined], List.mem_cons_self, ?_, ?_⟩
  · intro h
    cases h with
    | here hf => exact no_fault prod hf
    | later _ ht => cases ht
  · intro ρ u run
    obtain ⟨_, _, _, _, _, _, _, perm, _⟩ :=
      (laws opaquePreds).2 _ prod .err (signal s) ⟨rfl, rfl⟩
        (Or.inr rfl) [errDefined] List.mem_cons_self |>.1 ρ u run
    have eq := perm.length_eq
    simp [signal, (produced prod).1] at eq
    exact List.length_eq_zero_iff.mp (by omega)

/-- The final-assignment version of validity does hold. The stronger internalization
requires evaluation to be defined already when skip succeeds, which it is not. -/
theorem return_gap (d : Preds) :
    Valid d code spec ∧ ¬ Internal .printed noFunctions d procedure spec := by
  refine ⟨verifyOX_sound (laws d) well_formed.2 (sound d) accepts, ?_⟩
  intro h
  let θ : Logic := fun _ => none
  let σ : State := ⟨entry code spec θ, empty⟩
  have step : Run .printed noFunctions procedure.body σ .ok σ := .atom (w := .null) rfl
  obtain ⟨v, hv⟩ := h.safe θ empty σ (fun _ h => by contradiction) rfl step
  change none = some v at hv
  contradiction

open Synthesis

/-- §8.3, steps 1–4 produce an error post even though the body cannot fault.
The anti-frame is empty, so the empty support is exact. No repair or fold occurs. -/
theorem synthesis_gap (fix : Repair) (names : Names) (dom : names.domain [] = []) :
    ∃ g : Candidate, ¬ PrintedSynthesis
      (E := (noFunctions, fun _ _ => [], opaquePreds, ops))
      (c := blocks (tree (program procedure))) (f := procedure) (q := spec)
      (g := g) (fix := fix) (names := names) (xs := []) := by
  let s := (seed code spec).add [] top
  let z := put emptyState "err" (evalError divideZero)
  let t : Sym := ⟨fun _ => some z.sto, [], top⟩
  have pc : ∀ e, s.pc e :=
    fun _ => ⟨(by intro x hx; cases hx), trivial, empty, rfl⟩
  have pre : Full.Reads opaquePreds s (ground emptyState) := by
    rintro e ⟨u, h⟩
    change some emptyState = some (State.mk u h) ↔
      s.pc e ∧ some emptyState.sto = some u ∧ h = empty
    constructor
    · intro eq
      cases eq
      exact ⟨pc _, rfl, rfl⟩
    · rintro ⟨_, eq, rfl⟩
      cases eq
      rfl
  have post : ∀ e σ, some z = some σ ↔ t.holds opaquePreds e σ := by
    rintro e ⟨u, h⟩
    change some z = some (State.mk u h) ↔ True ∧ some z.sto = some u ∧ h = empty
    constructor
    · intro eq
      have eqs := Option.some.inj eq
      exact ⟨trivial, congrArg (fun σ => some σ.sto) eqs, (congrArg State.heap eqs).symm⟩
    · rintro ⟨_, eq, rfl⟩
      cases eq
      rfl
  let g : Candidate := ⟨.err, [], t⟩
  refine ⟨g, ?_⟩
  intro sound
  have gen : synthesise ops
      (Full.Printed.Exec (noFunctions, fun _ _ => [], opaquePreds, ops) .ux)
      fix names (blocks (tree (program procedure))) code spec g := by
    refine ⟨s, ⟨[], List.mem_singleton_self _, [], top, .nil, ⟨[], pc []⟩, rfl⟩,
      .next (a := []) (b := []) (t := s)
        (.base (.block pre (.fixed rfl ⟨[], emptyState, rfl⟩) pre) (.inl rfl))
        (.base (.block pre (.fixed rfl ⟨[], z, rfl⟩) post) (.inr rfl))
        (Names.apart_empty dom _ _)⟩
  have valid := (sound (by intro f q h; cases h) rfl ⟨trivial, trivial⟩ (blocks_plain _)
    (by intro e δ a c hc; cases hc) gen).2
  have witness : g.post opaquePreds spec [] [] z :=
    ⟨[], fun _ _ => rfl, toAsrt_iff.mpr
      ⟨z.sto, (post [] z).mp rfl, fun _ _ _ h => h⟩⟩
  obtain ⟨_, _, _, _, run, _⟩ := valid [] z witness
  cases run with
  | atom h =>
    change some (Outcome.ok, _) = some (Outcome.err, _) at h
    cases h

end Verify.ReturnExample

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
