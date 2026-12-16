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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.FoldedLookup
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Predicates
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Biabduction
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Verification

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Representation

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE

namespace Full

open Core

/-!
§5.3 and Appendix D.4. Interface-level calls choose a specification in the named
context. Fold and unfold use the parameterized rules of Predicates after evaluation
of ghost arguments. Their concrete erasure is skip. The abort relation keeps its
reachability, abstracting from the payload. Sequence and conditional compose these
rules with inline core fragments and the explicit heap lookup judgment.
-/

/-- Implementation and specification contexts, predicate meanings and operations. -/
abbrev Engine := Core.Context × CSE.Context × Preds × Ops

/-- Implementation context. -/
abbrev Engine.γ (E : Engine) : Core.Context := E.1

/-- External specifications, indexed by function name and reasoning mode. -/
abbrev Engine.Γ (E : Engine) : CSE.Context := E.2.1

/-- Predicate interpretations. -/
abbrev Engine.d (E : Engine) : Preds := E.2.2.1

/-- The consume and produce relations. -/
abbrev Engine.ops (E : Engine) : Ops := E.2.2.2

/-- A command with its proof annotations. Arguments of a selected specification
are paired with their logical names. The lookup annotation locates the explicit
heap in the current state. It does not evaluate the address. -/
inductive Command where
  | inlineBlock (c : Cmd)
  | lookup (x : String) (a : Expr) (view : Sym → SState × Res)
  | call (y f : String) (q : Spec) (args : Sym → Sub) (frontier : Sym → Nat)
  | fold (D : Definition) (args : Sym → Sub)
  | unfoldPred (D : Definition)
  | seq (c b : Command)
  | branch (e : Expr) (yes no : Command)

/-- The underlying program, dropping only verification annotations. -/
@[expose] def erase : Command → Cmd
  | .inlineBlock c => c
  | .lookup x a _ => .atom (.lookup x a)
  | .call y f q _ _ => .call y f (q.args.map Prod.snd)
  | .fold .. | .unfoldPred _ => .atom .skip
  | .seq c b => .seq (erase c) (erase b)
  | .branch e a b => .branch e (erase a) (erase b)

/-- Concrete execution uses the coherent call convention of the core engine. -/
@[expose] def concrete (E : Engine) (c : Command) : Transition :=
  fun σ o z => Run .repaired E.γ (erase c) σ o z

/-- Pointwise correspondence with the core path representation. -/
@[expose] def Reads (d : Preds) (s : Sym) (P : Path) : Prop :=
  ∀ e σ, P.run e = some σ ↔ s.holds d e σ

/-- A heap-independent conditional test, including evaluation or type failure. -/
@[expose] noncomputable def guard (a : Expr) (u : Store) := test a ⟨u, empty⟩

/-- Restrict the path to one successful arm. -/
@[expose] def cut (s : Sym) (g : Store → Except Val Bool) (b : Bool) : Sym :=
  { s with pc := fun e => s.pc e ∧ ∃ u, s.sto e = some u ∧ g u = .ok b }

/-- All failures of the same source test or call setup may share one guarded path. -/
@[expose] def failed (s : Sym) (g : Store → Except Val Bool) : Sym where
  pc e := s.pc e ∧ ∃ u v, s.sto e = some u ∧ g u = .error v
  sto e := do
    let u ← s.sto e
    let .error v := g u | none
    return (put ⟨u, empty⟩ "err" v).sto
  res := s.res

/-- Function lookup, arity and argument evaluation happen before invocation.
Setup has no heap effects and either succeeds or supplies a diagnostic. -/
@[expose] noncomputable def setup (E : Engine) (f : String) (q : Spec) (u : Store) :
    Except Val Bool :=
  (enter E.γ f (q.args.map Prod.snd) ⟨u, empty⟩).map (fun _ => true)

/-- A missing instance of the requested predicate at some valuation. -/
@[expose] def absent (D : Definition) (s : Sym) : Prop :=
  ∃ e, s.pc e ∧ ¬∃ t ρ, Takes s t (D.packed ρ) ∧ t.pc e

/-- Full symbolic traces. The input substitution and fresh-name bound on a call
are computed from its input state. Abort is distinct from language and missing
errors. In particular an abort of a prefix propagates through the sequence. -/
inductive ExecWith (policy : Policy) (E : Engine) (m : Mode) :
    Command → Sym → Outcome → Sym → Prop where
  | block {s c P o Q t} (pre : Reads E.d s P)
      (path : Trace policy E.γ c P o Q) (post : Reads E.d t Q) :
      ExecWith policy E m (.inlineBlock c) s o t
  | read {x a view s o T}
      (split : s = extendState (view s).1 (view s).2)
      (read : Lookup (view s).1 x a o T) :
      ExecWith policy E m (.lookup x a view) s o (extendState T (view s).2)
  | call {y f q θ n s o t} (member : q ∈ E.Γ f m)
      (invoke : Invoke E.ops m q y (θ s) (cut s (setup E f q) true) (n s) o t) :
      ExecWith policy E m (.call y f q θ n) s o t
  | callAbort {y f q θ n s} (member : q ∈ E.Γ f m)
      (bad : E.ops.abort q.pre (θ s) (cut s (setup E f q) true)) :
      ExecWith policy E m (.call y f q θ n) s .abort s
  | callErr {y f q θ n s} (hs : sat (failed s (setup E f q)).pc) :
      ExecWith policy E m (.call y f q θ n) s .err (failed s (setup E f q))
  | fold {D θ s t} (h : Fold D E.ops.cons m (θ s) s t) : ExecWith policy E m (.fold D θ) s .ok t
  | foldAbort {D θ s} (h : CSE.foldAbort D E.ops (θ s) s) :
      ExecWith policy E m (.fold D θ) s .abort s
  | unfoldPred {D s t} (h : Unfold E.ops D s t) : ExecWith policy E m (.unfoldPred D) s .ok t
  | unfoldAbort {D s} (h : absent D s) : ExecWith policy E m (.unfoldPred D) s .abort s
  | next {c b s t o u} (first : ExecWith policy E m c s .ok t)
      (last : ExecWith policy E m b t o u) :
      ExecWith policy E m (.seq c b) s o u
  | stop {c b s t o} (first : ExecWith policy E m c s o t) (bad : o ≠ .ok) :
      ExecWith policy E m (.seq c b) s o t
  | branch {a b x s o t v} (hs : sat (cut s (guard x) v).pc)
      (body : ExecWith policy E m (if v then a else b) (cut s (guard x) v) o t) :
      ExecWith policy E m (.branch x a b) s o t
  | badTest {a b x s} (hs : sat (failed s (guard x)).pc) :
      ExecWith policy E m (.branch x a b) s .err (failed s (guard x))

/-- The coherent policy used in the conditional proofs below. -/
abbrev Exec := ExecWith .repaired

section

variable {E : Engine} {m : Mode} {d : Preds} {s t : Sym} {σ z : State} {e : Env}
  {o : Outcome} {c : Command} {g : Store → Except Val Bool} {v : Bool}

/-- An arm's restriction preserves every component of the concrete state. -/
theorem cut_iff : (cut s g v).holds d e σ ↔ s.holds d e σ ∧ g σ.sto = .ok v := by
  constructor
  · rintro ⟨⟨hp, u, hu, hg⟩, h, r⟩
    change s.sto e = some σ.sto at h
    cases Option.some.inj (hu.symm.trans h)
    exact ⟨⟨hp, h, r⟩, hg⟩
  · exact fun ⟨h, hg⟩ => ⟨⟨h.1, _, h.2.1, hg⟩, h.2⟩

/-- Diagnostics change the store only at err. -/
theorem failed_iff : (failed s g).holds d e z ↔
    ∃ σ v, s.holds d e σ ∧ g σ.sto = .error v ∧ put σ "err" v = z := by
  constructor
  · rintro ⟨⟨hp, u, v, h, hg⟩, st, mh⟩
    refine ⟨⟨u, z.heap⟩, v, ⟨hp, h, mh⟩, hg, ?_⟩
    simp only [failed, h, bind, Option.bind, hg, Option.pure_def, Option.some.injEq] at st
    exact congrArg (fun a => State.mk a z.heap) st
  · rintro ⟨σ, v, h, hg, rfl⟩
    refine ⟨⟨h.1, _, _, h.2.1, hg⟩, ?_, h.2.2⟩
    simp only [failed, h.2.1, bind, Option.bind, hg, Option.pure_def]
    rfl

private theorem setup_eq (E : Engine) (f : String) (q : Spec) (σ : State) :
    setup E f q σ.sto = (enter E.γ f (q.args.map Prod.snd) σ).map (fun _ => true) := by
  unfold setup
  cases h : E.γ f with
  | none => simp only [enter, h]
  | some i =>
    simp only [enter, h]
    split
    · cases arguments σ.sto (q.args.map Prod.snd) <;> rfl
    · rfl

end

/-- A specification must hold of the concrete call, with its real implementation context.
The argument equalities and frame are the external validity hypotheses from App. D.3. -/
@[expose] def Valid (E : Engine) (m : Mode) : Prop :=
  ∀ f q, q ∈ E.Γ f m → ∀ y,
    let r := fun σ o τ => Run .repaired E.γ (.call y f (q.args.map Prod.snd)) σ o τ
    match m with
    | .ox => q.ox E.d y r
    | .ux => q.ux E.d y r

/-- Local prerequisites for the proof, separate from the judgments. These spell out
the operation laws, static annotations, freshness and representation conditions. The UX
fold model condition and lookup exposure condition are extra hypotheses, as witnessed
in FoldWitness and FoldedLookup. No step simulation is a field of this predicate. -/
inductive Ready (E : Engine) (m : Mode) : Command → Sym → Prop where
  | block {s c} (representable : m = .ox → ∃ P, Reads E.d s P ∧
      ∀ o Q, Trace .repaired E.γ c P o Q → ∃ n, Bounded Q n) :
      Ready E m (.inlineBlock c) s
  | read {x a view s}
      (split : s = extendState (view s).1 (view s).2)
      (exposed : Exposed E.d (view s).2 (view s).1 a) :
      Ready E m (.lookup x a view) s
  | call {y f q θ n s} (member : q ∈ E.Γ f m)
      (args : inputs q (cut s (setup E f q) true) (θ s))
      (laws : Contract E.ops E.d m q (θ s) (cut s (setup E f q) true) (n s))
      (stable : m = .ox → ∀ ρ t,
        E.ops.cons m q.pre (θ s) (cut s (setup E f q) true) ρ t → Stable E.d ρ t) :
      Ready E m (.call y f q θ n) s
  | fold {D θ s}
      (introD : D.intro E.d)
      (laws : ∀ l ∈ D.branches,
        ConsumptionContract E.d m l (θ s) s (E.ops.cons m l (θ s) s) (E.ops.abort l (θ s) s))
      (strict : m = .ux → ∀ ρ z, Exact (meaning E.d (D.packed ρ z)))
      (modelsIn : m = .ux → ∀ e, s.pc e → ∃ h, models E.d e s.res h) :
      Ready E m (.fold D θ) s
  | unfoldPred {D s}
      (introD : D.intro E.d)
      (laws : ∀ t ρ, Takes s t (D.packed ρ) →
        ProductionContract E.d D.branches ρ t (E.ops.prod D.branches ρ t))
      (stable : m = .ox → ∀ u x, Takes s u x → ∀ e δ σ, Extends e δ →
        u.holds E.d e σ → u.holds E.d δ σ)
      (body : m = .ox → ∀ ρ e h, meaning E.d (D.packed ρ e) h →
        ∃ η δ, Extends e δ ∧ D.packed η = D.packed ρ ∧
          anyOf E.d (η.val δ) D.branches h) : Ready E m (.unfoldPred D) s
  | seq {a b s} (first : Ready E m a s)
      (last : ∀ t, Exec E m a s .ok t → Ready E m b t) : Ready E m (.seq a b) s
  | branch {a b x s} (arms : ∀ v, sat (cut s (guard x) v).pc →
      Ready E m (if v then a else b) (cut s (guard x) v)) : Ready E m (.branch x a b) s

variable {E : Engine} {s t : Sym} {σ z : State} {e : Env} {o : Outcome} {c : Command}

/-- Theorem 3's UX implication for non-abort executions, using the explicit additional
conditions in Ready. In particular a missing-resource result is replayed as missing. -/
theorem theorem3_ux (ctx : Valid E .ux) (ready : Ready E .ux c s)
    (run : Exec E .ux c s o t) (normal : o ≠ .abort) (out : t.holds E.d e z) :
    ∃ σ, s.holds E.d e σ ∧ concrete E c σ o z := by
  induction run generalizing z with
  | block pre path post =>
    obtain ⟨σ, before, hr⟩ := ux_simulation path ((post _ _).mpr out)
    exact ⟨_, (pre _ _).mp before, hr⟩
  | read split hr =>
    cases ready with
    | read _ exposed =>
      obtain ⟨σ, before, rr⟩ := (theorem3_exposed exposed).2 _ _ _ _ hr out
      rw [← split] at before
      cases rr with
      | atom h => exact ⟨σ, before, .atom h⟩
  | @call y f q θ n s o t mem invoke =>
    cases ready with
    | call _ args laws _ =>
      obtain ⟨σ, before, rr⟩ := call_ux (ctx _ _ mem y) args laws invoke out
      exact ⟨σ, (cut_iff.mp before).1, rr⟩
  | @callErr y f q θ n s _ =>
    obtain ⟨σ, v, before, bad, rfl⟩ := failed_iff.mp out
    rw [setup_eq] at bad
    cases h : enter E.γ f (q.args.map Prod.snd) σ with
    | ok => rw [h] at bad; contradiction
    | error =>
      rw [h] at bad
      cases bad
      exact ⟨σ, before, .badCall h⟩
  | fold h =>
    cases ready with
    | fold introD laws strict modelsIn =>
      have pc := out.1
      have init := by
        cases h with
        | step mem pre => exact ((laws _ mem).1 _ _ pre).2.2.2.1 _ pc
      have hs := fold_ux_with_model (ops := E.ops) introD (strict rfl)
        (fun q mem => (laws q mem).1) h out (modelsIn rfl e init)
      exact ⟨z, hs, .atom (w := .null) rfl⟩
  | unfoldPred h =>
    cases ready with
    | unfoldPred introD laws _ _ =>
      exact ⟨z, unfold_ux (ops := E.ops) introD laws h out, .atom (w := .null) rfl⟩
  | callAbort | foldAbort | unfoldAbort => contradiction
  | next h _ ih ik =>
    cases ready with
    | seq a b =>
      obtain ⟨σ, hs, rr⟩ := ik (b _ h) normal out
      obtain ⟨τ, ht, r⟩ := ih a (by decide) hs
      exact ⟨τ, ht, .next r rr⟩
  | stop _ bad ih =>
    cases ready with
    | seq a _ =>
      obtain ⟨σ, hs, r⟩ := ih a normal out
      exact ⟨σ, hs, .stop bad r⟩
  | @branch a b x s o t v sat' _ ih =>
    cases ready with
    | branch arms =>
      obtain ⟨σ, hs, r⟩ := ih (arms _ sat') normal out
      obtain ⟨ht, test'⟩ := cut_iff.mp hs
      refine ⟨σ, ht, .branch (v := v) test' ?_⟩
      cases v <;> exact r
  | badTest =>
    obtain ⟨σ, v, before, bad, rfl⟩ := failed_iff.mp out
    exact ⟨σ, before, .badTest bad⟩

/-- Abort-free collecting execution, as used by Theorem 3. -/
@[expose] def Clear (E : Engine) (c : Command) (s : Sym) : Prop :=
  ∀ t, ¬Exec E .ox c s .abort t

private theorem skip_eq {o : Outcome} {σ z : State}
    (r : Run .repaired E.γ (.atom .skip) σ o z) : o = .ok ∧ σ = z := by
  cases r with
  | atom h =>
    change some (Outcome.ok, σ) = some (o, z) at h
    cases h
    exact ⟨rfl, rfl⟩

/-- OX for the specification rule, including the argument-evaluation error path.
The chosen specification is checked against the concrete context. -/
private theorem call_coverage {f y : String} {q : Spec} {θ : Sym → Sub} {n : Sym → Nat}
    (ctx : Valid E .ox) (ready : Ready E .ox (.call y f q θ n) s)
    (clear : Clear E (.call y f q θ n) s)
    (pre : s.holds E.d e σ) (run : concrete E (.call y f q θ n) σ o z) :
    ∃ u δ, Exec E .ox (.call y f q θ n) s o u ∧ Extends e δ ∧ u.holds E.d δ z := by
  cases ready with
  | call mem args laws stable =>
    change Run .repaired E.γ (.call y f (q.args.map Prod.snd)) σ o z at run
    cases h : enter E.γ f (q.args.map Prod.snd) σ with
    | error v =>
      have bad : setup E f q σ.sto = .error v := by rw [setup_eq, h]; rfl
      have out := failed_iff.mpr ⟨σ, v, pre, bad, rfl⟩
      cases run with
      | badCall h' =>
        rw [h] at h'
        cases h'
        exact ⟨_, e, .callErr ⟨e, out.1⟩, .refl _, out⟩
      | call h' => rw [h] at h'; contradiction
    | ok pair =>
      have ok : setup E f q σ.sto = .ok true := by rw [setup_eq, h]; rfl
      have hs := cut_iff.mpr ⟨pre, ok⟩
      obtain ⟨t, δ, invoke, ext, out⟩ := call_ox (ctx _ _ mem y) args laws (stable rfl)
        (fun h => clear s (.callAbort mem h)) hs run
      exact ⟨t, δ, .call mem invoke, ext, out⟩

/-- Theorem 3's OX implication. The no-abort hypothesis applies to the entire
collecting execution, including any abort reached through a successful prefix. -/
theorem theorem3_ox (ctx : Valid E .ox) (ready : Ready E .ox c s) (clear : Clear E c s)
    (pre : s.holds E.d e σ) (run : concrete E c σ o z) :
    ∃ t δ, Exec E .ox c s o t ∧ Extends e δ ∧ t.holds E.d δ z := by
  induction c generalizing s e σ o z with
  | inlineBlock c =>
    cases ready with
    | block repr =>
      obtain ⟨P, input, bounded⟩ := repr rfl
      obtain ⟨Q, δ, ex, trace, post⟩ := ox_simulation run ((input e σ).mpr pre)
      obtain ⟨n, lim⟩ := bounded _ _ trace
      obtain ⟨u, read⟩ := represent E.d Q lim
      exact ⟨u, δ, .block input trace read, ex, (read δ z).mp post⟩
  | lookup x a view =>
    cases ready with
    | read split exposed =>
      rw [split] at pre
      change Run .repaired E.γ (.atom (.lookup x a)) σ o z at run
      cases run with
      | atom h =>
        obtain ⟨T, δ, path, ex, post⟩ := (theorem3_exposed (x := x) exposed).1
          _ _ _ _ pre (.atom h)
        exact ⟨_, _, .read split path, ex, post⟩
  | call => exact call_coverage ctx ready clear pre run
  | fold D θ =>
    cases ready with
    | fold introD laws _ _ =>
      obtain ⟨rfl, rfl⟩ := skip_eq (E := E) run
      obtain ⟨u, trace, post⟩ := fold_ox (ops := E.ops) introD laws
        (fun h => clear _ (.foldAbort h)) pre
      exact ⟨u, e, .fold trace, .refl _, post⟩
  | unfoldPred D =>
    cases ready with
    | unfoldPred _ laws stable body =>
      have ex : ∃ t ρ, Takes s t (D.packed ρ) ∧ t.pc e :=
        Classical.byContradiction fun h => clear _ (.unfoldAbort ⟨e, pre.1, h⟩)
      obtain ⟨u, ρ, pick, hp⟩ := ex
      obtain ⟨rfl, rfl⟩ := skip_eq (E := E) run
      obtain ⟨t, δ, path, ext, post⟩ := unfold_ox (D := D) (ops := E.ops) pick hp
        (stable rfl u _ pick e) (body rfl ρ e) (fun η eq => laws u η (eq ▸ pick)) pre
      exact ⟨t, δ, .unfoldPred path, ext, post⟩
  | seq a b ih ik =>
    cases ready with
    | seq first last =>
      have safe : Clear E a s := fun _ abort => clear _ (.stop abort (by decide))
      change Run .repaired E.γ (.seq (erase a) (erase b)) σ o z at run
      cases run with
      | next run₁ run₂ =>
        obtain ⟨u, δ, h, ex, mid⟩ := ih first safe pre run₁
        have next : Clear E b u := fun _ abort => clear _ (.next h abort)
        obtain ⟨t, η, k, ey, post⟩ := ik (last _ h) next mid run₂
        exact ⟨_, _, .next h k, ex.trans ey, post⟩
      | stop bad run₁ =>
        obtain ⟨u, δ, h, ex, post⟩ := ih first safe pre run₁
        exact ⟨_, _, .stop h bad, ex, post⟩
  | branch x a b ih ik =>
    cases ready with
    | branch arms =>
      change Run .repaired E.γ (.branch x (erase a) (erase b)) σ o z at run
      cases run with
      | @badTest _ _ _ _ v bad =>
        have out : (failed s (guard x)).holds E.d e (put σ "err" v) :=
          failed_iff.mpr ⟨σ, v, pre, bad, rfl⟩
        exact ⟨_, e, .badTest ⟨e, out.1⟩, .refl _, out⟩
      | @branch _ _ _ _ _ _ v htest hb =>
        have input : (cut s (guard x) v).holds E.d e σ := cut_iff.mpr ⟨pre, htest⟩
        have sat' : sat (cut s (guard x) v).pc := ⟨e, input.1⟩
        have safe : Clear E (if v then a else b) (cut s (guard x) v) :=
          fun _ abort => clear _ (.branch sat' abort)
        have arm := arms v sat'
        have result : ∃ t δ, Exec E .ox (if v then a else b) (cut s (guard x) v) o t ∧
            Extends e δ ∧ t.holds E.d δ z := by
          cases v
          · exact ik arm safe input hb
          · exact ih arm safe input hb
        obtain ⟨_, _, h, ex, post⟩ := result
        exact ⟨_, _, .branch sat' h, ex, post⟩

/-- Non-sequence actions for bi-abduction can be full commands (including a conditional).
A well-formed, prepared input makes the local side conditions explicit at each retry. -/
@[expose] def admitted (E : Engine) : Action Command :=
  fun c s o t => s.wf ∧ Ready E .ux c s ∧ Exec E .ux c s o t

/-- Discharge the UX hypothesis of §7 and §8.3 for all admitted full-engine actions. -/
theorem under (ctx : Valid E .ux) : Under E.d (admitted E) (concrete E) := by
  intro c s o t e z h done post
  have normal : o ≠ .abort := by rcases done with rfl | rfl <;> decide
  exact theorem3_ux ctx h.2.1 h.2.2 normal post

/-- Supply the OX premise of §8.2 when the given annotated body erases to the
function's transition and its reachable inputs have the stated prerequisites. -/
theorem verify_premise (ctx : Valid E .ox) (f : Verify.Function)
    (body : f.run = concrete E c)
    (prepared : ∀ s, s.wf → Clear E c s → Ready E .ox c s) :
    Verify.Sound E.d (Exec E .ox c) f := by
  intro u wf clear e σ o z pre run
  rw [body] at run
  exact theorem3_ox ctx (prepared u wf clear) clear pre run

namespace Printed

/-- The printed core rules also govern inline blocks. -/
abbrev Exec := ExecWith .printed

/-- Concrete interpretation before correcting any core rule. -/
@[expose] def concrete (E : Engine) (c : Command) : Transition :=
  fun σ o z => Run .printed E.γ (erase c) σ o z

/-- Interpret specifications against the same printed calls. -/
@[expose] def Valid (E : Engine) (m : Mode) : Prop :=
  ∀ f q, q ∈ E.Γ f m → ∀ y,
    let r := fun σ o τ => Run .printed E.γ (.call y f (q.args.map Prod.snd)) σ o τ
    match m with
    | .ox => q.ox E.d y r
    | .ux => q.ux E.d y r

/-- Strict exactness at fold sites, without the proof obligations in Ready. -/
@[expose] def ExactFolds (d : Preds) : Command → Prop
  | .fold D _ => ∀ ρ z, Exact (meaning d (D.packed ρ z))
  | .seq a b | .branch _ a b => ExactFolds d a ∧ ExactFolds d b
  | _ => True

/-- Theorem 3, OX obligation for the printed rules. -/
@[expose] def Theorem3OX (E : Engine) (c : Command) : Prop :=
  Valid E .ox → ∀ s, (∀ t, ¬ Exec E .ox c s .abort t) →
    ∀ e σ o z, s.holds E.d e σ → concrete E c σ o z →
      ∃ t δ, Exec E .ox c s o t ∧ Extends e δ ∧ t.holds E.d δ z

/-- Theorem 3, UX obligation for the printed rules. -/
@[expose] def Theorem3UX (E : Engine) (c : Command) : Prop :=
  ExactFolds E.d c → Valid E .ux → ∀ s o t e z, Exec E .ux c s o t →
    o ≠ .abort → t.holds E.d e z → ∃ σ, s.holds E.d e σ ∧ concrete E c σ o z

end Printed

end Full

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
