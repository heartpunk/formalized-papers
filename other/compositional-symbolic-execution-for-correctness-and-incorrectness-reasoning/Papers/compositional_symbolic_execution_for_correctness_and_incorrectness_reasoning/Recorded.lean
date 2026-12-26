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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Planner
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.EndToEnd
public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.RepairWitness

@[expose] public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
namespace Synthesis.Recorded

open Planner

/-- Exact occurrence list of the anti-frame, including cell values and
predicate outputs. Membership, not multiplicity, matters for hiding. -/
def vars (anti : List Atom) : List Nat := anti.flatMap (fun a => a.simple.vars)

/-- The distinct side condition in Biab-Seq only uses the ins. -/
def inputs (anti : List Atom) : List Nat := anti.flatMap Atom.inputs

/-- Evaluate a recorded resource in the symbolic valuation. -/
def chunk (a : Atom) : Chunk :=
  fun z => PlanSearch.strict (instruction .glorious [] a) (fun n => z[n]?)

/-- A recorded fix retains the original syntax along with its path constraint. -/
abbrev Fix := Sym → Option (List Atom × PC)

/-- Forget syntax when reusing the existing bi-abductive rules. -/
def erase (f : Fix) : Repair := fun s => (f s).map (fun p => (p.1.map chunk, p.2))

/-- Agreement on all syntactic occurrences suffices even for partial values. -/
theorem support (anti : List Atom) : Supported (anti.map chunk) (vars anti) := by
  intro e δ agree c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  let b : Sub := ⟨a.simple.vars, fun _ n => e[n]?⟩
  let d : Sub := ⟨a.simple.vars, fun _ n => δ[n]?⟩
  have sub : d.le b := fun x hx =>
    ⟨hx, fun _ => agree x (List.mem_flatMap.mpr ⟨a, ha, hx⟩)⟩
  unfold chunk
  rw [PlanSearch.strict_eq, PlanSearch.strict_eq]
  exact Sub.stable (q := a.simple) sub (fun _ h => h) []

/-- Input names plus the anti-frame occurrences are exactly the logical
names of the strengthened precondition, including occurrences in the preamble. -/
theorem names_iff (q : Spec) (anti : List Atom) (x : Nat) :
    x ∈ Verify.names q ++ vars anti ↔
      (∃ a ∈ q.args, a.1 = x) ∨ (∃ a ∈ q.pre, x ∈ a.vars) ∨
      ∃ a ∈ anti, x ∈ a.simple.vars := by
  simp [Verify.names, vars, List.mem_flatMap]

/-- §7 with the anti-frame recorded before erasing logical syntax. This
retains the same apartness test as Biab, including its separate Names input. -/
inductive Trace {α : Type} (act : Action α) (fix : Fix) (names : Names) :
    Tree α → Sym → Outcome → Sym → List Atom → Prop where
  | base {c s o t} (run : act c s o t) (done : final o) :
      Trace act fix names (.leaf c) s o t []
  | retry {c s t o bad k a b p}
      (run : act c s bad k) (err : bad = .miss ∨ bad = .abort)
      (repair : fix k = some (a, p))
      (again : Trace act fix names (.leaf c) (s.add (a.map chunk) p) o t b) :
      Trace act fix names (.leaf c) s o t (a ++ b)
  | stop {c d s t o a} (first : Trace act fix names c s o t a) (h : o ≠ .ok) :
      Trace act fix names (.seq c d) s o t a
  | next {c d s t u o a b} (first : Trace act fix names c s .ok t a)
      (rest : Trace act fix names d t o u b) (apart : names.apart s t (b.map chunk)) :
      Trace act fix names (.seq c d) s o u (a ++ b)

variable {α : Type} {act : Action α} {fix : Fix} {names : Names} {c : Tree α}
  {s t : Sym} {o : Outcome} {anti : List Atom} {r : Res}

/-- Erasing a recorded trace never adds a repair or changes its path condition. -/
theorem Trace.forget (h : Trace act fix names c s o t anti) :
    Biab act (erase fix) names c s o t (anti.map chunk) := by
  induction h with
  | base run done => exact .base run done
  | retry run err repair _ ih =>
    rw [List.map_append]
    exact .retry run err (by simp [erase, repair]) ih
  | stop _ ne ih => exact .stop ih ne
  | next _ _ apart ih jh => rw [List.map_append]; exact .next ih jh apart

/-- Every ordinary trace using a syntax-producing fix can be recorded.
No injectivity of denotations is assumed. -/
theorem trace_iff : Biab act (erase fix) names c s o t r ↔
    ∃ a, Trace act fix names c s o t a ∧ r = a.map chunk := by
  constructor
  · intro h
    induction h with
    | base run done => exact ⟨[], .base run done, rfl⟩
    | retry run err repair _ ih =>
      obtain ⟨b, hb, rfl⟩ := ih
      obtain ⟨⟨a, p⟩, ha, eq⟩ := Option.map_eq_some_iff.mp repair
      cases eq
      exact ⟨a ++ b, .retry run err ha hb, (List.map_append).symm⟩
    | stop _ ne ih =>
      obtain ⟨a, ha, rfl⟩ := ih
      exact ⟨a, .stop ha ne, rfl⟩
    | next _ _ apart ih jh =>
      obtain ⟨a, ha, rfl⟩ := ih
      obtain ⟨b, hb, rfl⟩ := jh
      exact ⟨a ++ b, .next ha hb apart, (List.map_append).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha.forget

/-- Build the output specification from the trace, without a free name list. -/
def candidate (o : Outcome) (anti : List Atom) (t : Sym) : Candidate :=
  ⟨o, anti.map chunk, t⟩

/-- Exact hiding for every recorded path of the repaired engine. The caller
supplies neither support nor a choice of which extra variables to keep. -/
theorem synthesis {E : Full.Engine} {tree : Tree Full.Command} {f : Core.Impl} {q : Spec}
    (ctx : Full.Valid E .ux) (production : E.ops.prod = Produce)
    (source : plain tree = program f)
    (init : E.ops.prod [q.pre] (Verify.seedSub q) (Verify.seed (Verify.body .repaired E.γ f) q) s)
    (trace : Trace (Full.admitted E) fix names tree s o t anti) :
    let g := candidate o anti t
    final o ∧ g.valid E.d q (Verify.body .repaired E.γ f) (vars anti) ∧
      (Safe E.d .repaired E.γ f q g → Internal E.d .repaired E.γ f q g (vars anti)) :=
  full_synthesis (g := candidate o anti t) (fix := erase fix) (names := names)
    ctx production source (support anti) ⟨s, init, trace.forget⟩

/-- The lookup repair from the replay counterexample uses no symbolic address,
yet its contents must be retained. -/
def added : List Atom := [.cell (.lit (.nat 0)) (.var 0)]

/-- The executable syntax denotes precisely the existing single-cell repair. -/
theorem added_eq : added.map chunk = RepairExample.anti := by
  change [chunk _] = [Core.heapChunk RepairExample.binding]
  congr 1
  funext e
  cases e <;> rfl

/-- Distinct computed supports for the domain and the strengthened precondition. -/
theorem distinction :
    inputs added = [] ∧ vars added = [0] ∧
    Supported RepairExample.anti [0] ∧ ¬Supported RepairExample.anti [] := by
  refine ⟨rfl, rfl, added_eq ▸ support added, ?_⟩
  intro h
  have eq := h [] [.nat 0] (by simp) _ List.mem_cons_self
  contradiction

/-- Carry the cell syntax across the actual missing-cell test and retry. -/
noncomputable def lookupFix (p : PC) : Fix := fun k =>
  open Classical in
    if k = Core.extendState RepairExample.missing [] then some (added, p) else none

/-- The previous retry example with the syntactic anti-frame computed by the fix. -/
theorem lookup_retry (p : PC) (allowed : p [.nat 0]) (ns : Names) :
    Trace RepairExample.read (lookupFix p) ns (.leaf ())
      (Core.extendState RepairExample.start []) .ok
      (Core.extendState (RepairExample.result p) []) added := by
  have fixAt : lookupFix p (Core.extendState RepairExample.missing []) = some (added, p) :=
    by simp [lookupFix]
  refine .retry (b := []) RepairExample.misses (.inl rfl) fixAt ?_
  rw [added_eq]
  exact .base (RepairExample.retry_ok allowed) (.inl rfl)

end Synthesis.Recorded
end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.CSE
