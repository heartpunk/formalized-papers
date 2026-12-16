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

public import Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

public section

namespace Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core

/-- The program variables read by an expression, allowing repeated occurrences. -/
@[expose] def Expr.pv : Expr → List String
  | .lit _ => []
  | .var x => [x]
  | .binary _ a b => a.pv ++ b.pv

/-- Variables mentioned by a primitive command. -/
@[expose] def Atom.pv : Atom → List String
  | .skip => []
  | .assign x e | .lookup x e => x :: e.pv
  | .nondet x | .new x _ | .sym x => [x]
  | .error e | .free e | .assertE e | .assumeE e => e.pv
  | .mutate e rhs => e.pv ++ rhs.pv

/-- Variable occurrences of a program. -/
@[expose] def Cmd.pv : Cmd → List String
  | .atom a => a.pv
  | .seq a b => a.pv ++ b.pv
  | .branch e a b => e.pv ++ a.pv ++ b.pv
  | .call x _ es => x :: es.flatMap Expr.pv

/-- §3 restrictions on a source function declaration. The simulations also hold for the
more general command machines with arbitrary supplied parameter and local lists. -/
@[expose] def Impl.wellScoped (d : Impl) : Prop :=
  d.params.Nodup ∧
    (∀ x, x ∈ d.locals ↔ x ∈ d.body.pv ∧ x ∉ d.params) ∧
    ∀ x ∈ d.result.pv, x ∈ d.params ∨ x ∈ d.body.pv

/-- §8.1 initializes the command's variables to null and starts with the empty heap. -/
@[expose] def initial (c : Cmd) : State :=
  ⟨fun x => if x ∈ c.pv then some .null else none, fun _ => none⟩

/-- The observable violation record at an assertion site. -/
@[expose] def violation (s : State) (site : String) : Prop :=
  s.sto "err" = some (.list [.str "Assert", .str site])

/-- A symbolic test report requires a model of the final error state. -/
@[expose] def report (p : Policy) (γ : Context) (c : Cmd) (site : String) : Prop :=
  ∃ Q ε t, Trace p γ c (ground (initial c)) .err Q ∧ Q.run ε = some t ∧ violation t site

/-- A concrete finite execution that signals the same violation. -/
@[expose] def bug (p : Policy) (γ : Context) (c : Cmd) (site : String) : Prop :=
  ∃ t, Run p γ c (initial c) .err t ∧ violation t site

/-- Exactness of whole-program testing for the consistent rules, under exhaustive search
and exact satisfiability. This statement makes no claim about search termination. -/
theorem testing_repaired (γ : Context) (c : Cmd) (site : String) :
    report .repaired γ c site ↔ bug .repaired γ c site := by
  constructor
  · rintro ⟨Q, ε, t, h, hm, hv⟩
    obtain ⟨s, hs, hr⟩ := ux_simulation h hm
    change some (initial c) = some s at hs
    cases hs
    exact ⟨t, hr, hv⟩
  · rintro ⟨t, hr, hv⟩
    obtain ⟨Q, ε, _, ht, hm⟩ :=
      ox_simulation (P := ground (initial c)) (ε := []) hr rfl
    exact ⟨Q, ε, t, ht, hm, hv⟩

/-- A single failing assertion, without any assumptions or calls. -/
@[expose] def alwaysFails : Cmd := .atom (.assertE (.lit (.bool false)))

/-- The B.6 Assert-Fail rule labels the failing branch ok while assigning the assertion
diagnostic. A checker using the err outcome will miss it. Reading the diagnostic on
every outcome would be a different reporting policy. -/
theorem testing_appendix (γ : Context) :
    ∃ site, bug .printed γ alwaysFails site ∧ ¬ report .printed γ alwaysFails site := by
  refine ⟨Expr.text (.lit (.bool false)), ?_⟩
  constructor
  · let t := put (initial alwaysFails) "err"
      (.list [.str "Assert", .str (Expr.text (.lit (.bool false)))])
    exact ⟨t, .atom (w := .null) rfl, rfl⟩
  · rintro ⟨Q, ε, t, ht, hm, _⟩
    cases ht with
    | fixed _ _ =>
      change none = some t at hm
      contradiction
    | choice hc _ _ => contradiction

end Papers.compositional_symbolic_execution_for_correctness_and_incorrectness_reasoning.Core
