module

/- Source paper attribution (adapted work):
Andreas Lööw, Seung Hoon Park, Daniele Nantes-Sobrinho, Sacha-Élie Ayoun,
Opale Sjöstedt and Philippa Gardner. “Compositional Symbolic Execution for the
Next 700 Memory Models”. Proc. ACM Program. Lang. 9 (OOPSLA2), article 373, 2025.
https://doi.org/10.1145/3763151. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This AI-assisted Lean adaptation is provided without warranties or author endorsement.
See README.md for version, attribution and changes.
-/

/-
Copyright (c) 2026 Sophie Smithburg (heartpunk)
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.next_700_memory_models.BiAbduction

public section

namespace Papers.next_700_memory_models

/-- The assumptions used separately by Theorems 5.2 and 5.3, bundled for a
counterexample that satisfies *both* directions at once. -/
structure Both {M H : Type} (D : Model M H) (γ : Impl) (Γ : Context) : Prop where
  valid : Valid D γ Γ
  frameOX : FrameOX D
  frameUX : FrameUX D
  actionOX : ActionOX D
  actionUX : ActionUX D
  consumeOX : ConsumeResOX D
  consumeUX : ConsumeResUX D
  produceOX : ProduceResOX D
  produceUX : ProduceResUX D

namespace Printed

/-- A unit PCM with a missing-resource action that echoes its inputs. Echoing makes the
repeated vector of the concrete rule immaterial. The resource is purely spatial emp,
available for all argument tuples, with a read returning the empty tuple. -/
@[expose] def model : Model Unit Unit where
  emp := ()
  join _ _ _ := True
  unit _ := trivial
  unique _ _ := rfl
  comm _ := trivial
  assoc _ _ := ⟨(), trivial, trivial⟩
  action _ _ i k _ u := k = .miss ∧ u = i
  concrete h := by rw [h.1]; decide
  resource _ _ _ _ := True
  pred _ _ _ _ := False
  empty := ()
  models _ _ _ := True
  modelsEmpty _ _ := ⟨fun _ => rfl, fun _ => trivial⟩
  lv _ := []
  symbolic _ _ i k _ p u := k = .miss ∧ p = [] ∧ u = i
  stable _ _ := rfl
  consumeRes _ o _ _ _ ok q := ok = true ∧ q = ⟨o, [], (), [], []⟩
  produceRes _ _ _ _ _ p := p = []

/-- No functions or predicate definitions. -/
@[expose] def context : Context := ⟨fun _ => [], fun _ => []⟩

/-- Empty implementation context. -/
@[expose] def impl : Impl := fun _ => none

/-- A fix strategy need not be called on a completed branch. -/
@[expose] def repair (_ : Sym Unit) (a : Asrt) : Prop := a = .emp

/-- The empty store, empty symbolic memory, empty predicate multiset and true path. -/
@[expose] def initial : Sym Unit := ⟨[], (), [], []⟩

/-- A single nullary action, with no program variables to initialize. -/
@[expose] def command : Cmd := .action [] "get" []

/-- Both result states record the empty vector. Only the outcome tags differ. -/
@[expose] def finalState : Sym Unit := actionError initial [] [] () []

/-- The corresponding concrete error binding. -/
@[expose] def result : Store Val := fault [] (.vec [])

/-- A.2: the input domain equals pv(C), satisfying either inclusion. The
diagnostic written by the rule itself precludes extending this to the output. -/
theorem store_conventions :
    (∀ x, (lookup [] x).isSome = true ↔ x ∈ command.pv) ∧
    "err" ∉ command.pv ∧ "ret" ∉ command.pv ∧
    lookup result "err" = some (.vec []) := by
  simp [command, Cmd.pv, lookup, result, fault]

/-- There are no logical variables in the example. -/
@[expose] def emptyEnv : Env := fun _ => none

/-- The execution does not inspect the oracle. -/
@[expose] def oracle : Oracle := fun _ => 0

/-- The empty conjunction is satisfiable in every interpretation. -/
theorem truePC (θ : Env) : SatPC θ [] := by simp [SatPC]

/-- Verification at the memory-model boundary. Neither resource operation is empty.
The OX frame proof chooses the actual smaller miss, with matching payload. -/
theorem hypotheses : Both model impl context := by
  constructor
  · have wf : ImplWF impl :=
      ⟨⟨[], fun _ _ h => by cases h⟩, fun _ _ h => by cases h⟩
    simp [Valid, ValidAt, wf, context, model]
  · intro a f w n i o b u j h
    exact ⟨o, (), u, h, fun _ => ⟨rfl, rfl, trivial⟩⟩
  · intro a n i o b u f w h _ _
    exact ⟨(), trivial, h⟩
  · intro θ a n vi k b vu h i ha _ hi _
    exact ⟨(), [], i, θ, ⟨ha.1, rfl, rfl⟩, fun _ _ => rfl, truePC _, trivial,
      by rw [ha.2]; exact hi⟩
  · intro θ h n i k h' p u vi b vu ha _ hi _ _ hu
    rw [ha.2.2, hi] at hu
    exact ⟨(), trivial, ha.1, (Option.some.inj hu).symm⟩
  · intro m o r i h θ x vs _ _ _ _
    exact ⟨⟨o, [], (), [], []⟩, [], ⟨rfl, rfl⟩,
      fun _ => ⟨(), (), rfl, trivial, trivial, trivial, truePC _⟩⟩
  · intro m o r i h q θ vs us a b w hr _ _ _ _ _ _
    exact ⟨by rw [hr.2]; exact truePC _, trivial⟩
  · intro θ a b w h n i u vi vu _ _ _ _ _
    exact ⟨(), [], rfl, trivial, truePC _⟩
  · intro n i u h h' p θ vi vu w _ _ _ _ _
    exact ⟨(), (), trivial, trivial, trivial⟩

/-- The initial symbolic state has a concrete model. -/
theorem input : Models model emptyEnv [] () initial := by
  refine ⟨?_, truePC _, (), (), trivial, trivial, rfl⟩
  intro x e h
  cases h

/-- The symbolic error branch has a concrete model. -/
theorem output : Models model emptyEnv result () finalState := by
  refine ⟨?_, satPC_cons.mpr ⟨defined_iff.mpr ⟨[], rfl⟩, truePC _⟩,
    (), (), trivial, trivial, rfl⟩
  intro x e h
  change [("err", pack [])].lookup x = some e at h
  by_cases eq : x = "err"
  · subst x
    change some (pack []) = some e at h
    cases h
    exact ⟨.vec [], rfl, rfl⟩
  · simp [List.lookup, beq_eq_false_iff_ne.mpr eq] at h

/-- Concrete execution reports miss, as required by the action. -/
theorem concrete_miss : Eval model impl [] () command .miss result () :=
  .nonOk (i := []) (u := []) rfl ⟨rfl, rfl⟩ (by decide) (fun _ => rfl)

/-- Every symbolic mode returns err on this branch, by the published conclusion. -/
theorem symbolic_err (m : Mode) :
    Execute model context m oracle initial command .err oracle finalState :=
  .nonOk (k := .miss) ⟨rfl, rfl, rfl⟩ (by decide)

/-- No alternative symbolic derivation produces the missing outcome. -/
theorem symbolic_only_err {m : Mode} {k : Outcome} {o : Oracle} {u : Sym Unit}
    (h : Execute model context m oracle initial command k o u) : k = .err := by
  cases h with
  | act step _ => cases step.1
  | nonOk | length | evalErr => rfl

/-- No concrete start can make the nullary action report err.
Argument evaluation always succeeds and the action cannot return ok. -/
theorem no_concrete_err {s q : Store Val} {a b : Unit} :
    ¬ Eval model impl s a command .err q b := by
  intro h
  cases h with
  | localStep r =>
    cases r with
    | evalErr bad => cases bad
  | length _ step _ | nonOk _ step _ _ => cases step.1

/-- Refutation of §5.5 Theorem 5.2, including the universal side condition
on every reachable satisfiable symbolic result. -/
theorem not_ox (m : Mode) : ¬ EngineOX model impl context m := by
  intro ox
  obtain ⟨_, _, _, run, _⟩ := ox (o := oracle) concrete_miss input
    (fun _ _ _ r _ => by rw [symbolic_only_err r]; simp [Allowed])
  cases symbolic_only_err run

/-- Refutation of §5.5 Theorem 5.3. The post-state has no hidden predicate chunks. -/
theorem not_ux (m : Mode) : ¬ EngineUX model impl context m := by
  intro ux
  obtain ⟨_, _, run, _⟩ := ux (symbolic_err m) (by simp [Allowed]) output
  exact no_concrete_err run

/-- Refutation of §5.6 Theorem 5.4 for the unmodified printed engine.
An err result is final, so the retry mechanism never sees a miss. -/
theorem not_bi : ¬ BiSound model impl context repair := by
  intro bi
  obtain ⟨_, _, _, _, _, _, _, run⟩ :=
    bi (.done (c := command) trivial (symbolic_err .ux) (Or.inr rfl)) output
  exact no_concrete_err run

/-- A single witness meets all four instance properties yet fails both ordinary
and both exact directions as well as the bi-abductive conclusion. -/
theorem counterexample : Both model impl context ∧
    ¬ EngineOX model impl context .ox ∧ ¬ EngineUX model impl context .ux ∧
    ¬ EngineOX model impl context .ex ∧ ¬ EngineUX model impl context .ex ∧
    ¬ BiSound model impl context repair :=
  ⟨hypotheses, not_ox _, not_ux _, not_ox _, not_ux _, not_bi⟩

end Printed

end Papers.next_700_memory_models
